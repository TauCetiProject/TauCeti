/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Cube

/-!
# The Green function of the lattice Laplacian

The lattice Laplacian on `ℤ^d`, `(-Δ f) x = ∑ᵢ (2 f x - f (x + eᵢ) - f (x - eᵢ))`, acts on the
waves `e^{i p·x}` as multiplication by its symbol `E p = 2 ∑ⱼ (1 - cos pⱼ)`
(`TauCeti.latticeLaplacianSymbol`). So, for `m ≥ 0`, the function

`G_m x = (2π)^{-d} ∫_{[-π,π]^d} cos (p·x) / (E p + m) dp = (2π)^{-d} ∫ e^{i p·x} / (E p + m) dp`

(`TauCeti.latticeGreen`) is the **Green function** of `m - Δ`: it satisfies `(m - Δ) G_m = δ₀` and
tends to `0` at infinity. This holds when the integrand is integrable, that is for `m > 0` in every
dimension, and for `m = 0` when `d ≥ 3`: near `p = 0` the symbol `E p` is comparable to `|p|²`, and
`|p|^{-2}` is integrable near the origin exactly in dimension at least three. The mass `m` is
written `μ²` in the physics literature.

## Main declarations

* `TauCeti.latticeLaplacianSymbol` and `TauCeti.latticeGreen`.
* `TauCeti.integrableOn_inv_latticeLaplacianSymbol_add`: `1 / (E + m)` is integrable on `[-π, π]^d`
  if `m > 0`, or `m = 0` and `d ≥ 3`.
* `TauCeti.add_mul_latticeGreen_sub_sum_eq_ite`: the equation `(m - Δ) G_m = δ₀`.
* `TauCeti.tendsto_latticeGreen_cofinite`: decay at infinity.
* `TauCeti.ofReal_latticeGreen`: `G_m` as an integral of complex exponentials.

## References

* J. Fröhlich, *On the triviality of λφ⁴_d theories and the approach to the critical point in
  d ≥ 4 dimensions*, Nucl. Phys. B 200 (1982), the free lattice field.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset Real

namespace TauCeti

variable {d : ℕ}

/-- The symbol `E p = 2 ∑ⱼ (1 - cos pⱼ)` of the lattice Laplacian `-Δ` on `ℤ^d`. -/
def latticeLaplacianSymbol (p : Fin d → ℝ) : ℝ := 2 * ∑ j, (1 - cos (p j))

/-- Unfolding `TauCeti.latticeLaplacianSymbol`. -/
theorem latticeLaplacianSymbol_def (p : Fin d → ℝ) :
    latticeLaplacianSymbol p = 2 * ∑ j, (1 - cos (p j)) := (rfl)

/-- The symbol `E p = 2d - 2 ∑ⱼ cos pⱼ`. -/
theorem latticeLaplacianSymbol_eq_sub (p : Fin d → ℝ) :
    latticeLaplacianSymbol p = 2 * d - 2 * ∑ j, cos (p j) := by
  rw [latticeLaplacianSymbol_def, sum_sub_distrib]
  simp [mul_sub]

@[simp]
theorem latticeLaplacianSymbol_zero : latticeLaplacianSymbol (0 : Fin d → ℝ) = 0 := by
  simp [latticeLaplacianSymbol_def]

@[simp]
theorem latticeLaplacianSymbol_neg (p : Fin d → ℝ) :
    latticeLaplacianSymbol (-p) = latticeLaplacianSymbol p := by
  simp [latticeLaplacianSymbol_def]

theorem latticeLaplacianSymbol_nonneg (p : Fin d → ℝ) : 0 ≤ latticeLaplacianSymbol p :=
  mul_nonneg zero_le_two (sum_nonneg fun j _ ↦ sub_nonneg.2 (cos_le_one (p j)))

@[fun_prop]
theorem continuous_latticeLaplacianSymbol :
    Continuous (latticeLaplacianSymbol : (Fin d → ℝ) → ℝ) := by
  unfold latticeLaplacianSymbol
  fun_prop

/-- **The symbol is at least quadratic.** On `[-π, π]^d`, `(4 / π²) ‖p‖² ≤ E p` for the supremum
norm. -/
theorem mul_norm_sq_le_latticeLaplacianSymbol {p : Fin d → ℝ}
    (hp : p ∈ Set.Icc (fun _ ↦ -π) fun _ ↦ π) :
    4 / π ^ 2 * ‖p‖ ^ 2 ≤ latticeLaplacianSymbol p := by
  have hj (j : Fin d) : ‖p j‖ ≤ √(π ^ 2 / 4 * latticeLaplacianSymbol p) := by
    refine le_sqrt_of_sq_le ?_
    have h₁ := cos_le_one_sub_mul_cos_sq (abs_le.2 ⟨hp.1 j, hp.2 j⟩)
    have h₂ : 1 - cos (p j) ≤ ∑ i, (1 - cos (p i)) :=
      single_le_sum (fun i _ ↦ sub_nonneg.2 (cos_le_one (p i))) (mem_univ j)
    rw [norm_eq_abs, sq_abs, latticeLaplacianSymbol_def]
    calc p j ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * p j ^ 2) := by field_simp
      _ ≤ π ^ 2 / 2 * ∑ i, (1 - cos (p i)) := by gcongr; linarith
      _ = _ := by ring
  have h := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 hj
  have h' := pow_le_pow_left₀ (norm_nonneg p) h 2
  rw [sq_sqrt (mul_nonneg (by positivity) (latticeLaplacianSymbol_nonneg p))] at h'
  calc 4 / π ^ 2 * ‖p‖ ^ 2 ≤ 4 / π ^ 2 * (π ^ 2 / 4 * latticeLaplacianSymbol p) := by gcongr
    _ = _ := by field_simp

/-- On `[-π, π]^d` the symbol vanishes only at the origin. -/
theorem latticeLaplacianSymbol_pos {p : Fin d → ℝ} (hp : p ∈ Set.Icc (fun _ ↦ -π) fun _ ↦ π)
    (h0 : p ≠ 0) : 0 < latticeLaplacianSymbol p :=
  lt_of_lt_of_le (by have := norm_pos_iff.2 h0; positivity)
    (mul_norm_sq_le_latticeLaplacianSymbol hp)

/-- **Integrability of the resolvent symbol.** For `m > 0`, or `m = 0` and `d ≥ 3`, the function
`1 / (E p + m)` is integrable on `[-π, π]^d`. -/
theorem integrableOn_inv_latticeLaplacianSymbol_add {m : ℝ} (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d) :
    IntegrableOn (fun p : Fin d → ℝ ↦ (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) := by
  rcases hm.lt_or_eq with hm | rfl
  · refine ContinuousOn.integrableOn_compact isCompact_Icc (ContinuousOn.inv₀ (by fun_prop) ?_)
    exact fun p _ ↦ (add_pos_of_nonneg_of_pos (latticeLaplacianSymbol_nonneg p) hm).ne'
  have hd : 3 ≤ d := h.resolve_left (lt_irrefl _)
  have : NeZero d := ⟨by omega⟩
  -- Compare with `‖p‖^{-2}`, which is integrable near the origin since `d > 2`.
  have hint := (integrable_norm_rpow_mul_one_add_norm_rpow_neg (volume : Measure (Fin d → ℝ))
    (t := -2) (r := d) (by simpa using Nat.lt_of_succ_le hd) (by simp)).integrableOn
      (s := Set.Icc (fun _ ↦ -π) fun _ ↦ π)
  refine (hint.const_mul (π ^ 2 / 4 * (1 + π) ^ (d : ℝ))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  rw [add_zero, norm_inv, norm_of_nonneg (latticeLaplacianSymbol_nonneg p)]
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 h0
  have hpπ : ‖p‖ ≤ π :=
    (pi_norm_le_iff_of_nonneg pi_pos.le).2 fun j ↦ abs_le.2 ⟨hp.1 j, hp.2 j⟩
  calc (latticeLaplacianSymbol p)⁻¹ ≤ (4 / π ^ 2 * ‖p‖ ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (mul_norm_sq_le_latticeLaplacianSymbol hp)
    _ = π ^ 2 / 4 * (‖p‖ ^ (-2 : ℝ) * 1) := by
        rw [rpow_neg hp0.le, rpow_two, mul_inv, inv_div, mul_one]
    _ ≤ π ^ 2 / 4 * (‖p‖ ^ (-2 : ℝ) * ((1 + π) ^ (d : ℝ) * (1 + ‖p‖) ^ (-(d : ℝ)))) := by
        gcongr
        rw [rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
        gcongr
    _ = _ := by ring

/-- The **Green function of the lattice Laplacian** on `ℤ^d` with mass term `m`,
`G_m x = (2π)^{-d} ∫_{[-π,π]^d} cos (p·x) / (E p + m) dp`. For `m > 0`, and for `m = 0` when
`d ≥ 3`, it is the decaying solution of `(m - Δ) G_m = δ₀`. For `m = 0` and `d = 1` or `d = 2` the
integral diverges and the value is not meaningful. -/
def latticeGreen (m : ℝ) (x : Fin d → ℤ) : ℝ :=
  ((2 * π) ^ d)⁻¹ * ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
    cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹

/-- Unfolding `TauCeti.latticeGreen`. -/
theorem latticeGreen_def (m : ℝ) (x : Fin d → ℤ) :
    latticeGreen m x = ((2 * π) ^ d)⁻¹ * ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
      cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ := (rfl)

/-- The lattice Green function is even. -/
@[simp]
theorem latticeGreen_neg (m : ℝ) (x : Fin d → ℤ) : latticeGreen m (-x) = latticeGreen m x := by
  simp [latticeGreen_def]

/-- Linearity of the integral, for the combination in the equation of the lattice Green
function. -/
private theorem const_mul_integral_sub_sum {α ι : Type*} [Fintype ι] {_ : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} {g k : ι → α → ℝ} (hf : Integrable f μ)
    (hg : ∀ i, Integrable (g i) μ) (hk : ∀ i, Integrable (k i) μ) (c : ℝ) :
    c * ∫ p, f p ∂μ - ∑ i, (∫ p, g i p ∂μ + ∫ p, k i p ∂μ) =
      ∫ p, (c * f p - ∑ i, (g i p + k i p)) ∂μ := by
  have hgk (i : ι) : Integrable (fun p ↦ g i p + k i p) μ := (hg i).add (hk i)
  rw [integral_sub (hf.const_mul c) (integrable_finsetSum univ fun i _ ↦ hgk i),
    integral_const_mul, integral_finsetSum univ fun i _ ↦ hgk i]
  simp only [integral_add (hg _) (hk _)]

/-- The combination of the integrands in the equation of the lattice Green function is
`cos (p·x) (E p + m) / (E p + m)`. -/
private theorem mul_cos_sub_sum_cos_eq (m : ℝ) (p : Fin d → ℝ) (x : Fin d → ℤ) :
    (2 * d + m) * (cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) -
      ∑ i, (cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
          (latticeLaplacianSymbol p + m)⁻¹ +
        cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
          (latticeLaplacianSymbol p + m)⁻¹) =
      cos (∑ j, p j * x j) *
        ((latticeLaplacianSymbol p + m) * (latticeLaplacianSymbol p + m)⁻¹) := by
  have hshift (i : Fin d) (a : ℤ) :
      ∑ j, p j * ((x + Pi.single i a : Fin d → ℤ) j : ℝ) = ∑ j, p j * x j + p i * a := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, add_right_inj]
    rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hi (i : Fin d) : cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) +
      cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) =
        2 * cos (∑ j, p j * x j) * cos (p i) := by
    rw [sub_eq_add_neg, ← Pi.single_neg, hshift, hshift]
    push_cast
    rw [mul_one, mul_neg_one, ← sub_eq_add_neg, cos_add, cos_sub]
    ring
  simp_rw [← add_mul, hi]
  rw [← sum_mul, ← mul_sum]
  linear_combination (-cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) *
    latticeLaplacianSymbol_eq_sub p

/-- An odd function has integral zero over the cube `[-π, π]^d`. -/
private theorem setIntegral_Icc_eq_zero_of_odd {f : (Fin d → ℝ) → ℝ} (hf : ∀ p, f (-p) = -f p) :
    ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π, f p = 0 := by
  have hset : Neg.neg ⁻¹' Set.Icc (fun _ : Fin d ↦ -π) (fun _ ↦ π) =
      Set.Icc (fun _ ↦ -π) fun _ ↦ π := by
    rw [Set.neg_preimage, Set.neg_Icc]
    simp [Pi.neg_def]
  have hneg := (Measure.measurePreserving_neg
    (volume : Measure (Fin d → ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding f (Set.Icc (fun _ ↦ -π) fun _ ↦ π)
  rw [hset] at hneg
  simp only [hf, integral_neg] at hneg
  linarith

/-- The integral of the odd part `sin (p·x) / (E p + m)` of the plane wave vanishes. -/
private theorem integral_sin_mul_inv_latticeLaplacianSymbol_add (m : ℝ) (x : Fin d → ℤ) :
    ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
      sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ = 0 :=
  setIntegral_Icc_eq_zero_of_odd fun p ↦ by simp

/-- The linear form `p ↦ -(2π)⁻¹ p·x` on `ℝ^d` of an integer vector `x`. -/
private def waveForm (x : Fin d → ℤ) : StrongDual ℝ (Fin d → ℝ) :=
  ∑ j, (-(2 * π)⁻¹ * (x j : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j

private theorem waveForm_apply (x : Fin d → ℤ) (p : Fin d → ℝ) :
    waveForm x p = -(2 * π)⁻¹ * ∑ j, p j * x j := by
  simp only [waveForm, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The linear forms `p ↦ -(2π)⁻¹ p·x`, `x ∈ ℤ^d`, leave every compact set as `x → ∞`. -/
private theorem tendsto_waveForm_cofinite_cocompact :
    Tendsto (waveForm : (Fin d → ℤ) → StrongDual ℝ (Fin d → ℝ)) cofinite (cocompact _) := by
  refine tendsto_cofinite_cocompact_iff.2 fun K hK ↦ ?_
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine (Set.finite_Icc (fun _ : Fin d ↦ -⌈2 * π * C⌉) fun _ ↦ ⌈2 * π * C⌉).subset fun x hx ↦ ?_
  have hbound (j : Fin d) : |x j| ≤ ⌈2 * π * C⌉ := by
    have h₁ : |(2 * π)⁻¹ * (x j : ℝ)| ≤ C := by
      have h₂ := (waveForm x).le_opNorm (Pi.single j 1)
      rw [waveForm_apply, sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.norm_single,
        norm_one, mul_one] at h₂
      simpa using h₂.trans (hC _ hx)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      inv_mul_le_iff₀ (by positivity)] at h₁
    exact_mod_cast h₁.trans (Int.le_ceil _)
  exact ⟨fun j ↦ (abs_le.1 (hbound j)).1, fun j ↦ (abs_le.1 (hbound j)).2⟩

section

variable {m : ℝ} (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
include hm h

/-- The resolvent symbol `1 / (E p + m)` inverts `E p + m` for almost every `p ∈ [-π, π]^d`. -/
private theorem ae_latticeLaplacianSymbol_add_mul_inv :
    ∀ᵐ p ∂volume.restrict (Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π),
      (latticeLaplacianSymbol p + m) * (latticeLaplacianSymbol p + m)⁻¹ = 1 := by
  rcases hm.lt_or_eq with hm | rfl
  · exact ae_of_all _ fun p ↦
      mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (latticeLaplacianSymbol_nonneg p) hm).ne'
  have : NeZero d := ⟨by have := h.resolve_left (lt_irrefl _); omega⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : Fin d → ℝ))] with p hp h0
  rw [add_zero, mul_inv_cancel₀ (latticeLaplacianSymbol_pos hp h0).ne']

/-- The integrand of the lattice Green function is integrable. -/
theorem integrableOn_cos_mul_inv_latticeLaplacianSymbol_add (x : Fin d → ℤ) :
    IntegrableOn (fun p : Fin d → ℝ ↦ cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) := by
  refine (integrableOn_inv_latticeLaplacianSymbol_add hm h).bdd_mul (c := 1)
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  exact abs_cos_le_one _

/-- The integrand of the lattice Green function with `sin` in place of `cos` is integrable. -/
theorem integrableOn_sin_mul_inv_latticeLaplacianSymbol_add (x : Fin d → ℤ) :
    IntegrableOn (fun p : Fin d → ℝ ↦ sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) := by
  refine (integrableOn_inv_latticeLaplacianSymbol_add hm h).bdd_mul (c := 1)
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  exact abs_sin_le_one _

/-- **The equation of the lattice Green function**, `(m - Δ) G_m = δ₀`, for `m > 0`, or `m = 0` and
`d ≥ 3`. -/
theorem add_mul_latticeGreen_sub_sum_eq_ite (x : Fin d → ℤ) :
    (2 * d + m) * latticeGreen m x -
      ∑ i, (latticeGreen m (x + Pi.single i 1) + latticeGreen m (x - Pi.single i 1)) =
        if x = 0 then 1 else 0 := by
  have hint := integrableOn_cos_mul_inv_latticeLaplacianSymbol_add hm h
  have hsum : (2 * d + m) * (∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
      cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) -
      ∑ i, ((∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
          cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
            (latticeLaplacianSymbol p + m)⁻¹) +
        ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
          cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
            (latticeLaplacianSymbol p + m)⁻¹) = if x = 0 then (2 * π) ^ d else 0 := by
    rw [show (if x = 0 then (2 * π) ^ d else 0 : ℝ) = _ by
      simpa using (integral_Icc_cos_sum_mul_intCast x).symm]
    refine (const_mul_integral_sub_sum (hint x) (fun i ↦ hint (x + Pi.single i 1))
      (fun i ↦ hint (x - Pi.single i 1)) _).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_latticeLaplacianSymbol_add_mul_inv hm h] with p hp
    exact (mul_cos_sub_sum_cos_eq m p x).trans (by rw [hp, mul_one])
  simp only [latticeGreen_def, ← mul_add, ← mul_sum]
  rw [mul_left_comm, ← mul_sub, hsum]
  split_ifs
  · exact inv_mul_cancel₀ (by positivity)
  · exact mul_zero _

/-- **The lattice Green function as an integral of plane waves**,
`G_m x = (2π)^{-d} ∫_{[-π,π]^d} e^{i p·x} / (E p + m) dp`, for `m > 0`, or `m = 0` and `d ≥ 3`. -/
theorem ofReal_latticeGreen (x : Fin d → ℤ) :
    (latticeGreen m x : ℂ) = ((2 * π : ℂ) ^ d)⁻¹ *
      ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
        Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) / (latticeLaplacianSymbol p + m : ℝ) := by
  have hsplit (p : Fin d → ℝ) :
      Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) / (latticeLaplacianSymbol p + m : ℝ) =
        (cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ : ℝ) +
          (sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, div_eq_mul_inv]
    push_cast
    ring
  have hcos : Integrable (fun p : Fin d → ℝ ↦
      ((cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ : ℝ) : ℂ))
      (volume.restrict (Set.Icc (fun _ ↦ -π) fun _ ↦ π)) :=
    Integrable.ofReal (integrableOn_cos_mul_inv_latticeLaplacianSymbol_add hm h x)
  have hsin' : Integrable (fun p : Fin d → ℝ ↦
      ((sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ : ℝ) : ℂ) * Complex.I)
      (volume.restrict (Set.Icc (fun _ ↦ -π) fun _ ↦ π)) :=
    (Integrable.ofReal (integrableOn_sin_mul_inv_latticeLaplacianSymbol_add hm h x)).mul_const _
  simp_rw [hsplit]
  rw [integral_add hcos hsin', integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_sin_mul_inv_latticeLaplacianSymbol_add, latticeGreen_def]
  push_cast
  ring

/-- **Decay of the lattice Green function.** For `m > 0`, or `m = 0` and `d ≥ 3`, the Green function
`G_m x` tends to `0` as `x → ∞` in `ℤ^d`, by the Riemann–Lebesgue lemma. -/
theorem tendsto_latticeGreen_cofinite :
    Tendsto (latticeGreen m : (Fin d → ℤ) → ℝ) cofinite (𝓝 0) := by
  have hRL := ((tendsto_integral_exp_smul_cocompact
    ((Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π).indicator
      fun p ↦ (((latticeLaplacianSymbol p + m : ℝ) : ℂ)⁻¹)) volume).comp
        tendsto_waveForm_cofinite_cocompact).const_mul
        ((2 * π : ℂ) ^ d)⁻¹
  rw [mul_zero] at hRL
  refine (tendsto_ofReal_iff (x := 0)).1 ?_
  rw [Complex.ofReal_zero]
  refine hRL.congr fun x ↦ ?_
  rw [ofReal_latticeGreen hm h, Function.comp_apply, ← integral_indicator measurableSet_Icc]
  congr 2
  funext p
  by_cases hp : p ∈ Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Circle.smul_def, fourierChar_apply,
      waveForm_apply, smul_eq_mul, div_eq_mul_inv]
    congr 3
    push_cast
    field_simp
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero]

end

end TauCeti
