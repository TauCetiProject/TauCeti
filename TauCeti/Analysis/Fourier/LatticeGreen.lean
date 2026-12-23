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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight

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
* `TauCeti.latticeGreen_eq`: the equation `(m - Δ) G_m = δ₀`.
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

@[simp]
theorem latticeLaplacianSymbol_zero : latticeLaplacianSymbol (0 : Fin d → ℝ) = 0 := by
  simp [latticeLaplacianSymbol_def]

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

/-- `∫_{-π}^{π} e^{i n t} dt` is `2π` for `n = 0` and `0` for the other integers `n`. -/
private theorem integral_exp_int_mul (n : ℤ) :
    ∫ t in Set.Icc (-π) π, Complex.exp (t * n * Complex.I) = if n = 0 then (2 * π : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  split_ifs with hn
  · simp only [hn, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (n * Complex.I : ℂ) ≠ 0 := by simp [hn]
    have hperiod : Complex.exp (n * Complex.I * (π : ℝ)) =
        Complex.exp (n * Complex.I * (-π : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    simp_rw [mul_assoc, mul_comm ((_ : ℝ) : ℂ)]
    rw [integral_exp_mul_complex hc, hperiod, sub_self, zero_div]

/-- `∫_{[-π,π]^d} e^{i p·x} dp` is `(2π)^d` for `x = 0` and `0` for the other points of `ℤ^d`. -/
private theorem integral_exp_sum_mul (x : Fin d → ℤ) :
    ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π, Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) =
      if x = 0 then (2 * π : ℂ) ^ d else 0 := by
  have hprod (p : Fin d → ℝ) : Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) =
      ∏ j, Complex.exp (p j * x j * Complex.I) := by
    rw [← Complex.exp_sum, ← sum_mul]
    push_cast
    rfl
  simp_rw [hprod]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod fun (j : Fin d) (t : ℝ) ↦ Complex.exp (t * x j * Complex.I)]
  simp_rw [integral_exp_int_mul]
  split_ifs with hx
  · simp [hx]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ j) (by simpa using hj)

/-- `∫_{[-π,π]^d} cos (p·x) dp` is `(2π)^d` for `x = 0` and `0` for the other points of `ℤ^d`. -/
private theorem integral_cos_sum_mul (x : Fin d → ℤ) :
    ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π, cos (∑ j, p j * x j) =
      if x = 0 then (2 * π) ^ d else 0 := by
  have hint : IntegrableOn (fun p : Fin d → ℝ ↦ Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I))
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have h := congrArg Complex.re (integral_exp_sum_mul x)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at h
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  split_ifs
  · norm_cast
  · simp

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

section

variable {m : ℝ} (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
include hm h

/-- The integrand of the lattice Green function is integrable. -/
theorem integrableOn_cos_mul_inv_latticeLaplacianSymbol_add (x : Fin d → ℤ) :
    IntegrableOn (fun p : Fin d → ℝ ↦ cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) := by
  refine (integrableOn_inv_latticeLaplacianSymbol_add hm h).bdd_mul (c := 1)
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  exact abs_cos_le_one _

/-- **The equation of the lattice Green function**, `(m - Δ) G_m = δ₀`, for `m > 0`, or `m = 0` and
`d ≥ 3`. -/
theorem latticeGreen_eq (x : Fin d → ℤ) :
    (2 * d + m) * latticeGreen m x -
      ∑ i, (latticeGreen m (x + Pi.single i 1) + latticeGreen m (x - Pi.single i 1)) =
        if x = 0 then 1 else 0 := by
  have hint := integrableOn_cos_mul_inv_latticeLaplacianSymbol_add hm h
  have hshift (p : Fin d → ℝ) (i : Fin d) (a : ℤ) :
      ∑ j, p j * ((x + Pi.single i a : Fin d → ℤ) j : ℝ) = ∑ j, p j * x j + p i * a := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, add_right_inj]
    rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  -- The integrand of the left-hand side is `cos (p·x) (E p + m) / (E p + m)`.
  have hpt (p : Fin d → ℝ) :
      (2 * d + m) * (cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) -
      ∑ i, (cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
          (latticeLaplacianSymbol p + m)⁻¹ +
        cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
          (latticeLaplacianSymbol p + m)⁻¹) =
      cos (∑ j, p j * x j) *
        ((latticeLaplacianSymbol p + m) * (latticeLaplacianSymbol p + m)⁻¹) := by
    have hi (i : Fin d) : cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) +
        cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) =
          2 * cos (∑ j, p j * x j) * cos (p i) := by
      rw [sub_eq_add_neg, ← Pi.single_neg, hshift, hshift]
      push_cast
      rw [mul_one, mul_neg_one, ← sub_eq_add_neg, cos_add, cos_sub]
      ring
    have hE : latticeLaplacianSymbol p = 2 * d - 2 * ∑ i, cos (p i) := by
      rw [latticeLaplacianSymbol_def, sum_sub_distrib]
      simp [mul_sub]
    simp_rw [← add_mul, hi]
    rw [← sum_mul, ← mul_sum]
    linear_combination (-cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) * hE
  have hae : ∀ᵐ p ∂volume.restrict (Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π),
      (latticeLaplacianSymbol p + m) * (latticeLaplacianSymbol p + m)⁻¹ = 1 := by
    rcases hm.lt_or_eq with hm | rfl
    · exact ae_of_all _ fun p ↦
        mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (latticeLaplacianSymbol_nonneg p) hm).ne'
    have : NeZero d := ⟨by have := h.resolve_left (lt_irrefl _); omega⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Fin d → ℝ))] with p hp h0
    rw [add_zero, mul_inv_cancel₀ (latticeLaplacianSymbol_pos hp h0).ne']
  have hsum : (2 * d + m) * (∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
      cos (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹) -
      ∑ i, ((∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
          cos (∑ j, p j * ((x + Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
            (latticeLaplacianSymbol p + m)⁻¹) +
        ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
          cos (∑ j, p j * ((x - Pi.single i 1 : Fin d → ℤ) j : ℝ)) *
            (latticeLaplacianSymbol p + m)⁻¹) = if x = 0 then (2 * π) ^ d else 0 := by
    rw [← integral_cos_sum_mul x]
    refine (const_mul_integral_sub_sum (hint x) (fun i ↦ hint (x + Pi.single i 1))
      (fun i ↦ hint (x - Pi.single i 1)) _).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    exact (hpt p).trans (by rw [hp, mul_one])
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
  have hsin : IntegrableOn (fun p : Fin d → ℝ ↦
      sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π) := by
    refine (integrableOn_inv_latticeLaplacianSymbol_add hm h).bdd_mul (c := 1)
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    exact abs_sin_le_one _
  -- The integral of the odd part vanishes.
  have hodd : ∫ p in Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π,
      sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹ = 0 := by
    have hneg := (Measure.measurePreserving_neg
      (volume : Measure (Fin d → ℝ))).setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
      (fun p : Fin d → ℝ ↦ sin (∑ j, p j * x j) * (latticeLaplacianSymbol p + m)⁻¹)
      (Set.Icc (fun _ ↦ -π) fun _ ↦ π)
    have hset : Neg.neg ⁻¹' Set.Icc (fun _ : Fin d ↦ -π) (fun _ ↦ π) =
        Set.Icc (fun _ ↦ -π) fun _ ↦ π := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.neg_apply, neg_le_neg_iff, neg_le]
      exact and_comm
    rw [hset] at hneg
    simp only [latticeLaplacianSymbol_neg, Pi.neg_apply, neg_mul, sum_neg_distrib, sin_neg,
      integral_neg] at hneg
    linarith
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
    (Integrable.ofReal hsin).mul_const _
  simp_rw [hsplit]
  rw [integral_add hcos hsin', integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, hodd, latticeGreen_def]
  push_cast
  ring

/-- **Decay of the lattice Green function.** For `m > 0`, or `m = 0` and `d ≥ 3`, the Green function
`G_m x` tends to `0` as `x → ∞` in `ℤ^d`, by the Riemann–Lebesgue lemma. -/
theorem tendsto_latticeGreen_cofinite :
    Tendsto (latticeGreen m : (Fin d → ℤ) → ℝ) cofinite (𝓝 0) := by
  -- The linear forms `p ↦ -(2π)⁻¹ p·x` leave every compact set.
  let w (x : Fin d → ℤ) : StrongDual ℝ (Fin d → ℝ) :=
    ∑ j, (-(2 * π)⁻¹ * (x j : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
  have hw (x : Fin d → ℤ) (p : Fin d → ℝ) : w x p = -(2 * π)⁻¹ * ∑ j, p j * x j := by
    simp only [w, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hwlim : Tendsto w cofinite (cocompact _) := by
    refine tendsto_cofinite_cocompact_iff.2 fun K hK ↦ ?_
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine (Set.finite_Icc (fun _ : Fin d ↦ -⌈2 * π * C⌉) fun _ ↦ ⌈2 * π * C⌉).subset fun x hx ↦ ?_
    have hbound (j : Fin d) : |x j| ≤ ⌈2 * π * C⌉ := by
      have h₁ : |(2 * π)⁻¹ * (x j : ℝ)| ≤ C := by
        have h₂ := (w x).le_opNorm (Pi.single j 1)
        rw [hw, sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.norm_single, norm_one,
          mul_one] at h₂
        simpa using h₂.trans (hC _ hx)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        inv_mul_le_iff₀ (by positivity)] at h₁
      exact_mod_cast h₁.trans (Int.le_ceil _)
    exact ⟨fun j ↦ (abs_le.1 (hbound j)).1, fun j ↦ (abs_le.1 (hbound j)).2⟩
  have hRL := ((tendsto_integral_exp_smul_cocompact
    ((Set.Icc (fun _ : Fin d ↦ -π) fun _ ↦ π).indicator
      fun p ↦ (((latticeLaplacianSymbol p + m : ℝ) : ℂ)⁻¹)) volume).comp hwlim).const_mul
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
      hw, smul_eq_mul, div_eq_mul_inv]
    congr 3
    push_cast
    field_simp
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero]

end

end TauCeti
