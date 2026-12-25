/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation

/-!
# Summing Schwartz functions over a lattice

A Schwartz function decays faster than every power of `‖x‖`, while the power `‖x‖ ^ r` is
summable over a discrete subgroup `L` of a finite-dimensional real normed space as soon as
`r < -rank L` (Mathlib's `ZLattice.summable_norm_sub_rpow`). Comparing the two, every translate
`ℓ ↦ f (v + ℓ)` of a Schwartz function is absolutely summable over `L`. By Peetre's inequality
`1 + ‖ℓ‖ ≤ (1 + ‖x‖) (1 + ‖x + ℓ‖)` the domination is uniform for `x` in a ball, so the
periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` is continuous.

The summability of both sides and the continuity of the periodization are the analytic inputs
to Poisson summation over a full lattice `L` in a finite-dimensional real inner product space,
which is not proved here,

`∑' ℓ : L, f (v + ℓ) = (covolume L)⁻¹ * ∑' m : L^∨, exp (2πi ⟪v, m⟫) • 𝓕 f m`,

for a Schwartz function `f`. The lattice side is summable by the comparison above, and the dual
side because the Fourier transform of a Schwartz function is again a Schwartz function and the
phases `exp (2πi ⟪v, m⟫)` have norm one. Both are recorded on their own, in absolute form and in
the plain form for a complete codomain, so that each side can be manipulated on its own.

## Main statements

* `SchwartzMap.summable_norm_apply_sum_intCast_smul` gives absolute summability in
  orthonormal coordinates using `ZLattice.summable_norm_poisson_left`.
* `SchwartzMap.summable_norm_apply_intCast` specializes this to integer samples on `ℝ`.
* `ZLattice.summable_norm_poisson_left`, `ZLattice.summable_poisson_left`: the translates of a
  Schwartz function are (absolutely) summable over a discrete subgroup `L`.
* `ZLattice.summable_one_add_norm_pow_mul_norm`: on `L`, a Schwartz function stays summable after
  multiplication by any power of `1 + ‖ℓ‖`.
* `ZLattice.exists_summable_forall_norm_poisson_left_le`: these translates are dominated by one
  summable family, uniformly for `x` in a ball.
* `ZLattice.continuous_tsum_poisson_left`: hence the periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` is
  continuous.
* `ZLattice.summable_norm_poisson_right_smul`, `ZLattice.summable_poisson_right_smul`: the
  Fourier transform of a Schwartz function, twisted by the phases `exp (2πi ⟪v, m⟫)`, is
  (absolutely) summable over the dual `L^∨` of a full lattice `L`.
* `ZLattice.summable_norm_poisson_right`, `ZLattice.summable_poisson_right`: the same for a
  complex-valued Schwartz function, with the summand `𝓕 f m * exp (2πi ⟪v, m⟫)`.
* `SchwartzMap.summable_norm_apply_add_smul`: the samples on a translate `v + h L` of a scaled
  lattice are absolutely summable; by `SchwartzMap.exists_tsum_norm_apply_add_smul_le` the sums are
  bounded, uniformly in `v` and in `h ≥ δ > 0`.
* `SchwartzMap.exists_tsum_norm_apply_inv_smul_le`: the absolute sum over the nonzero points of the
  scaled lattice `h⁻¹ L` is at most `C h ^ K` for all `h > 0`, if `K` is at least the rank of `L`.
* `SchwartzMap.exists_tsum_indicator_compl_smul_le`: the absolute sum over the points of `v + h L`
  outside a window that contains the ball of radius `ρ h ^ (-a)` is at most `C h ^ K`, for every
  `K`.
-/

public section

open Complex Filter Module Topology
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform

namespace ZLattice

section Left

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function are absolutely summable over a discrete
subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_norm_poisson_left (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ ‖f (v + ℓ)‖ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r < -finrank ℤ L := ⟨-finrank ℤ L - 1, by linarith⟩
  -- The points `v + ℓ` leave every compact set of `E`, because `L` is closed and discrete.
  have hL : Tendsto ((↑) : L → E) cofinite (cocompact E) :=
    L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›)
  have ht : Tendsto (fun ℓ : L ↦ v + (ℓ : E)) cofinite (cocompact E) :=
    (Homeomorph.addLeft v).isClosedEmbedding.tendsto_cocompact.comp hL
  refine summable_of_isBigO ((summable_norm_sub_rpow L r hr (-v)).congr fun ℓ ↦ ?_)
    ((f.isBigO_cocompact_rpow r).comp_tendsto ht).norm_left
  simp [add_comm]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function with values in a Banach space are
summable over a discrete subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ f (v + ℓ) :=
  (summable_norm_poisson_left L f v).of_norm

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, a Schwartz function
decays faster than every power of `1 + ‖ℓ‖`: the family `ℓ ↦ (1 + ‖ℓ‖) ^ k * ‖f ℓ‖` is summable
for every `k`. -/
theorem summable_one_add_norm_pow_mul_norm (f : 𝓢(E, F)) (k : ℕ) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ k * ‖f ℓ‖ :=
  summable_one_add_norm_pow_mul_norm_of_decay L (fun N ↦ ⟨_, fun y ↦ by
    simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
      le_rfl le_rfl y⟩) k

/-- The translates `ℓ ↦ f (x + ℓ)` of a Schwartz function are dominated, uniformly for `x` in a
closed ball, by a single summable family over a discrete subgroup `L`. -/
theorem exists_summable_forall_norm_poisson_left_le (f : 𝓢(E, F)) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  set k := finrank ℤ L + 1
  obtain ⟨C, -, hC⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) k
  refine ⟨fun ℓ ↦ C * (1 + R) ^ k * ((1 + ‖(ℓ : E)‖) ^ k)⁻¹,
    (summable_one_add_norm_pow_inv L (r := k) (by omega)).mul_left _, fun ℓ x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  refine hC (1 + R) (x + ℓ) (ℓ : E) ?_
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have := norm_sub_le (x + ℓ) x
  rw [add_sub_cancel_left] at this
  nlinarith [norm_nonneg x, norm_nonneg (x + ℓ)]

/-- The periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` of a Schwartz function over a discrete subgroup
`L` is continuous. -/
theorem continuous_tsum_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) :
    Continuous fun x : E ↦ ∑' ℓ : L, f (x + ℓ) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_poisson_left_le L f (‖x₀‖ + 1)
  have : ContinuousOn (fun x : E ↦ ∑' ℓ : L, f (x + ℓ)) (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun ℓ ↦ (f.continuous.comp (continuous_add_const _)).continuousOn) hu
      fun ℓ x hx ↦ hle ℓ x <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

end Left

section Right

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The Fourier transform of a Schwartz function, twisted by the phases `exp (2πi ⟪v, m⟫)`, is
absolutely summable over the dual `L^∨` of a full lattice `L`: the dual side of Poisson
summation. -/
theorem summable_norm_poisson_right_smul (f : 𝓢(E, F)) (v : E) :
    Summable fun m : dual L ↦ ‖cexp (2 * π * I * ⟪v, (m : E)⟫) • 𝓕 (f : E → F) m‖ := by
  have hphase (m : dual L) : ‖cexp (2 * π * I * ⟪v, (m : E)⟫)‖ = 1 := by
    rw [norm_exp]
    simp
  simpa [norm_smul, hphase, SchwartzMap.fourier_coe] using
    summable_norm_poisson_left (dual L) (𝓕 f) 0

/-- The Fourier transform of a Schwartz function with values in a complex Banach space, twisted by
the phases `exp (2πi ⟪v, m⟫)`, is summable over the dual `L^∨` of a full lattice `L`. -/
theorem summable_poisson_right_smul [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun m : dual L ↦ cexp (2 * π * I * ⟪v, (m : E)⟫) • 𝓕 (f : E → F) m :=
  (summable_norm_poisson_right_smul L f v).of_norm

/-- The Fourier transform of a complex-valued Schwartz function, times the phases
`exp (2πi ⟪v, m⟫)`, is absolutely summable over the dual `L^∨` of a full lattice `L`. -/
theorem summable_norm_poisson_right (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun m : dual L ↦ ‖𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫)‖ :=
  (summable_norm_poisson_right_smul L f v).congr fun m ↦ by rw [smul_eq_mul, mul_comm]

/-- The Fourier transform of a complex-valued Schwartz function, times the phases
`exp (2πi ⟪v, m⟫)`, is summable over the dual `L^∨` of a full lattice `L`: the dual side of
Poisson summation. -/
theorem summable_poisson_right (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun m : dual L ↦ 𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫) :=
  (summable_norm_poisson_right L f v).of_norm

end Right

end ZLattice

namespace SchwartzMap

section ScaledLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The samples of a Schwartz function on a translate `v + h L` of a scaled discrete subgroup,
`h ≠ 0`, are absolutely summable. -/
theorem summable_norm_apply_add_smul (f : 𝓢(E, F)) (L : Submodule ℤ E) [DiscreteTopology L]
    {h : ℝ} (hh : h ≠ 0) (v : E) : Summable fun ℓ : L ↦ ‖f (v + h • (ℓ : E))‖ := by
  simpa [smul_add, smul_inv_smul₀ hh] using
    ZLattice.summable_norm_poisson_left L (f.dilate hh) (h⁻¹ • v)

/-- The absolute sums of a Schwartz function over the translates `v + h L` of a scaled discrete
subgroup are bounded, uniformly in `v` and in `h ≥ δ`, for every `δ > 0`. -/
theorem exists_tsum_norm_apply_add_smul_le (f : 𝓢(E, F)) (L : Submodule ℤ E) [DiscreteTopology L]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ h : ℝ, δ ≤ h → ∀ v : E, ∑' ℓ : L, ‖f (v + h • (ℓ : E))‖ ≤ C := by
  set k := finrank ℤ L + 1
  obtain ⟨C₁, hC₁⟩ := ZLattice.exists_tsum_add_smul_le L (k := k) (by omega)
  obtain ⟨C₂, hC₂₀, hC₂⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) k
  refine ⟨C₁ * (C₂ * (min 1 δ ^ k)⁻¹), fun h hh v ↦
    hC₁ h (hδ.trans_le hh) v (‖f ·‖) _ (fun _ ↦ norm_nonneg _) fun x ↦ ?_⟩
  calc ‖f x‖ ≤ C₂ * 1 * ((1 + ‖x‖) ^ k)⁻¹ := by simpa using hC₂ 1 x x (by simp)
    _ ≤ C₂ * ((min 1 δ ^ k)⁻¹ * min 1 h ^ k) * ((1 + ‖x‖) ^ k)⁻¹ := by
      gcongr
      rw [one_le_inv_mul₀ (by positivity)]
      gcongr
    _ = _ := by ring

/-- For `h ≥ 1`, the absolute sum of a Schwartz function over `h⁻¹ L` is at most `C h ^ rank L`.
The sum is split into the residue classes modulo `⌈h⌉ L`, whose number is `⌈h⌉ ^ rank L`. -/
private theorem exists_tsum_norm_apply_inv_smul_le_of_one_le (f : 𝓢(E, F)) (L : Submodule ℤ E)
    [DiscreteTopology L] :
    ∃ C, ∀ h : ℝ, 1 ≤ h → ∑' ℓ : L, ‖f (h⁻¹ • (ℓ : E))‖ ≤ C * h ^ finrank ℤ L := by
  obtain ⟨C, hC⟩ := f.exists_tsum_norm_apply_add_smul_le L one_pos
  refine ⟨C * 2 ^ finrank ℤ L, fun h hh ↦ ?_⟩
  have hh₀ : 0 < h := one_pos.trans_le hh
  set m := ⌈h⌉₊
  have hm : h ≤ m := Nat.le_ceil h
  have : NeZero m := ⟨(Nat.ceil_pos.2 hh₀).ne'⟩
  have hC₀ : 0 ≤ C := (tsum_nonneg fun _ ↦ norm_nonneg _).trans (hC 1 le_rfl 0)
  -- Division with remainder by `m` in the coordinates of a basis of `L`.
  let b := finBasis ℤ L
  let r (c : Fin (finrank ℤ L) → Fin m) : L := b.equivFun.symm fun i ↦ ((c i : ℕ) : ℤ)
  let e : L ≃ (Fin (finrank ℤ L) → Fin m) × L :=
    (b.equivFun.toEquiv.trans ((Equiv.piCongrRight fun _ ↦ Int.divModEquiv m).trans
      (Equiv.arrowProdEquivProdArrow _ _ _))).trans
      ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr b.equivFun.symm.toEquiv))
  have he (c : Fin (finrank ℤ L) → Fin m) (ℓ : L) : e.symm (c, ℓ) = r c + (m : ℤ) • ℓ := by
    apply b.equivFun.injective
    ext i
    simp [e, r, Equiv.arrowProdEquivProdArrow, Int.divModEquiv, -Basis.equivFun_symm_apply,
      -Basis.equivFun_apply, add_comm, mul_comm]
  have hpt (c : Fin (finrank ℤ L) → Fin m) (ℓ : L) :
      h⁻¹ • (e.symm (c, ℓ) : E) = h⁻¹ • (r c : E) + (h⁻¹ * m) • (ℓ : E) := by
    rw [he, Submodule.coe_add, smul_add, Submodule.coe_smul, natCast_zsmul, mul_smul,
      Nat.cast_smul_eq_nsmul]
  have hs : Summable fun ℓ : L ↦ ‖f (h⁻¹ • (ℓ : E))‖ := by
    simpa using f.summable_norm_apply_add_smul L (inv_ne_zero hh₀.ne') 0
  calc ∑' ℓ : L, ‖f (h⁻¹ • (ℓ : E))‖
      = ∑ c, ∑' ℓ : L, ‖f (h⁻¹ • (r c : E) + (h⁻¹ * m) • (ℓ : E))‖ := by
        have hs' := e.symm.summable_iff.2 hs
        simp only [Function.comp_def] at hs'
        rw [← e.symm.tsum_eq, hs'.tsum_prod, tsum_fintype]
        simp only [hpt]
    _ ≤ ∑ _c : Fin (finrank ℤ L) → Fin m, C := by
        gcongr with c
        exact hC _ (by rwa [le_inv_mul_iff₀ hh₀, mul_one]) _
    _ = C * (m : ℝ) ^ finrank ℤ L := by simp [mul_comm]
    _ ≤ C * (2 * h) ^ finrank ℤ L := by
        gcongr
        linarith [Nat.ceil_lt_add_one hh₀.le]
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The absolute sum of a Schwartz function over the nonzero points of the scaled discrete subgroup
`h⁻¹ L` is at most `C h ^ K` for all `h > 0`, if `K` is at least the rank of `L`. -/
theorem exists_tsum_norm_apply_inv_smul_le (f : 𝓢(E, F)) (L : Submodule ℤ E) [DiscreteTopology L]
    {K : ℕ} (hK : finrank ℤ L ≤ K) :
    ∃ C, ∀ h : ℝ, 0 < h → ∑' ℓ : {ℓ : L // ℓ ≠ 0}, ‖f (h⁻¹ • (ℓ : E))‖ ≤ C * h ^ K := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := f.decay (K + 1) 0
  simp only [norm_iteratedFDeriv_zero] at hC₁
  obtain ⟨C₂, hC₂⟩ := f.exists_tsum_norm_apply_inv_smul_le_of_one_le L
  have hsum := (ZLattice.summable_norm_pow_inv L (K + 1) (by omega)).subtype fun ℓ ↦ ℓ ≠ 0
  set S := ∑' ℓ : {ℓ : L // ℓ ≠ 0}, ‖(ℓ : L)‖⁻¹ ^ (K + 1)
  have hS₀ : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨max (C₁ * S) C₂, fun h hh ↦ ?_⟩
  have hs : Summable fun ℓ : L ↦ ‖f (h⁻¹ • (ℓ : E))‖ := by
    simpa using f.summable_norm_apply_add_smul L (inv_ne_zero hh.ne') 0
  rcases le_total h 1 with h₁ | h₁
  · have hle (ℓ : {ℓ : L // ℓ ≠ 0}) :
        ‖f (h⁻¹ • (ℓ : E))‖ ≤ C₁ * h ^ (K + 1) * ‖(ℓ : L)‖⁻¹ ^ (K + 1) := by
      have hℓ : 0 < ‖(ℓ : E)‖ := by simpa using ℓ.property
      have := hC₁ (h⁻¹ • (ℓ : E))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le, mul_pow, inv_pow] at this
      rw [← Submodule.norm_coe, inv_pow]
      field_simp at this ⊢
      linarith
    calc _ ≤ ∑' ℓ : {ℓ : L // ℓ ≠ 0}, C₁ * h ^ (K + 1) * ‖(ℓ : L)‖⁻¹ ^ (K + 1) :=
          (hs.subtype _).tsum_le_tsum hle (hsum.mul_left _)
      _ = C₁ * S * h ^ (K + 1) := by rw [tsum_mul_left, mul_right_comm]
      _ ≤ C₁ * S * h ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le h₁ K.le_succ)
            (mul_nonneg hC₁₀.le hS₀)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hC₂₀ : 0 ≤ C₂ := by
      simpa using (tsum_nonneg fun _ ↦ norm_nonneg _).trans (hC₂ 1 le_rfl)
    calc _ ≤ ∑' ℓ : L, ‖f (h⁻¹ • (ℓ : E))‖ :=
          hs.tsum_subtype_le _ {ℓ : L | ℓ ≠ 0} fun _ ↦ norm_nonneg _
      _ ≤ C₂ * h ^ finrank ℤ L := hC₂ h h₁
      _ ≤ C₂ * h ^ K := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Lattice points outside a growing window contribute negligibly.** Fix `ρ, a > 0` and a
discrete subgroup `L`. The absolute sum of a Schwartz function over the points of `v + h L` outside
a window `W` that contains the closed ball of radius `ρ h ^ (-a)` about the origin is at most
`C h ^ K`, with `C` independent of `h > 0`, `v` and `W`. -/
theorem exists_tsum_indicator_compl_smul_le (f : 𝓢(E, F)) (L : Submodule ℤ E) [DiscreteTopology L]
    {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (K : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h → ∀ v : E, ∀ W : Set E, Metric.closedBall 0 (ρ * h ^ (-a)) ⊆ W →
      ∑' ℓ : L, Wᶜ.indicator (fun x ↦ ‖f x‖) (v + h • (ℓ : E)) ≤ C * h ^ K := by
  set k := finrank ℤ L + 1
  obtain ⟨C₁, hC₁⟩ := ZLattice.exists_tsum_add_smul_le L (k := k) (by omega)
  obtain ⟨N, hN⟩ := exists_nat_ge ((K + k : ℕ) / a)
  rw [div_le_iff₀ ha] at hN
  obtain ⟨C₂, hC₂₀, hC₂⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) (N + k)
  refine ⟨C₁ * (C₂ * (1 + (ρ ^ N)⁻¹)), fun h hh v W hW ↦ ?_⟩
  rw [mul_assoc]
  refine (hC₁ h hh v _ _ (Set.indicator_nonneg fun _ _ ↦ norm_nonneg _)
    fun x ↦ Set.indicator_apply_le' (fun hx ↦ ?_) fun _ ↦ by positivity)
  -- Outside the window, `N` of the powers of `1 + ‖x‖` give the factor `h ^ K (min 1 h) ^ k`.
  have hNle : ((1 + ‖x‖) ^ N)⁻¹ ≤ (1 + (ρ ^ N)⁻¹) * (h ^ K * min 1 h ^ k) := by
    rcases le_total 1 h with h₁ | h₁
    · rw [min_eq_left h₁, one_pow, mul_one]
      calc ((1 + ‖x‖) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
        _ ≤ (1 + (ρ ^ N)⁻¹) * h ^ K := one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ h₁)
    have hx' : ρ * h ^ (-a) < ‖x‖ := by simpa using fun hx' ↦ hx (hW hx')
    have hrpow : (h ^ (K + k))⁻¹ ≤ (h ^ (-a)) ^ N := by
      rw [← Real.rpow_mul_natCast hh.le, ← Real.rpow_natCast, ← Real.rpow_neg hh.le]
      exact Real.rpow_le_rpow_of_exponent_ge hh h₁ (by linarith)
    calc ((1 + ‖x‖) ^ N)⁻¹ ≤ (ρ ^ N * (h ^ (K + k))⁻¹)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          calc ρ ^ N * (h ^ (K + k))⁻¹ ≤ (ρ * h ^ (-a)) ^ N := by rw [mul_pow]; gcongr
            _ ≤ (1 + ‖x‖) ^ N := by gcongr; linarith
      _ = (ρ ^ N)⁻¹ * (h ^ K * min 1 h ^ k) := by
          rw [min_eq_right h₁, mul_inv, inv_inv, pow_add]
      _ ≤ _ := by gcongr; linarith
  calc ‖f x‖ ≤ C₂ * 1 ^ (N + k) * ((1 + ‖x‖) ^ (N + k))⁻¹ := hC₂ 1 x x (by simp)
    _ = C₂ * ((1 + ‖x‖) ^ N)⁻¹ * ((1 + ‖x‖) ^ k)⁻¹ := by
      rw [one_pow, mul_one, pow_add, mul_inv, mul_assoc]
    _ ≤ C₂ * ((1 + (ρ ^ N)⁻¹) * (h ^ K * min 1 h ^ k)) * ((1 + ‖x‖) ^ k)⁻¹ := by gcongr
    _ = _ := by ring

end ScaledLattice

end SchwartzMap

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- A Schwartz function is absolutely summable over the points `∑ i, n i • o i`, `n ∈ ℤ^ι`, of the
lattice spanned by an orthonormal basis `o`. -/
theorem SchwartzMap.summable_norm_apply_sum_intCast_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (o : OrthonormalBasis ι ℝ E) :
    Summable fun n : ι → ℤ ↦ ‖f (∑ i, (n i : ℝ) • o i)‖ := by
  have : FiniteDimensional ℝ E := o.toBasis.finiteDimensional_of_finite
  have h := ZLattice.summable_norm_poisson_left (Submodule.span ℤ (Set.range o.toBasis)) f 0
  simp only [zero_add] at h
  simpa only [Function.comp_def, LinearEquiv.coe_toEquiv, o.coe_latticeEquiv] using
    o.latticeEquiv.toEquiv.summable_iff.2 h

end

/-- The integer samples of a Schwartz function on `ℝ` are absolutely summable. -/
theorem SchwartzMap.summable_norm_apply_intCast {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ, F)) :
    Summable fun n : ℤ ↦ ‖f (n : ℝ)‖ := by
  have h := f.summable_norm_apply_sum_intCast_smul (OrthonormalBasis.singleton Unit ℝ)
  have hinj : Function.Injective (fun (n : ℤ) (_ : Unit) ↦ n) := fun _ _ hn ↦ congrFun hn ()
  simpa only [Function.comp_def, Finset.univ_unique, OrthonormalBasis.singleton_apply,
    smul_eq_mul, mul_one, Finset.sum_singleton] using h.comp_injective hinj
