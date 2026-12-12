/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.TimeIndependent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Holder.Trigonometric

/-!
# The interpolation inequality for the spatial gradient is sharp

For `u` in the bounded order-two parabolic Hölder space `C_b^{2+α,1+α/2}(E × [a, b])`, the
interpolation inequality `TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivL_le` bounds the
spatial gradient at every scale `ε > 0`:

`‖D_x u‖_∞ ≤ 2 ‖u‖_∞ / ε + ‖D_x² u‖_∞ ε`.

This file shows that the form of this inequality cannot be improved beyond its constants. The
witnesses are the time-independent cosine waves `u(x, t) = cos (ℓ x)`, for a continuous linear
functional `ℓ` on `E`. They lie in the space for `α ≤ 1`
(`TauCeti.ParabolicC2HolderSpace.exists_coe_eq_cos_comp`) and have

`‖u‖_∞ = 1`, `‖D_x u‖_∞ = ‖ℓ‖`, `‖D_x² u‖_∞ = ‖ℓ‖²`

(`TauCeti.ParabolicC2HolderSpace.norm_valueL_of_coe_eq_cos_comp`,
`TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivL_of_coe_eq_cos_comp` and, in the same
namespace, `norm_toBoundedContinuousFunction_spatialSecondFDerivL_of_coe_eq_cos_comp`). On the line
with `ℓ x = ω x` this is `u = cos (ω x)`, with norms `1`, `ω` and `ω²`.

Suppose that at one scale `ε > 0` every `u` satisfies
`‖D_x u‖_∞ ≤ A ‖u‖_∞ / ε + B ‖D_x² u‖_∞ ε`. Applied to the cosine wave of frequency
`ω = ‖ℓ‖`, this reads `ω ≤ A / ε + B ω² ε` for every `ω ≥ 0`, and at `ω = 1 / (2 B ε)` it forces
`1 ≤ 4 A B`
(`TauCeti.ParabolicC2HolderSpace.one_le_four_mul_mul_of_forall_norm_spatialFDerivL_le`). With a
single constant, `‖D_x u‖_∞ ≤ C (ε ‖D_x² u‖_∞ + ‖u‖_∞ / ε)` forces `C ≥ 1 / 2`, already at the
frequency `ω = 1 / ε`
(`TauCeti.ParabolicC2HolderSpace.one_half_le_of_forall_norm_spatialFDerivL_le_mul`). The constants
`A = 2`, `B = 1` of the inequality above give `4 A B = 8`.

The cosine waves lie in the space for `α ≤ 1`, and `E` is assumed nontrivial so that, by the
Hahn–Banach theorem, every frequency `ω ≥ 0` is the norm of some functional `ℓ`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.exists_coe_eq_cos_comp`: the cosine wave as an element of
  `C_b^{2+α,1+α/2}(E × [a, b])`.
* `TauCeti.ParabolicC2HolderSpace.spatialFDerivL_slabMk_of_coe_eq_cos_comp` and
  `TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL_slabMk_of_coe_eq_cos_comp`: its spatial
  gradient `-sin (ℓ x) ℓ` and Hessian `-cos (ℓ x) ℓ ⊗ ℓ`.
* `TauCeti.ParabolicC2HolderSpace.one_le_four_mul_mul_of_forall_norm_spatialFDerivL_le`: the
  constants of an interpolation inequality for the gradient satisfy `1 ≤ 4 A B`.
* `TauCeti.ParabolicC2HolderSpace.one_half_le_of_forall_norm_spatialFDerivL_le_mul`: the
  single-constant form, `C ≥ 1 / 2`.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 3
  (interpolation inequalities in parabolic Hölder spaces).
-/

public section

namespace TauCeti

open Set ParabolicSpaceTime Real
open scoped NNReal

namespace ParabolicC2HolderSpace

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
  {hab : a < b}

/-- **The cosine wave in `C_b^{2+α,1+α/2}`.** For `α ≤ 1` and every continuous linear functional
`ℓ`, the time-independent map `(x, t) ↦ cos (ℓ x)` lies in the bounded order-two parabolic Hölder
space on `E × [a, b]`. -/
theorem exists_coe_eq_cos_comp (hα : α ≤ 1) (ℓ : E →L[ℝ] ℝ) :
    ∃ u : ParabolicC2HolderSpace α E ℝ hab,
      ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space) := by
  obtain ⟨g, hg⟩ := CkHolderSpace.exists_coe_eq_cos_comp (k := 2) hα ℓ
  refine ⟨ParabolicCkHolderSpace.equivParabolicC2HolderSpace
    (CkHolderSpace.compSlabSpaceL hab g), fun p ↦ ?_⟩
  rw [ParabolicCkHolderSpace.equivParabolicC2HolderSpace_apply, CkHolderSpace.compSlabSpaceL_apply,
    hg]

section CosineWave

variable {ℓ : E →L[ℝ] ℝ} {u : ParabolicC2HolderSpace α E ℝ hab}

/-- The time slices of the cosine wave are `cos ∘ ℓ`. -/
private theorem slice_eq_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) (t : Icc a b) :
    (fun y ↦ u (slabMk y t)) = fun y ↦ cos (ℓ y) :=
  funext fun y ↦ by rw [hu, space_slabMk]

/-- The spatial gradient of the cosine wave `cos (ℓ x)` is `-sin (ℓ x) ℓ`. -/
theorem spatialFDerivL_slabMk_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) (x : E) (t : Icc a b) :
    spatialFDerivL u (slabMk x t) = -sin (ℓ x) • ℓ := by
  rw [← u.fderiv_eq, slice_eq_of_coe_eq_cos_comp hu, ℓ.hasFDerivAt.cos.fderiv]

/-- The spatial Hessian of the cosine wave `cos (ℓ x)` is `(v, w) ↦ -cos (ℓ x) ℓ v ℓ w`. -/
theorem spatialSecondFDerivL_slabMk_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) (x : E) (t : Icc a b) :
    spatialSecondFDerivL u (slabMk x t) = (-(cos (ℓ x) • ℓ)).smulRight ℓ := by
  have hD : (fun y ↦ spatialFDerivL u (slabMk y t)) = fun y ↦ -sin (ℓ y) • ℓ :=
    funext fun y ↦ spatialFDerivL_slabMk_of_coe_eq_cos_comp hu y t
  rw [← u.fderiv_spatialFDeriv_eq, hD]
  exact (ℓ.hasFDerivAt.sin.fun_neg.smul_const ℓ).fderiv

/-- The supremum of the cosine wave is `1`. -/
theorem norm_valueL_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) :
    ‖valueL u‖ = 1 := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).2 fun p ↦ ?_) ?_
  · rw [valueL_apply, hu, norm_eq_abs]
    exact abs_cos_le_one _
  · have h := (valueL u).norm_coe_le_norm (slabMk 0 ⟨a, left_mem_Icc.2 hab.le⟩)
    rwa [valueL_apply, hu, space_slabMk, map_zero, cos_zero, norm_one] at h

/-- The supremum of the spatial gradient of the cosine wave `cos (ℓ x)` is `‖ℓ‖`. -/
theorem norm_spatialFDerivL_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) :
    ‖spatialFDerivL u‖ = ‖ℓ‖ := by
  have hnorm (x : E) (t : Icc a b) : ‖spatialFDerivL u (slabMk x t)‖ = |sin (ℓ x)| * ‖ℓ‖ := by
    rw [spatialFDerivL_slabMk_of_coe_eq_cos_comp hu, norm_smul, norm_neg, norm_eq_abs]
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg ℓ)).2 fun p ↦ ?_) ?_
  · rw [← slabMk_space_slabTime p, hnorm]
    exact mul_le_of_le_one_left (norm_nonneg ℓ) (abs_sin_le_one _)
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [norm_zero]
    exact (norm_nonneg _).trans
      ((spatialFDerivL u).norm_coe_le_norm (slabMk 0 ⟨a, left_mem_Icc.2 hab.le⟩))
  -- Some `x` has `ℓ x = π / 2`, where `|sin|` is `1`.
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := not_forall.1 fun h ↦ hℓ (ContinuousLinearMap.ext h)
  have hphase : ℓ ((π / 2 / ℓ v) • v) = π / 2 := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have h := (spatialFDerivL u).norm_coe_le_norm
    (slabMk ((π / 2 / ℓ v) • v) ⟨a, left_mem_Icc.2 hab.le⟩)
  rwa [hnorm, hphase, sin_pi_div_two, abs_one, one_mul] at h

/-- The supremum of the spatial Hessian of the cosine wave `cos (ℓ x)` is `‖ℓ‖²`. -/
theorem norm_toBoundedContinuousFunction_spatialSecondFDerivL_of_coe_eq_cos_comp
    (hu : ∀ p, u p = cos (ℓ (p : ParabolicSpaceTime E).space)) :
    ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ = ‖ℓ‖ ^ 2 := by
  have hnorm (x : E) (t : Icc a b) :
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction (slabMk x t)‖ =
        |cos (ℓ x)| * ‖ℓ‖ ^ 2 := by
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      spatialSecondFDerivL_slabMk_of_coe_eq_cos_comp hu, ContinuousLinearMap.norm_smulRight_apply,
      norm_neg, norm_smul, norm_eq_abs]
    ring
  refine le_antisymm ((BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_) ?_
  · rw [← slabMk_space_slabTime p, hnorm]
    exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)
  · have h := (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm
      (slabMk 0 ⟨a, left_mem_Icc.2 hab.le⟩)
    rwa [hnorm, map_zero, cos_zero, abs_one, one_mul] at h

end CosineWave

/-- Applied to a cosine wave of frequency `ω`, an interpolation inequality for the gradient at
scale `ε` gives `ω ≤ A / ε + B ω² ε`. -/
private theorem le_div_add_of_forall_norm_spatialFDerivL_le [Nontrivial E] (hα : α ≤ 1)
    {ε A B : ℝ}
    (h : ∀ u : ParabolicC2HolderSpace α E ℝ hab, ‖spatialFDerivL u‖ ≤
      A * ‖valueL u‖ / ε + B * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ε)
    (ω : ℝ) (hω : 0 ≤ ω) : ω ≤ A / ε + B * ω ^ 2 * ε := by
  -- A functional of norm `1` (Hahn–Banach), scaled by `ω`.
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, hg, -⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
  have hℓ : ‖ω • g‖ = ω := by rw [norm_smul, hg, mul_one, norm_eq_abs, abs_of_nonneg hω]
  obtain ⟨u, hu⟩ := exists_coe_eq_cos_comp (hab := hab) hα (ω • g)
  simpa [norm_valueL_of_coe_eq_cos_comp hu, norm_spatialFDerivL_of_coe_eq_cos_comp hu,
    norm_toBoundedContinuousFunction_spatialSecondFDerivL_of_coe_eq_cos_comp hu, hℓ] using h u

/-- **The interpolation inequality for the gradient is sharp up to its constants.** Let `E` be
nontrivial and `α ≤ 1`. If at one scale `ε > 0` every `u ∈ C_b^{2+α,1+α/2}(E × [a, b])`
satisfies `‖D_x u‖_∞ ≤ A ‖u‖_∞ / ε + B ‖D_x² u‖_∞ ε`, then `1 ≤ 4 A B`. -/
theorem one_le_four_mul_mul_of_forall_norm_spatialFDerivL_le [Nontrivial E] (hα : α ≤ 1)
    {ε A B : ℝ} (hε : 0 < ε)
    (h : ∀ u : ParabolicC2HolderSpace α E ℝ hab, ‖spatialFDerivL u‖ ≤
      A * ‖valueL u‖ / ε + B * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ε) :
    1 ≤ 4 * A * B := by
  have hω := le_div_add_of_forall_norm_spatialFDerivL_le hα h
  -- A high frequency `ω > A / ε` rules out `B ≤ 0`.
  have hB : 0 < B := by
    by_contra! hB
    have h₁ := hω (max (A / ε) 0 + 1) (by positivity)
    have h₂ : B * (max (A / ε) 0 + 1) ^ 2 * ε ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hB (sq_nonneg _)) hε.le
    linarith [le_max_left (A / ε) 0]
  -- The frequency `ω = 1 / (2 B ε)` minimizes `A / ε + B ω² ε - ω`.
  have h₁ := hω (2 * B * ε)⁻¹ (by positivity)
  have h₂ : B * ((2 * B * ε)⁻¹) ^ 2 * ε = (4 * B * ε)⁻¹ := by
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ : 0 < 4 * B * ε := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₃.le
  rw [mul_add, mul_inv_cancel₀ h₃.ne'] at h₄
  have h₅ : 4 * B * ε * (2 * B * ε)⁻¹ = 2 := by
    field_simp
    ring
  have h₆ : 4 * B * ε * (A / ε) = 4 * A * B := by
    field_simp
  linarith

/-- **The single-constant form.** Let `E` be nontrivial and `α ≤ 1`. If at one scale `ε > 0`
every `u ∈ C_b^{2+α,1+α/2}(E × [a, b])` satisfies
`‖D_x u‖_∞ ≤ C (ε ‖D_x² u‖_∞ + ‖u‖_∞ / ε)`, then `C ≥ 1 / 2`. The cosine wave of frequency
`1 / ε` makes both terms on the right equal to `C / ε`. -/
theorem one_half_le_of_forall_norm_spatialFDerivL_le_mul [Nontrivial E] (hα : α ≤ 1)
    {ε C : ℝ} (hε : 0 < ε)
    (h : ∀ u : ParabolicC2HolderSpace α E ℝ hab, ‖spatialFDerivL u‖ ≤
      C * (ε * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ + ‖valueL u‖ / ε)) :
    1 / 2 ≤ C := by
  have hω := le_div_add_of_forall_norm_spatialFDerivL_le (A := C) (B := C) (ε := ε) hα
    (fun u ↦ (h u).trans_eq (by ring)) ε⁻¹ (by positivity)
  have h₁ : C * ε⁻¹ ^ 2 * ε = C / ε := by
    field_simp
  rw [h₁, ← add_div, div_eq_mul_inv, le_mul_iff_one_le_left (by positivity)] at hω
  linarith

end ParabolicC2HolderSpace

end TauCeti
