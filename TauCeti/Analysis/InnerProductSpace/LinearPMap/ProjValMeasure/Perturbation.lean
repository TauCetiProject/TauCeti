/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic

/-!
# Spectral bounds under bounded self-adjoint perturbations

Let `A` be a self-adjoint partial linear map on a complex Hilbert space and `V` a bounded
self-adjoint operator, so that `A + V` (written `V +ᵥ A`) is self-adjoint on `dom A`
(`LinearPMap.isSelfAdjoint_perturb_bounded`). If the spectral measure of `A` vanishes on
`(-∞, γ)` and `m ‖x‖² ≤ re ⟪V x, x⟫` for every `x`, then the spectral measure of `A + V` vanishes
on `(-∞, γ + m)`; symmetrically for upper bounds. With `m = -‖V‖` and `M = ‖V‖` this gives the
spectral support of `A + V` within `‖V‖` of that of `A`.

These are the statements `λ₀(A) + inf σ(V) ≤ λ₀(A + V) ≤ λ₀(A) + sup σ(V)` and
`λ₀(A) - ‖V‖ ≤ λ₀(A + V) ≤ λ₀(A) + ‖V‖` of README §2.2 of the TauCetiRoadmap roadmap
`SchrodingerOperatorsAndSpectralTypes`, stated through the spectral measure: by
`IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_iff` the vanishing of `P_A((-∞, γ))` is the form bound
`γ ‖x‖² ≤ re ⟪A x, x⟫` on `dom A`, which is how §2.1 characterizes `σ(A) ⊆ [γ, ∞)`.

## Main results

* `IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero`: lower spectral bound.
* `IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero`: upper spectral bound.
* `IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero_of_norm`,
  `IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero_of_norm`: the bounds with `∓‖V‖`.
-/

public section

noncomputable section

open Complex TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {V : H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The quadratic form of `A + V` at a domain vector is the sum of the quadratic forms. -/
private theorem re_inner_perturb_bounded (x : (V.toLinearMap +ᵥ A).domain) :
    re ⟪(V.toLinearMap +ᵥ A) x, (x : H)⟫_ℂ =
      re ⟪A ⟨x, x.property⟩, (x : H)⟫_ℂ + re ⟪V x, (x : H)⟫_ℂ := by
  rw [LinearPMap.vadd_apply, inner_add_left, add_re, add_comm]
  rfl

/-- **Lower spectral bound under a bounded perturbation.** If the spectral measure of a
self-adjoint `A` vanishes on `(-∞, γ)` and `m ‖x‖² ≤ re ⟪V x, x⟫` for a bounded self-adjoint `V`,
then the spectral measure of `A + V` vanishes on `(-∞, γ + m)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) {γ m : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0)
    (hVm : ∀ x : H, m * ‖x‖ ^ 2 ≤ re ⟪V x, x⟫_ℂ) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio (γ + m)) measurableSet_Iio = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_iff] at hAγ ⊢
  intro x
  have h := hAγ ⟨x, x.property⟩
  rw [re_inner_perturb_bounded]
  have := hVm x
  dsimp only at h
  linarith

/-- **Upper spectral bound under a bounded perturbation.** If the spectral measure of a
self-adjoint `A` vanishes on `(γ, ∞)` and `re ⟪V x, x⟫ ≤ M ‖x‖²` for a bounded self-adjoint `V`,
then the spectral measure of `A + V` vanishes on `(γ + M, ∞)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) {γ M : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Ioi γ) measurableSet_Ioi = 0)
    (hVM : ∀ x : H, re ⟪V x, x⟫_ℂ ≤ M * ‖x‖ ^ 2) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi (γ + M)) measurableSet_Ioi = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Ioi_eq_zero_iff] at hAγ ⊢
  intro x
  have h := hAγ ⟨x, x.property⟩
  rw [re_inner_perturb_bounded]
  have := hVM x
  dsimp only at h
  linarith

omit [CompleteSpace H] in
/-- The quadratic form of a bounded operator is bounded by its norm. -/
private theorem abs_re_inner_le (x : H) : |re ⟪V x, x⟫_ℂ| ≤ ‖V‖ * ‖x‖ ^ 2 :=
  calc |re ⟪V x, x⟫_ℂ| ≤ ‖⟪V x, x⟫_ℂ‖ := abs_re_le_norm _
    _ ≤ ‖V x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖V‖ * ‖x‖ * ‖x‖ := by gcongr; exact V.le_opNorm x
    _ = ‖V‖ * ‖x‖ ^ 2 := by ring

/-- **Lower spectral bound up to `‖V‖`.** If the spectral measure of a self-adjoint `A` vanishes
on `(-∞, γ)`, then that of `A + V` vanishes on `(-∞, γ - ‖V‖)` for every bounded self-adjoint
`V`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero_of_norm
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio (γ - ‖V‖)) measurableSet_Iio = 0 := by
  simpa only [sub_eq_add_neg] using hA.spectralPVM_proj_Iio_perturb_bounded_eq_zero hV hAγ
    (m := -‖V‖) fun x ↦ by linarith [neg_abs_le (re ⟪V x, x⟫_ℂ), abs_re_inner_le (V := V) x]

/-- **Upper spectral bound up to `‖V‖`.** If the spectral measure of a self-adjoint `A` vanishes
on `(γ, ∞)`, then that of `A + V` vanishes on `(γ + ‖V‖, ∞)` for every bounded self-adjoint
`V`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero_of_norm
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Ioi γ) measurableSet_Ioi = 0) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi (γ + ‖V‖)) measurableSet_Ioi = 0 :=
  hA.spectralPVM_proj_Ioi_perturb_bounded_eq_zero hV hAγ
    fun x ↦ by linarith [le_abs_self (re ⟪V x, x⟫_ℂ), abs_re_inner_le (V := V) x]

end LinearPMap
