/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Translation
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Dilation and homogeneity of tempered distributions

For a real `a ≠ 0`, the **dilation** `u ↦ u (a ·)` of tempered distributions on a
finite-dimensional real normed space `E` is the pullback `TemperedDistribution.compCLM` along the
bijection `x ↦ a • x` (`TemperedDistribution.dilate`), equivalently the pullback
`TemperedDistribution.compCLMOfContinuousLinearEquiv` along the linear equivalence `a • id`
(`TemperedDistribution.dilate_eq`). It acts on test functions by
`u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`, `n = dim E` (`TemperedDistribution.dilate_apply_apply`), so
that on a function of temperate growth it is composition with `x ↦ a • x`; at `a = -1` it is the
reflection (`TemperedDistribution.dilate_neg_one`). The Fourier rule for linear changes of
variables gives the **dilation rule** `𝓕 (u (a ·)) = |a|^{-n} (𝓕 u) (a⁻¹ ·)`
(`TemperedDistribution.fourier_dilate`).
Unlike the contragredient action `TemperedDistribution.contragredientSMul`, the dilation carries
the Jacobian factor `|a|^{-n}`, which makes it extend composition of functions.

A tempered distribution `u` is **homogeneous of degree `γ ∈ ℂ`** if `u (a ·) = a^γ u` for every
`a > 0` (`TemperedDistribution.IsHomogeneous`). The Fourier transform exchanges the degrees `γ`
and `-n - γ` (`TemperedDistribution.isHomogeneous_fourier_iff`), and the point mass at the origin
is homogeneous of degree `-n` (`TemperedDistribution.isHomogeneous_delta_zero`), consistently with
`𝓕 δ₀ = 1`, which is homogeneous of degree `0`.

The proofs follow B. Braams, `lean-SFIT`, files `SFIT/Fourier/Basic/Distribution.lean` and
`SFIT/Fourier/Distribution.lean` (<https://github.com/bjbraams/lean-SFIT>).

## Main definitions

* `TemperedDistribution.dilate`: the dilation `u ↦ u (a ·)` for `a ≠ 0`.
* `TemperedDistribution.IsHomogeneous`: homogeneity of degree `γ`.

## Main results

* `TemperedDistribution.dilate_eq`: the dilation is the pullback along the linear equivalence
  `a • id`.
* `TemperedDistribution.dilate_apply_apply`: `u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`.
* `TemperedDistribution.dilate_neg_one`: the dilation by `-1` is the reflection.
* `TemperedDistribution.dilate_delta`: `δ_x (a ·) = |a|^{-n} δ_{a⁻¹ x}`.
* `TemperedDistribution.fourier_dilate`: the dilation rule `𝓕 (u (a ·)) = |a|^{-n} (𝓕 u) (a⁻¹ ·)`.
* `TemperedDistribution.isHomogeneous_fourier_iff`: `𝓕 u` is homogeneous of degree `-n - γ` if
  and only if `u` is homogeneous of degree `γ`.
* `TemperedDistribution.isHomogeneous_delta_zero`: `δ₀` is homogeneous of degree `-n`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Definition 2.3.11
  (p. 124), Proposition 2.3.22 (7) (p. 130) and Exercise 2.3.9 (pp. 132–133).
-/

public noncomputable section

open Module FourierTransform
open scoped SchwartzMap

namespace TemperedDistribution

variable {E F : Type*}

section Dilation

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- The **dilation** `u ↦ u (a ·)` of tempered distributions for real `a ≠ 0`, the pullback
`TemperedDistribution.compCLM` along `x ↦ a • x`. It acts on test functions by
`u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`, `n = dim E` (`TemperedDistribution.dilate_apply_apply`). -/
def dilate {a : ℝ} (ha : a ≠ 0) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F (LinearEquiv.smulOfNeZero ℝ E a ha).toEquiv
    (Function.hasTemperateGrowth_const_smul a) (Function.hasTemperateGrowth_const_smul a⁻¹)

/-- The dilation is the pullback along `x ↦ a • x`. -/
theorem dilate_def {a : ℝ} (ha : a ≠ 0) :
    dilate F ha = compCLM F (LinearEquiv.smulOfNeZero ℝ E a ha).toEquiv
      (Function.hasTemperateGrowth_const_smul a) (Function.hasTemperateGrowth_const_smul a⁻¹) :=
  (rfl)

/-- The dilation is the pullback along the linear equivalence `x ↦ a • x`. -/
theorem dilate_eq {a : ℝ} (ha : a ≠ 0) :
    dilate F ha = compCLMOfContinuousLinearEquiv F
      (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[ℝ] E) := by
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have h : e.toEquiv = (LinearEquiv.smulOfNeZero ℝ E a ha).toEquiv :=
    Equiv.ext fun x ↦ by simp [e, Units.smul_def]
  rw [dilate_def, ← compCLM_toEquiv e
    (by rw [ContinuousLinearEquiv.coe_toEquiv]; exact e.hasTemperateGrowth)
    (by rw [ContinuousLinearEquiv.coe_toEquiv_symm]; exact e.symm.hasTemperateGrowth)]
  simp only [h]

/-- The dilation by `-1` is the reflection `u ↦ u (-·)`. -/
theorem dilate_neg_one : dilate F (neg_ne_zero.mpr one_ne_zero) = reflect (E := E) F := by
  rw [dilate_eq, reflect_eq_smulLeft]
  congr 1
  ext x
  simp [Units.smul_def]

/-- A tempered distribution `u` is **homogeneous of degree `γ`** if `u (a ·) = a^γ u` for every
`a > 0`. -/
def IsHomogeneous (u : 𝓢'(E, F)) (γ : ℂ) : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u

/-- Homogeneity of degree `γ` is `u (a ·) = a^γ u` for every `a > 0`. -/
theorem isHomogeneous_iff {u : 𝓢'(E, F)} {γ : ℂ} :
    IsHomogeneous u γ ↔ ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  Iff.rfl

/-- The dilate of a distribution homogeneous of degree `γ` by `a > 0` is `a^γ u`. -/
theorem IsHomogeneous.dilate_eq {u : 𝓢'(E, F)} {γ : ℂ} (h : IsHomogeneous u γ) {a : ℝ}
    (ha : 0 < a) : dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  h a ha

/-- The zero distribution is homogeneous of every degree. -/
@[simp]
theorem isHomogeneous_zero (γ : ℂ) : IsHomogeneous (0 : 𝓢'(E, F)) γ := fun _ _ ↦ by
  simp

/-- A multiple of a distribution homogeneous of degree `γ` is homogeneous of degree `γ`. -/
theorem IsHomogeneous.smul {u : 𝓢'(E, F)} {γ : ℂ} (h : IsHomogeneous u γ) (c : ℂ) :
    IsHomogeneous (c • u) γ := fun a ha ↦ by
  rw [map_smul, h a ha, smul_comm]

/-- The sum of two distributions homogeneous of degree `γ` is homogeneous of degree `γ`. -/
theorem IsHomogeneous.add {u v : 𝓢'(E, F)} {γ : ℂ} (hu : IsHomogeneous u γ)
    (hv : IsHomogeneous v γ) : IsHomogeneous (u + v) γ := fun a ha ↦ by
  rw [map_add, hu a ha, hv a ha, smul_add]

variable [FiniteDimensional ℝ E]

/-- The dilate `u (a ·)` acts on a test function `f` by `u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`,
`n = dim E`. -/
theorem dilate_apply_apply {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    dilate F ha u f = (((|a| ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • u (f.dilate (inv_ne_zero ha)) := by
  rw [dilate_eq, compCLMOfContinuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.det_coe_smulLeft, Units.val_mk0, abs_pow]
  congr 2
  ext x
  simp [Units.smul_def]

end TVS

variable [FiniteDimensional ℝ E]

/-- The dilate of the point mass at `x` is `δ_x (a ·) = |a|^{-n} δ_{a⁻¹ x}`, `n = dim E`. -/
@[simp]
theorem dilate_delta {a : ℝ} (ha : a ≠ 0) (x : E) :
    dilate ℂ ha (delta x) = (((|a| ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • delta (a⁻¹ • x) := by
  have hx : x = (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[ℝ] E) (a⁻¹ • x) := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0,
      smul_inv_smul₀ ha]
  rw [dilate_eq]
  conv_lhs => rw [hx]
  rw [compCLMOfContinuousLinearEquiv_delta, ContinuousLinearEquiv.det_coe_smulLeft, Units.val_mk0,
    abs_pow]

/-- **`δ₀` is homogeneous of degree `-n`**, `n = dim E`. -/
theorem isHomogeneous_delta_zero : IsHomogeneous (delta (0 : E)) (-(finrank ℝ E : ℂ)) := by
  intro a ha
  rw [dilate_delta, smul_zero, abs_of_pos ha, Complex.cpow_neg, Complex.cpow_natCast]
  simp

end Dilation

section Fourier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The dilation rule**: for `a ≠ 0`, `𝓕 (u (a ·)) = |a|^{-n} (𝓕 u) (a⁻¹ ·)`, `n = dim E`. -/
theorem fourier_dilate {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(E, F)) :
    𝓕 (dilate F ha u) =
      (((|a| ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • dilate F (inv_ne_zero ha) (𝓕 u) := by
  have hadj : (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[ℝ] E).symm.adjointEquiv =
      ContinuousLinearEquiv.smulLeft (Units.mk0 a⁻¹ (inv_ne_zero ha)) := by
    ext ξ
    exact (ContinuousLinearEquiv.adjointEquiv_apply_of_eq_smul (c := a⁻¹)
      (fun x ↦ by simp [Units.smul_def]) ξ).trans (by simp [Units.smul_def])
  rw [dilate_eq, fourier_compCLMOfContinuousLinearEquiv_eq_smul, hadj, ← dilate_eq,
    ContinuousLinearEquiv.det_coe_smulLeft, Units.val_mk0, abs_pow]

/-- **Homogeneity under the Fourier transform**: `𝓕 u` is homogeneous of degree `-n - γ` if and
only if `u` is homogeneous of degree `γ`, `n = dim E`. -/
theorem isHomogeneous_fourier_iff {u : 𝓢'(E, F)} {γ : ℂ} :
    IsHomogeneous (𝓕 u) (-(finrank ℝ E : ℂ) - γ) ↔ IsHomogeneous u γ := by
  -- For `a > 0`, `u (a ·) = a^γ u` is equivalent to `(𝓕 u) (a⁻¹ ·) = (a⁻¹)^{-n-γ} 𝓕 u`.
  have he (a : ℝ) (ha : 0 < a) :
      dilate F ha.ne' u = ((a : ℂ) ^ γ) • u ↔
      dilate F (inv_ne_zero ha.ne') (𝓕 u) =
        ((↑(a⁻¹) : ℂ) ^ (-(finrank ℝ E : ℂ) - γ)) • 𝓕 u := by
    have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    -- The scalar identity `(a⁻¹)^{-n-γ} = aⁿ a^γ` for `a > 0`.
    have hs : (a : ℂ)⁻¹ ^ (-(finrank ℝ E : ℂ) - γ) = (a : ℂ) ^ finrank ℝ E * (a : ℂ) ^ γ := by
      rw [Complex.inv_cpow_ofReal_nonneg ha.le, ← Complex.cpow_neg,
        show -(-(finrank ℝ E : ℂ) - γ) = finrank ℝ E + γ by ring, Complex.cpow_add _ _ hc,
        Complex.cpow_natCast]
    rw [← (FourierTransform.fourierCLE ℂ 𝓢'(E, F)).injective.eq_iff,
      FourierTransform.fourierCLE_apply, FourierTransform.fourierCLE_apply, fourier_dilate,
      FourierTransform.fourier_smul, abs_of_pos ha]
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, hs]
    exact (inv_smul_eq_iff₀ (pow_ne_zero _ hc)).trans (by rw [smul_smul])
  refine ⟨fun h a ha ↦ (he a ha).mpr (h _ (inv_pos.mpr ha)), fun h a ha ↦ ?_⟩
  simpa only [inv_inv] using (he a⁻¹ (inv_pos.mpr ha)).mp (h _ (inv_pos.mpr ha))

end Fourier

end TemperedDistribution
