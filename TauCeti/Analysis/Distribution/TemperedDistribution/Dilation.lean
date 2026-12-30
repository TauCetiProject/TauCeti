/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.TemperedDistribution.LinearEquiv
public import TauCeti.Analysis.Distribution.TemperedDistribution.Weighted
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.SMul
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The dilation action on tempered distributions

Let `G` be a commutative group acting continuously and `ℝ`-linearly on a real normed space `E`,
for instance the units of `ℝ` or `ℂ` acting on a normed space over it. Then `G` acts on Schwartz
functions by `r(a) f (x) = f (a • x)` (`SchwartzMap.compSMulCLM`). The **contragredient action**
on tempered distributions is the transpose of `r(a⁻¹)`,

`⟨r'(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩`,

a homomorphism from `G` to the monoid of continuous linear endomorphisms of `𝓢'(E, F)`
(`TemperedDistribution.contragredientSMul`). The inverse makes `r'` a homomorphism rather than an
antihomomorphism, and is the normalization under which, for a quasi-character `ω` of `Fˣ`, the
distribution `f ↦ ∫ f(x) ω(x) d^×x` satisfies `r'(a) T = ω(a) T`: these eigendistributions are
the subject of Tate's local theory.

The action fixes the Dirac distribution at the origin, and moves the Dirac distribution at `x` to
the one at `a⁻¹ • x` (`TemperedDistribution.contragredientSMul_delta`). On the distribution defined
by a Schwartz function `g` and an additive Haar measure it is the dilation `r(a) g`, multiplied by
the factor `distribHaarChar E a` by which `a` scales Haar measure
(`TemperedDistribution.contragredientSMul_toTemperedDistributionCLM`). Unlike the pullback
`TemperedDistribution.compCLM`, which extends composition of functions with a change of variables
and therefore carries the Jacobian, `r'` is the plain transpose.

For a real `a ≠ 0`, the **dilation** `u ↦ u (a ·)` of tempered distributions on a
finite-dimensional real normed space `E` is the pullback `TemperedDistribution.compCLM` along the
bijection `x ↦ a • x` (`TemperedDistribution.dilate`), equivalently the pullback
`TemperedDistribution.compCLMOfContinuousLinearEquiv` along the linear equivalence `a • id`
(`TemperedDistribution.dilate_eq`). It acts on test functions by
`u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`, `n = dim E` (`TemperedDistribution.dilate_apply_apply`), so
that on a function of temperate growth, or integrable against a power of `(1 + ‖x‖²)⁻¹`, it is
composition with `x ↦ a • x`; at `a = -1` it is the
reflection (`TemperedDistribution.dilate_neg_one`). The Fourier rule for linear changes of
variables gives the **dilation rule** `𝓕 (u (a ·)) = |a|^{-n} (𝓕 u) (a⁻¹ ·)`
(`TemperedDistribution.fourier_dilate`).
Unlike the contragredient action `TemperedDistribution.contragredientSMul`, the dilation carries
the Jacobian factor `|a|^{-n}`, which makes it extend composition of functions.

The proofs follow B. Braams, `lean-SFIT`, files `SFIT/Fourier/Basic/Distribution.lean` and
`SFIT/Fourier/Distribution.lean` (<https://github.com/bjbraams/lean-SFIT>).

## Main definitions

* `TemperedDistribution.dilate`: the dilation `u ↦ u (a ·)` for `a ≠ 0`.
* `TemperedDistribution.reflect`: reflection through the origin.

* `TemperedDistribution.contragredientSMul`: the action `⟨r'(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩`.

## Main results

* `TemperedDistribution.reflect_eq`: reflection is pullback along the linear isometry `x ↦ -x`.
* `TemperedDistribution.reflect_apply_apply`: `(R u) f = u (f (-·))`.
* `TemperedDistribution.reflect_reflect`: reflection is an involution.
* `TemperedDistribution.reflect_delta`: `R δ_x = δ_{-x}`.
* `TemperedDistribution.reflect_toTemperedDistribution`: reflection composes with negation.
* `TemperedDistribution.fourier_reflect`: `𝓕 (R u) = R (𝓕 u)`.

* `TemperedDistribution.dilate_eq`: the dilation is the pullback along the linear equivalence
  `a • id`.
* `TemperedDistribution.dilate_apply_apply`: `u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`.
* `TemperedDistribution.dilate_neg_one`: the dilation by `-1` is the reflection.
* `TemperedDistribution.dilate_ofIntegrableWeighted`: on the distribution of a function `g` that is
  integrable against a power of `(1 + ‖x‖²)⁻¹`, the dilation is composition with `x ↦ a • x`.
* `TemperedDistribution.dilate_delta`: `δ_x (a ·) = |a|^{-n} δ_{a⁻¹ x}`.
* `TemperedDistribution.fourier_dilate`: the dilation rule `𝓕 (u (a ·)) = |a|^{-n} (𝓕 u) (a⁻¹ ·)`.
* `TemperedDistribution.contragredientSMul_delta`: `r'(a) δₓ = δ_{a⁻¹ • x}`, so `r'(a) δ₀ = δ₀`.
* `TemperedDistribution.contragredientSMul_toTemperedDistributionCLM`: on the distribution of a
  Schwartz function `g`, `r'(a) g = |a| • r(a) g` with `|a| = distribHaarChar E a`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §2.2.
* S. S. Kudla, *Tate's thesis*, in *An introduction to the Langlands program*, §3.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace TemperedDistribution

section Contragredient

variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [ContinuousConstSMul G E] [SMulCommClass G ℝ E]

section TVS

variable (F : Type*) [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- The **contragredient dilation action** of `G` on tempered distributions,
`⟨r'(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩`, where `r(a) f = f (a • ·)` is `SchwartzMap.compSMulCLM`. -/
def contragredientSMul : G →* (𝓢'(E, F) →L[ℂ] 𝓢'(E, F)) where
  toFun a := PointwiseConvergenceCLM.precomp F (SchwartzMap.compSMulCLM ℂ a⁻¹)
  -- Evaluating a precomposition on the type synonym `→Lₚₜ` is definitional; the
  -- `ContinuousLinearMap` evaluation lemmas do not fire through the synonym.
  map_one' := by
    ext T f
    simp only [inv_one, map_one]
    rfl
  map_mul' a b := by
    ext T f
    simp only [mul_inv_rev, map_mul]
    rfl

variable {F}

/-- The contragredient action evaluates as `⟨r'(a) T, f⟩ = ⟨T, r(a⁻¹) f⟩`. -/
@[simp]
theorem contragredientSMul_apply_apply (a : G) (T : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    contragredientSMul F a T f = T (SchwartzMap.compSMulCLM ℂ a⁻¹ f) :=
  (rfl)

end TVS

/-- The contragredient action moves the Dirac distribution at `x` to the one at `a⁻¹ • x`. In
particular it fixes the Dirac distribution at the origin. -/
@[simp]
theorem contragredientSMul_delta (a : G) (x : E) :
    contragredientSMul ℂ a (delta x) = delta (a⁻¹ • x) := by
  ext f
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On the tempered distribution `f ↦ ∫ f • g ∂μ` of a Schwartz function `g` and an additive Haar
measure `μ`, the contragredient action is dilation of `g` times the module of `a`:
`r'(a) g = distribHaarChar E a • r(a) g`. -/
theorem contragredientSMul_toTemperedDistributionCLM (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : G) (g : 𝓢(E, F)) :
    contragredientSMul F a (SchwartzMap.toTemperedDistributionCLM E F μ g) =
      ((distribHaarChar E a : ℝ) : ℂ) •
        SchwartzMap.toTemperedDistributionCLM E F μ (SchwartzMap.compSMulCLM ℂ a g) := by
  ext f
  have h := integral_comp_smul_eq_inv_distribHaarChar_smul μ
    (fun x ↦ f (a⁻¹ • x) • g x) a
  simp only [inv_smul_smul] at h
  rw [smul_apply]
  simp only [contragredientSMul_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.compSMulCLM_apply, h, Complex.coe_smul]
  rw [smul_inv_smul₀ (NNReal.coe_ne_zero.2 distribHaarChar_pos.ne')]

end Contragredient

open Module FourierTransform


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

variable (F) in
/-- The **reflection** `R u = u (-·)` of tempered distributions, the pullback
`TemperedDistribution.compCLM` along `x ↦ -x`. It acts on test functions by `(R u) f = u (f (-·))`
(`TemperedDistribution.reflect_apply_apply`). -/
def reflect : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  compCLM F (Equiv.neg E) Function.hasTemperateGrowth_neg Function.hasTemperateGrowth_neg

/-- The reflection is the pullback along `x ↦ -x`. -/
theorem reflect_def :
    reflect F = compCLM F (Equiv.neg E) Function.hasTemperateGrowth_neg
      Function.hasTemperateGrowth_neg := (rfl)

/-- The dilation by `-1` is the reflection `u ↦ u (-·)`. -/
@[simp]
theorem dilate_neg_one : dilate F (neg_ne_zero.mpr one_ne_zero) = reflect (E := E) F := by
  have h : (LinearEquiv.smulOfNeZero ℝ E (-1) (neg_ne_zero.mpr one_ne_zero)).toEquiv =
      Equiv.neg E := Equiv.ext fun x ↦ by simp
  simp only [dilate_def, reflect_def, h]

/-- The reflection `R u` of `u` is the pullback along the linear isometry `x ↦ -x`, so its Fourier
transform is computed by `TemperedDistribution.fourier_compCLMOfContinuousLinearEquiv`. -/
theorem reflect_eq :
    reflect F = compCLMOfContinuousLinearEquiv F
      (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv := by
  rw [← dilate_neg_one, dilate_eq]
  congr 1
  ext x
  simp [Units.smul_def]

variable [FiniteDimensional ℝ E]

/-- Dilation by one fixes every distribution. -/
@[simp]
theorem dilate_one (u : 𝓢'(E, F)) : dilate F one_ne_zero u = u := by
  have h : (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 : ℝ) one_ne_zero) : E ≃L[ℝ] E) =
      ContinuousLinearEquiv.refl ℝ E := by
    ext x
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, one_smul,
      ContinuousLinearEquiv.refl_apply]
  rw [dilate_eq, h, compCLMOfContinuousLinearEquiv_refl]

/-- Successive dilations multiply the scale factors. -/
@[simp]
theorem dilate_dilate {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u : 𝓢'(E, F)) :
    dilate F hb (dilate F ha u) = dilate F (mul_ne_zero ha hb) u := by
  rw [dilate_eq, dilate_eq, dilate_eq, ← compCLMOfContinuousLinearEquiv_trans]
  congr 2
  ext x
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.smulLeft_apply_apply,
    Units.smul_def, Units.val_mk0, mul_smul]

/-- The dilate `u (a ·)` acts on a test function `f` by `u (a ·) f = |a|^{-n} u (f (a⁻¹ ·))`,
`n = dim E`. -/
@[simp]
theorem dilate_apply_apply {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    dilate F ha u f = (((|a| ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • u (f.dilate (inv_ne_zero ha)) := by
  rw [dilate_eq, compCLMOfContinuousLinearEquiv_apply_apply,
    ContinuousLinearEquiv.det_coe_smulLeft, Units.val_mk0, abs_pow]
  congr 2
  ext x
  simp [Units.smul_def]

/-- The reflection `R u` acts on a test function `f` by `(R u) f = u (f (-·))`. -/
@[simp]
theorem reflect_apply_apply (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    reflect F u f = u (f.dilate (neg_ne_zero.mpr one_ne_zero)) := by
  rw [← dilate_neg_one, dilate_apply_apply]
  simp

/-- Reflecting twice gives back the distribution. -/
@[simp]
theorem reflect_reflect (u : 𝓢'(E, F)) : reflect F (reflect F u) = u := by
  rw [← dilate_neg_one, dilate_dilate]
  simp

end TVS

variable [FiniteDimensional ℝ E]

/-- The dilate of the point mass at `x` is `δ_x (a ·) = |a|^{-n} δ_{a⁻¹ x}`, `n = dim E`. -/
@[simp]
theorem dilate_delta {a : ℝ} (ha : a ≠ 0) (x : E) :
    dilate ℂ ha (delta x) = (((|a| ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • delta (a⁻¹ • x) := by
  ext f
  simp

/-- The reflection of the point mass at `x` is the point mass at `-x`. -/
@[simp]
theorem reflect_delta (x : E) : reflect ℂ (delta x) = delta (-x) := by
  rw [← dilate_neg_one, dilate_delta]
  simp

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace E] [BorelSpace E]
  (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]

/-- Dilation of a function of temperate growth is composition with scalar multiplication. -/
@[simp]
theorem dilate_toTemperedDistribution {a : ℝ} (ha : a ≠ 0) {g : E → F}
    (hg : g.HasTemperateGrowth) :
    dilate F ha (hg.toTemperedDistribution μ) =
      (hg.comp (Function.hasTemperateGrowth_const_smul a)).toTemperedDistribution μ := by
  rw [dilate_def]
  exact compCLM_toTemperedDistribution (φ := (LinearEquiv.smulOfNeZero ℝ E a ha).toEquiv) μ _ _ hg

/-- Reflection of a function of temperate growth is composition with negation. -/
@[simp]
theorem reflect_toTemperedDistribution {g : E → F} (hg : g.HasTemperateGrowth) :
    reflect F (hg.toTemperedDistribution μ) =
      (hg.comp Function.hasTemperateGrowth_neg).toTemperedDistribution μ := by
  rw [reflect_def]
  exact compCLM_toTemperedDistribution (φ := Equiv.neg E) μ _ _ hg

end Dilation

section Weighted

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Dilation of the distribution of a function that is integrable against a power of
`(1 + ‖x‖²)⁻¹` is composition with scalar multiplication. If `g` is not integrable against the
given power, both sides are zero. -/
@[simp]
theorem dilate_ofIntegrableWeighted {a : ℝ} (ha : a ≠ 0) (g : E → F) (k : ℕ) :
    dilate F ha (ofIntegrableWeighted g k μ) = ofIntegrableWeighted (fun x ↦ g (a • x)) k μ := by
  have hi := integrable_inv_one_add_norm_sq_pow_smul_comp_smul_iff (μ := μ) (g := g) (k := k) ha
  by_cases hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ
  · ext f
    have h := Measure.integral_comp_smul μ (fun x ↦ f (a⁻¹ • x) • g x) a
    simp only [inv_smul_smul₀ ha] at h
    rw [dilate_apply_apply, ofIntegrableWeighted_apply hg, ofIntegrableWeighted_apply (hi.mpr hg),
      h, Complex.coe_smul, abs_inv, abs_pow]
    simp only [SchwartzMap.dilate_apply]
  · rw [ofIntegrableWeighted_of_not_integrable hg,
      ofIntegrableWeighted_of_not_integrable (hi.not.mpr hg), map_zero]

end Weighted

section Fourier

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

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

/-- **The reflection rule**: `𝓕 (R u) = R (𝓕 u)`. -/
theorem fourier_reflect (u : 𝓢'(E, F)) : 𝓕 (reflect F u) = reflect F (𝓕 u) := by
  rw [reflect_eq]
  exact fourier_compCLMOfContinuousLinearEquiv _ u

end Fourier

end TemperedDistribution
