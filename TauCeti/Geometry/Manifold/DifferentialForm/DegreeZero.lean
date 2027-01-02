/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial

/-!
# Degree-zero forms as sections

A degree-zero form with values in a vector bundle `V` assigns to each point `x` an alternating map
of no tangent vectors, which is an element of `V x`. This file shows that the identification
preserves regularity, and packages it as a linear equivalence between smooth `V`-valued zero-forms
and smooth sections of `V`. For the trivial bundle, smooth zero-forms with values in a normed space
`F` are smooth functions with values in `F`, and the closed ones are the locally constant functions.

## Main declarations

* `TauCeti.isSmoothBundleForm_constOfIsEmpty_iff`: a section of `V` is `C^n` exactly when the
  zero-form it defines is.
* `TauCeti.SmoothBundleForm.degreeZeroEquiv`: the linear equivalence between smooth zero-forms and
  smooth sections.
* `TauCeti.SmoothForm.ofFunctionEquiv`: the linear equivalence between smooth functions and smooth
  zero-forms with fixed coefficients.
* `TauCeti.SmoothForm.mpullback_ofFunction`: the pullback of the zero-form of a function is the
  zero-form of the composite.
* `TauCeti.mextDerivₗ_zero_eq_zero_iff`: the exterior derivative of a smooth zero-form vanishes
  exactly when its function is locally constant.
* `TauCeti.mextDerivₗ_ofFunction_const`: the differential of a constant function vanishes.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

section Sections

variable [IsManifold I 1 M]

/-- A section `σ` of a vector bundle is `C^n` exactly when the zero-form with values `σ x` is. -/
theorem isSmoothBundleForm_constOfIsEmpty_iff {n : ℕ∞ω} {σ : (x : M) → V x} :
    IsSmoothBundleForm I F V n
        (fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (σ x)) := by
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
  rw [isSmoothBundleForm_def]
  refine forall_congr' fun x₀ ↦ ?_
  rw [contMDiffAt_continuousAlternatingMap_bundle, contMDiffAt_section_iff]
  have h : (fun x ↦ ContinuousAlternatingMap.inCoordinates E F
        x₀ x x₀ x (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x)))
      =ᶠ[nhds x₀] fun x ↦ L (trivializationAt F V x₀ ⟨x, σ x⟩).2 := by
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, L, hx]
  refine (and_iff_right contMDiffAt_id).trans ⟨fun hc ↦ ?_, fun hc ↦
    (L.contDiff.comp_contMDiffAt hc).congr_of_eventuallyEq h⟩
  exact (L.symm.contDiff.comp_contMDiffAt (hc.congr_of_eventuallyEq h.symm)).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp)

namespace SmoothBundleForm

/-- Smooth `V`-valued zero-forms are smooth sections of `V`, by evaluation at the empty family of
tangent vectors. -/
def degreeZeroEquiv : SmoothBundleForm I F V 0 ≃ₗ[ℝ] ContMDiffSection I F ∞ V where
  toFun φ := ⟨fun x ↦ φ.val x 0, isSmoothBundleForm_constOfIsEmpty_iff.1 <| by
    convert mem_smoothBundleForms.mp φ.property with x
    ext v
    simp [Subsingleton.elim v 0]⟩
  invFun σ := ⟨fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x),
    mem_smoothBundleForms.mpr (isSmoothBundleForm_constOfIsEmpty_iff.2 σ.contMDiff)⟩
  map_add' φ ψ := by
    ext x
    simp
  map_smul' c φ := by
    ext x
    simp
  left_inv φ := by
    apply Subtype.ext
    ext x v
    simp [Subsingleton.elim v 0]
  right_inv σ := by
    ext x
    simp

/-- The section of a zero-form evaluates it at the empty family of tangent vectors. -/
@[simp]
theorem degreeZeroEquiv_apply (φ : SmoothBundleForm I F V 0) (x : M) :
    degreeZeroEquiv φ x = φ.val x 0 :=
  (rfl)

/-- The zero-form of a smooth section takes its values. -/
@[simp]
theorem degreeZeroEquiv_symm_apply_apply (σ : ContMDiffSection I F ∞ V) (x : M)
    (v : Fin 0 → TangentSpace I x) : (degreeZeroEquiv.symm σ).val x v = σ x :=
  (rfl)

end SmoothBundleForm

namespace SmoothForm

/-- **Smooth `0`-forms are smooth functions**: `TauCeti.SmoothForm.ofFunction` as a real linear
equivalence, whose inverse evaluates a `0`-form on the empty tuple of tangent vectors. It is
`TauCeti.SmoothBundleForm.degreeZeroEquiv` for the trivial bundle, whose sections are functions. -/
def ofFunctionEquiv : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ ≃ₗ[ℝ] SmoothForm I M F 0 :=
  ((SmoothBundleForm.degreeZeroEquiv (V := Trivial M F)).trans
    (ContMDiffSection.trivialEquiv.toAddEquiv.toLinearEquiv fun c s ↦
      ContMDiffMap.ext fun x ↦ by simp)).symm

/-- The smooth function of a smooth `0`-form is its value on the empty tuple of tangent vectors. -/
@[simp]
theorem ofFunctionEquiv_symm_apply (φ : SmoothForm I M F 0) (x : M) :
    ofFunctionEquiv.symm φ x = φ.val x 0 :=
  (ContMDiffSection.trivialEquiv_apply _ x).trans (SmoothBundleForm.degreeZeroEquiv_apply φ x)

/-- The `0`-form of a smooth function under `TauCeti.SmoothForm.ofFunctionEquiv` is
`TauCeti.SmoothForm.ofFunction`. -/
@[simp]
theorem ofFunctionEquiv_apply (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) : ofFunctionEquiv f = ofFunction f :=
  ofFunctionEquiv.symm.injective <| ContMDiffMap.ext fun x ↦ by
    rw [LinearEquiv.symm_apply_apply, ofFunctionEquiv_symm_apply]
    exact (congrFun (ofFunction_apply_zero f) x).symm

/-- The function of the smooth `0`-form of `f` is `f`. -/
@[simp]
theorem ofFunctionEquiv_symm_ofFunction (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) :
    ofFunctionEquiv.symm (ofFunction f) = f := by
  rw [← ofFunctionEquiv_apply, LinearEquiv.symm_apply_apply]

/-- A smooth `0`-form is the `0`-form of its function. -/
@[simp]
theorem ofFunction_ofFunctionEquiv_symm (φ : SmoothForm I M F 0) :
    ofFunction (ofFunctionEquiv.symm φ) = φ := by
  rw [← ofFunctionEquiv_apply, LinearEquiv.apply_symm_apply]

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The pullback of the smooth `0`-form of a function `g` along `f` is the `0`-form of `g ∘ f`. -/
@[simp]
theorem mpullback_ofFunction (f : M → M') (hf : ContMDiff I I' ∞ f)
    (g : C^∞⟮I', M'; 𝓘(ℝ, F), F⟯) :
    mpullback f hf (ofFunction g) = ofFunction (g.comp ⟨f, hf⟩) :=
  Subtype.ext <| by
    rw [coe_mpullback, coe_ofFunction, coe_ofFunction, TauCeti.mpullback_ofFunction]
    exact congrArg _ (ContMDiffMap.coe_comp g ⟨f, hf⟩).symm

/-- The pullback of the constant `0`-form `c` is the constant `0`-form `c`. Not `@[simp]`:
`TauCeti.SmoothForm.mpullback_ofFunction` rewrites the left-hand side first. -/
theorem mpullback_ofFunction_const (f : M → M') (hf : ContMDiff I I' ∞ f) (c : F) :
    mpullback f hf (ofFunction (ContMDiffMap.const c)) = ofFunction (ContMDiffMap.const c) := by
  rw [mpullback_ofFunction]
  exact congrArg _ (ContMDiffMap.ext fun x ↦ (ContMDiffMap.comp_apply _ ⟨f, hf⟩ x).trans <|
    (ContMDiffMap.const_apply c (f x)).trans (ContMDiffMap.const_apply c x).symm)

end Pullback

end SmoothForm

end Sections

section Derivative

variable [IsManifold I 2 M]

variable (I) in
/-- The exterior derivative of a smooth vector-valued `0`-form vanishes exactly when its function
is locally constant. -/
theorem mextDerivₗ_zero_eq_zero_iff (φ : SmoothForm I M F 0) :
    mextDerivₗ I 0 φ = 0 ↔ IsLocallyConstant fun x ↦ φ.val x 0 := by
  rw [← mextDeriv_ofFunction_eq_zero_iff (I := I)
      (φ.contMDiff_apply_zero.mdifferentiable (by simp)),
    ← RoughForm.eq_ofFunction, ← mextDerivₗ_apply, ZeroMemClass.coe_eq_zero]

variable (I) in
/-- The exterior derivative of a constant vector-valued function vanishes. -/
@[simp]
theorem mextDerivₗ_ofFunction_const (c : F) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, F), F⟯)) = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  exact mextDeriv_ofFunction_apply_eq_zero_iff.2 mfderiv_const

end Derivative

end TauCeti
