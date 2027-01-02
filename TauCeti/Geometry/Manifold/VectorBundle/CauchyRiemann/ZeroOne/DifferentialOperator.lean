/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Algebra.Module.LinearMap.Index

/-!
# Smooth `(0,1)`-forms and the differential operator of a real Cauchy–Riemann operator

Let `M` be a complex curve and `V → M` a complex vector bundle, smooth as a real vector bundle,
and let `D` be a smooth real Cauchy–Riemann operator on `V`. Two linear maps on the smooth sections
of `V` represent `D`:

* `TauCeti.IsRealCauchyRiemannOperator.smoothL`, with values in the smooth one-forms of type
  `(0,1)`, a submodule of the smooth sections of `Hom(TM, V)`
  (`TauCeti.smoothZeroOneSections`).
* `TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap`, the underlying map of the
  differential operator `TauCeti.IsRealCauchyRiemannOperator.differentialOperator`, with values
  in the smooth sections of the smooth complex vector bundle `Λ^{0,1} ⊗ V` of `(0,1)`-forms, the
  range bundle of the `(0,1)`-projection.

A smooth section of `Hom(TM, V)` whose values are `(0,1)`-forms is the same thing as a smooth
section of the range bundle, since the inclusion of the range bundle and the `(0,1)`-projection
are both smooth. This gives a linear equivalence between the two spaces of smooth `(0,1)`-forms
(`TauCeti.smoothZeroOneSectionsEquiv`) which carries the first map to the second
(`TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_eq_comp`), so the two maps have the
same kernel and index.

## Main definitions

* `TauCeti.smoothZeroOneSectionsEquiv`: the smooth `(0,1)`-forms as smooth sections of the
  bundle of `(0,1)`-forms.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_eq_comp`: the differential operator
  is the map on smooth sections followed by the identification of smooth `(0,1)`-forms.
* `TauCeti.IsRealCauchyRiemannOperator.ker_smoothSectionLinearMap`,
  `TauCeti.IsRealCauchyRiemannOperator.index_smoothSectionLinearMap`: the two maps on smooth
  sections have the same kernel and the same index.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Definition C.1.5.
-/

public noncomputable section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold TauCeti.ComplexManifold TauCeti.IsRealCauchyRiemannOperator

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]

local notation "Z" => (Fin (finrank ℝ ℂ / 2 * finrank ℂ F) → ℂ)
local notation "W" =>
  (fun x : M ↦ SmoothAlmostComplexStructure.zeroOneFormSubmodule (ofComplexManifold ℂ M) (V := V) x)

variable (F V) in
/-- **Smooth `(0,1)`-forms as sections of the bundle of `(0,1)`-forms.** A smooth section of
`Hom(TM, V)` whose values are `(0,1)`-forms is a smooth section of the range bundle of the
`(0,1)`-projection, and conversely. Both directions transport sections along the smooth
`(0,1)`-projection and the smooth inclusion of the range bundle. -/
def smoothZeroOneSectionsEquiv :
    smoothZeroOneSections F V ≃ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯ :=
  LinearEquiv.ofLinearMap
    (ContMDiffSection.mapLinearMap
      (fun x ↦ ((ofComplexManifold ℂ M).zeroOnePartToRange (V := V) x).restrictScalars ℝ)
      (((ofComplexManifold ℂ M).contMDiff_zeroOneFormProjection (F := F) (V := V) ∞ le_rfl).congr
        fun p ↦ by rw [zeroOneFormProjection_apply]; rfl) ∘ₗ
      (smoothZeroOneSections F V).subtype)
    ((ContMDiffSection.mapLinearMap
      (fun x ↦ ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x).subtype.restrictScalars ℝ)
      (((ofComplexManifold ℂ M).contMDiff_zeroOneFormInclusion (F := F) (V := V) ∞ le_rfl).congr
        fun p ↦ by rw [zeroOneFormInclusion_apply]; rfl)).codRestrict _ fun σ ↦
      mem_smoothZeroOneSections_iff.2 fun x ↦ by
        simpa using ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).1 (σ x).property)
    (LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
        ContMDiffSection.mapLinearMap_apply, LinearMap.restrictScalars_apply,
        zeroOnePartToRange_coe, LinearMap.id_apply])
    (LinearMap.ext fun η ↦ Subtype.ext <| ContMDiffSection.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
        ContMDiffSection.mapLinearMap_apply, LinearMap.restrictScalars_apply,
        coe_zeroOnePartToRange, LinearMap.id_apply]
      exact (mem_smoothZeroOneSections_iff.1 η.property x).zeroOnePart_eq)

/-- The identification of smooth `(0,1)`-forms does not change the values. -/
@[simp]
theorem coe_smoothZeroOneSectionsEquiv_apply (η : smoothZeroOneSections F V) (x : M) :
    ((smoothZeroOneSectionsEquiv F V η x : W x) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) =
      η.val x := by
  simp only [smoothZeroOneSectionsEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
    Submodule.subtype_apply, ContMDiffSection.mapLinearMap_apply, LinearMap.restrictScalars_apply,
    coe_zeroOnePartToRange]
  exact (mem_smoothZeroOneSections_iff.1 η.property x).zeroOnePart_eq

/-- The inverse identification of smooth `(0,1)`-forms does not change the values. -/
@[simp]
theorem smoothZeroOneSectionsEquiv_symm_apply_val (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯) (x : M) :
    ((smoothZeroOneSectionsEquiv F V).symm σ).val x = σ x := by
  simp only [smoothZeroOneSectionsEquiv, LinearEquiv.symm_ofLinearMap,
    LinearEquiv.coe_ofLinearMap, LinearMap.codRestrict_apply, ContMDiffSection.mapLinearMap_apply,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply]

namespace IsRealCauchyRiemannOperator

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

/-- The identification of smooth `(0,1)`-forms carries the map on smooth sections with values in
smooth `(0,1)`-forms to the differential operator. -/
@[simp]
theorem smoothZeroOneSectionsEquiv_smoothL (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
    smoothZeroOneSectionsEquiv F V (hD.smoothL hDs s) = hD.smoothSectionLinearMap hDs s :=
  ContMDiffSection.ext fun x ↦ Subtype.ext <| by
    rw [coe_smoothZeroOneSectionsEquiv_apply, smoothL_apply, coe_smoothSectionLinearMap_apply]

/-- **The differential operator is the map on smooth sections with values in smooth
`(0,1)`-forms**, followed by the identification of smooth `(0,1)`-forms with the smooth sections
of the bundle of `(0,1)`-forms. -/
theorem smoothSectionLinearMap_eq_comp :
    hD.smoothSectionLinearMap hDs =
      (smoothZeroOneSectionsEquiv F V).toLinearMap ∘ₗ hD.smoothL hDs :=
  LinearMap.ext fun s ↦ (hD.smoothZeroOneSectionsEquiv_smoothL hDs s).symm

/-- The differential operator and the map with values in smooth `(0,1)`-forms have the same
kernel. -/
theorem ker_smoothSectionLinearMap :
    LinearMap.ker (hD.smoothSectionLinearMap hDs) = LinearMap.ker (hD.smoothL hDs) := by
  rw [smoothSectionLinearMap_eq_comp, LinearEquiv.ker_comp]

/-- The range of the differential operator is the image of the range of the map with values in
smooth `(0,1)`-forms under the identification of smooth `(0,1)`-forms. -/
theorem range_smoothSectionLinearMap :
    LinearMap.range (hD.smoothSectionLinearMap hDs) =
      (LinearMap.range (hD.smoothL hDs)).map (smoothZeroOneSectionsEquiv F V).toLinearMap := by
  rw [smoothSectionLinearMap_eq_comp, LinearMap.range_comp]

/-- The differential operator and the map with values in smooth `(0,1)`-forms have the same
index. -/
theorem index_smoothSectionLinearMap :
    (hD.smoothSectionLinearMap hDs).index = (hD.smoothL hDs).index := by
  rw [smoothSectionLinearMap_eq_comp, LinearMap.index_equiv_comp]

end IsRealCauchyRiemannOperator

end TauCeti
