/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm

/-!
# The Sobolev realization and the differential operator of a real Cauchy–Riemann operator

Let `M` be a complex curve and `V → M` a complex vector bundle, smooth as a real vector bundle,
and let `D` be a smooth real Cauchy–Riemann operator on `V`. Two linear maps on the smooth sections
of `V` represent `D`:

* `TauCeti.IsRealCauchyRiemannOperator.smoothL`, with values in the smooth one-forms of type
  `(0,1)`, a submodule of the smooth sections of `Hom(TM, V)`
  (`TauCeti.smoothZeroOneSections`). The Sobolev realizations
  `W^{k+1,p}(M, V) → W^{k,p}(M, Λ^{0,1} ⊗ V)` (`TauCeti.IsRealCauchyRiemannOperator.sobolevL`,
  `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`) are compared with this map.
* `TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap`, the underlying map of the
  differential operator `TauCeti.IsRealCauchyRiemannOperator.differentialOperator`, with values
  in the smooth sections of the smooth complex vector bundle `Λ^{0,1} ⊗ V` of `(0,1)`-forms, the
  range bundle of the `(0,1)`-projection. This is the form in which differential operators between
  vector bundles are treated by the general elliptic theory: it is a differential operator of order
  at most one with bijective principal symbol at every nonzero covector
  (`TauCeti.IsRealCauchyRiemannOperator.isSectionElliptic_differentialOperator`).

A smooth section of `Hom(TM, V)` whose values are `(0,1)`-forms is the same thing as a smooth
section of the range bundle, since the inclusion of the range bundle and the `(0,1)`-projection
are both smooth. This gives a linear equivalence between the two spaces of smooth `(0,1)`-forms
(`TauCeti.smoothZeroOneSectionsEquiv`) which carries the first map to the second
(`TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_eq_comp`). On a closed surface, the
kernel, cokernel and index of the differential operator on smooth sections are therefore those of
the Sobolev realizations for `1 < p < ∞`, by elliptic regularity of the Sobolev realizations
(McDuff–Salamon, Theorem C.1.10 (i)).

## Main definitions

* `TauCeti.smoothZeroOneSectionsEquiv`: the smooth `(0,1)`-forms as smooth sections of the
  bundle of `(0,1)`-forms.
* `TauCeti.IsRealCauchyRiemannOperator.kerSmoothSectionLinearMapEquivSobolevL`: the kernel of the
  differential operator is the kernel of the Sobolev realization, for `1 < p`.
* `TauCeti.IsRealCauchyRiemannOperator.cokerSmoothSectionLinearMapEquivSobolevL`: the cokernel of
  the differential operator on smooth sections is the cokernel of the Sobolev realization, for
  `1 < p < ∞`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_eq_comp`: the differential operator
  is the map on smooth sections followed by the identification of smooth `(0,1)`-forms.
* `TauCeti.IsRealCauchyRiemannOperator.ker_smoothSectionLinearMap`: the two maps on smooth sections
  have the same kernel.
* `TauCeti.IsRealCauchyRiemannOperator.index_smoothSectionLinearMap_eq_index_sobolevL`,
  `TauCeti.IsRealCauchyRiemannOperator.index_smoothSectionLinearMap_eq_index_sobolevSuccL`: the
  index of the differential operator on smooth sections is the index of the Sobolev realizations
  `W^{k+1,p} → W^{k,p}`, for every order `k` and `1 < p < ∞`.
* `TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_surjective_iff_sobolevL_surjective`:
  the differential operator is onto on smooth sections exactly when the Sobolev realization is.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Definition C.1.5 and Theorem C.1.10 (i).
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold TauCeti.IsRealCauchyRiemannOperator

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
`(0,1)`-projection, and conversely. -/
def smoothZeroOneSectionsEquiv :
    smoothZeroOneSections F V ≃ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯ where
  toFun η := ⟨fun x ↦ (ofComplexManifold ℂ M).zeroOnePartToRange x (η.val x),
    (((ofComplexManifold ℂ M).contMDiff_zeroOneFormProjection (F := F) (V := V) ∞ le_rfl).comp
      η.val.contMDiff).congr fun x ↦ by
        rw [Function.comp_apply, SmoothAlmostComplexStructure.zeroOneFormProjection_apply]⟩
  invFun σ := ⟨⟨fun x ↦ (σ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x),
    (((ofComplexManifold ℂ M).contMDiff_zeroOneFormInclusion (F := F) (V := V) ∞ le_rfl).comp
      σ.contMDiff).congr fun x ↦ by
        rw [Function.comp_apply, SmoothAlmostComplexStructure.zeroOneFormInclusion_apply]⟩,
    mem_smoothZeroOneSections_iff.2 fun x ↦
      ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).1 (σ x).property⟩
  map_add' η η' := ContMDiffSection.ext fun x ↦ by
    simp only [Submodule.coe_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      ContMDiffSection.coeFn_mk]
  map_smul' c η := ContMDiffSection.ext fun x ↦ by
    simp only [SetLike.val_smul, ContMDiffSection.coe_smul, Pi.smul_apply, RingHom.id_apply,
      ContMDiffSection.coeFn_mk]
    exact ((ofComplexManifold ℂ M).zeroOnePartToRange (V := V) x).map_smul_of_tower c (η.val x)
  left_inv η := Subtype.ext <| ContMDiffSection.ext fun x ↦ by
    simp only [ContMDiffSection.coeFn_mk, coe_zeroOnePartToRange]
    exact (mem_smoothZeroOneSections_iff.1 η.property x).zeroOnePart_eq
  right_inv σ := ContMDiffSection.ext fun x ↦ by
    simp only [ContMDiffSection.coeFn_mk, zeroOnePartToRange_coe]

/-- The identification of smooth `(0,1)`-forms does not change the values. -/
@[simp]
theorem coe_smoothZeroOneSectionsEquiv_apply (η : smoothZeroOneSections F V) (x : M) :
    ((smoothZeroOneSectionsEquiv F V η x : W x) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) =
      η.val x := by
  simp only [smoothZeroOneSectionsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ContMDiffSection.coeFn_mk, coe_zeroOnePartToRange]
  exact (mem_smoothZeroOneSections_iff.1 η.property x).zeroOnePart_eq

/-- The inverse identification of smooth `(0,1)`-forms does not change the values. -/
@[simp]
theorem smoothZeroOneSectionsEquiv_symm_apply_val (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯) (x : M) :
    ((smoothZeroOneSectionsEquiv F V).symm σ).val x = σ x :=
  (rfl)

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

variable [T2Space M] (A : FiniteBundleAtlas ℂ M F V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Kernel regularity for the differential operator.** On a closed Riemann surface the smooth
solutions of `D s = 0` are the solutions in `W^{1,p}`, for `1 < p`: a smooth section is sent to
its Sobolev class. -/
def kerSmoothSectionLinearMapEquivSobolevL (hp : 1 < p) :
    LinearMap.ker (hD.smoothSectionLinearMap hDs) ≃ₗ[ℝ]
      (hD.sobolevL A hDs volume p).ker :=
  (LinearEquiv.ofEq _ _ (hD.ker_smoothSectionLinearMap hDs)).trans
    (hD.kerSmoothLEquivSobolevL A hDs hp)

@[simp]
theorem coe_kerSmoothSectionLinearMapEquivSobolevL (hp : 1 < p)
    (s : LinearMap.ker (hD.smoothSectionLinearMap hDs)) :
    (hD.kerSmoothSectionLinearMapEquivSobolevL hDs A hp s : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1 ⟨s.val, s.val.contMDiff.of_le (by simp)⟩ :=
  hD.coe_kerSmoothLEquivSobolevL A hDs hp _

/-- **Cokernel regularity for the differential operator** (McDuff–Salamon, Theorem C.1.10 (i)).
On a closed Riemann surface the smooth sections of the bundle of `(0,1)`-forms modulo the image
of the differential operator are the `Lᵖ` `(0,1)`-forms modulo the image of the Sobolev
realization, for `1 < p < ∞`: a smooth `(0,1)`-form is sent to its Sobolev class. -/
def cokerSmoothSectionLinearMapEquivSobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯ ⧸ LinearMap.range (hD.smoothSectionLinearMap hDs)) ≃ₗ[ℝ]
      zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range :=
  (Submodule.Quotient.equiv _ _ (smoothZeroOneSectionsEquiv F V).symm (by
    rw [range_smoothSectionLinearMap, Submodule.map_symm_eq_iff])).trans
    (hD.cokerSmoothLEquivSobolevL A hDs hp hp_top)

@[simp]
theorem cokerSmoothSectionLinearMapEquivSobolevL_mk (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ : Cₛ^∞⟮𝓘(ℝ, ℂ); Z, W⟯) :
    hD.cokerSmoothSectionLinearMapEquivSobolevL hDs A hp hp_top (Submodule.Quotient.mk σ) =
      Submodule.Quotient.mk
        (smoothZeroOneSectionsToSobolev A p ((smoothZeroOneSectionsEquiv F V).symm σ)) := by
  simp only [cokerSmoothSectionLinearMapEquivSobolevL, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
    cokerSmoothLEquivSobolevL_mk]

/-- **The index of the differential operator is the Sobolev index.** On a closed Riemann surface,
the differential operator of a smooth real Cauchy–Riemann operator has on smooth sections the
index of its realization `W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`, for `1 < p < ∞`. -/
theorem index_smoothSectionLinearMap_eq_index_sobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.smoothSectionLinearMap hDs).index = (hD.sobolevL A hDs volume p).index := by
  rw [index_smoothSectionLinearMap, index_smoothL_eq_index_sobolevL A hD hDs hp hp_top]

/-- The differential operator of a smooth real Cauchy–Riemann operator on a closed Riemann
surface has on smooth sections the index of its realization
`W^{k+1,p}(M, V) → W^{k,p}(M, Λ^{0,1} ⊗ V)`, for every order `k` and `1 < p < ∞`. -/
theorem index_smoothSectionLinearMap_eq_index_sobolevSuccL (hp : 1 < p) (hp_top : p ≠ ⊤)
    (k : ℕ) :
    (hD.smoothSectionLinearMap hDs).index = (hD.sobolevSuccL A hDs volume p k).index := by
  rw [index_smoothSectionLinearMap_eq_index_sobolevL hD hDs A hp hp_top,
    index_sobolevSuccL A hD hDs hp hp_top k]

/-- On a closed Riemann surface, the differential operator of a smooth real Cauchy–Riemann operator
is onto on smooth sections exactly when its realization on `W^{1,p}` is, for `1 < p < ∞`. -/
theorem smoothSectionLinearMap_surjective_iff_sobolevL_surjective (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (hD.smoothSectionLinearMap hDs) ↔
      Function.Surjective (hD.sobolevL A hDs volume p) := by
  rw [smoothSectionLinearMap_eq_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Surjective.of_comp_iff' (smoothZeroOneSectionsEquiv F V).bijective,
    smoothL_surjective_iff_sobolevL_surjective A hD hDs hp hp_top]

end IsRealCauchyRiemannOperator

end TauCeti
