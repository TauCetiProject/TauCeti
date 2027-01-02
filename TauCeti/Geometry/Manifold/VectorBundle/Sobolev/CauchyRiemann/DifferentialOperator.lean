/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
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

The linear equivalence `TauCeti.smoothZeroOneSectionsEquiv` between the two spaces of smooth
`(0,1)`-forms carries the first map to the second
(`TauCeti.IsRealCauchyRiemannOperator.smoothSectionLinearMap_eq_comp`). On a closed surface, the
kernel, cokernel and index of the differential operator on smooth sections are therefore those of
the Sobolev realizations for `1 < p < ∞`, by elliptic regularity of the Sobolev realizations
(McDuff–Salamon, Theorem C.1.10 (i)).

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.kerSmoothSectionLinearMapEquivSobolevL`: the kernel of the
  differential operator is the kernel of the Sobolev realization, for `1 < p`.
* `TauCeti.IsRealCauchyRiemannOperator.cokerSmoothSectionLinearMapEquivSobolevL`: the cokernel of
  the differential operator on smooth sections is the cokernel of the Sobolev realization, for
  `1 < p < ∞`.

## Main results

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

namespace IsRealCauchyRiemannOperator

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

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
