/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# The smooth and Sobolev kernels and cokernels of a real Cauchy–Riemann operator

The map from a smooth `(0,1)`-form to its Sobolev class identifies the two cokernels.
Smooth range regularity proves injectivity. Density of smooth forms and the Fredholm property
of the Sobolev realization prove surjectivity for finite exponents. By elliptic regularity the
kernels agree as well, so the operator has the same index on smooth and on Sobolev sections.

## Main results

* `TauCeti.smoothZeroOneSectionsToSobolev`: smooth `(0,1)`-forms as Sobolev forms, injective
  (`TauCeti.smoothZeroOneSectionsToSobolev_injective`) with dense range for `p ≠ ∞`
  (`TauCeti.denseRange_smoothZeroOneSectionsToSobolev`).
* `TauCeti.IsRealCauchyRiemannOperator.cokerSmoothLEquivSobolevL`: for `1 < p < ∞` the smooth and
  Sobolev cokernels are linearly equivalent, as an instance of `LinearMap.cokerEquivOfRegularity`.
* `TauCeti.IsRealCauchyRiemannOperator.finiteDimensional_quotient_range_smoothL`: on a compact
  Hausdorff surface the smooth cokernel is finite-dimensional.
* `TauCeti.IsRealCauchyRiemannOperator.kerSmoothLEquivSobolevL`: for `1 < p` the smooth and Sobolev
  kernels are linearly equivalent, and finite-dimensional on a compact Hausdorff surface
  (`TauCeti.IsRealCauchyRiemannOperator.finiteDimensional_ker_smoothL`).
* `TauCeti.IsRealCauchyRiemannOperator.index_smoothL_eq_index_sobolevL`: the smooth and Sobolev
  indices agree for `1 < p < ∞`.
* `TauCeti.IsRealCauchyRiemannOperator.smoothL_surjective_iff_sobolevL_surjective`: the operator is
  onto on smooth sections exactly when it is onto on `W^{1,p}`, for `1 < p < ∞`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10 (i) (regularity of the cokernel).
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSmoothCokernel : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- A smooth `(0,1)`-form as a Sobolev section of order zero. -/
def smoothZeroOneSectionsToSobolev :
    smoothZeroOneSections F V →ₗ[ℝ] zeroOneSobolevSections A volume p 0 :=
  ((SobolevSection.ofContMDiffSection A.tangentHom volume p 0).comp
    ((ContMDiffSection.ofLE (by simp)).comp (smoothZeroOneSections F V).subtype)).codRestrict _
    fun η ↦ ofContMDiffSection_mem_zeroOneSobolevSections (by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, ContMDiffSection.coe_ofLE] using
        mem_smoothZeroOneSections_iff.1 η.property)

@[simp]
theorem coe_smoothZeroOneSectionsToSobolev (η : smoothZeroOneSections F V) :
    (smoothZeroOneSectionsToSobolev A p η : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0
        ⟨η.val, η.val.contMDiff.of_le (by simp)⟩ := by
  simp only [smoothZeroOneSectionsToSobolev, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, ContMDiffSection.ofLE_eq_mk]

variable (p) in
/-- The map from smooth `(0,1)`-forms to their Sobolev sections is injective. -/
theorem smoothZeroOneSectionsToSobolev_injective :
    Function.Injective (smoothZeroOneSectionsToSobolev A p) := fun η η' h ↦ by
  have h' := congrArg Subtype.val h
  rw [coe_smoothZeroOneSectionsToSobolev, coe_smoothZeroOneSectionsToSobolev] at h'
  have h'' := SobolevSection.ofContMDiffSection_injective A.tangentHom volume p 0 h'
  exact Subtype.ext (ContMDiffSection.ext fun x ↦ congrArg (· x) h'')

variable [T2Space M] in
/-- For `p ≠ ∞`, smooth `(0,1)`-forms are dense in the Sobolev `(0,1)`-forms of order zero. -/
theorem denseRange_smoothZeroOneSectionsToSobolev (hp_top : p ≠ ⊤) :
    DenseRange (smoothZeroOneSectionsToSobolev A p) :=
  (dense_ofContMDiffSection_zeroOneSobolevSections A volume 0 hp_top).mono <| by
    rintro w ⟨σ, hσ, hw⟩
    refine ⟨⟨σ, mem_smoothZeroOneSections_iff.2 hσ⟩, Subtype.ext ?_⟩
    rw [coe_smoothZeroOneSectionsToSobolev, hw, ContMDiffSection.ofLE_eq_mk]

namespace IsRealCauchyRiemannOperator

variable [T2Space M]

include hD hDs in
/-- The smooth and Sobolev realizations agree on smooth sections. -/
theorem sobolevL_ofContMDiffSection (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
    hD.sobolevL A hDs volume p
      (SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩) =
      smoothZeroOneSectionsToSobolev A p (hD.smoothL hDs s) := by
  refine Subtype.ext ((coe_sobolevL_ofContMDiffSection A hD hDs volume p
    (η := ⟨(hD.smoothL hDs s).val, (hD.smoothL hDs s).val.contMDiff.of_le (by simp)⟩)
    fun x ↦ (hD.smoothL_apply hDs s x).symm).trans
      (coe_smoothZeroOneSectionsToSobolev A _).symm)

include hD hDs in
/-- `sobolevL_ofContMDiffSection` as a commuting square of linear maps. -/
private theorem sobolevL_ofContMDiffSection_ofLE (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
    hD.sobolevL A hDs volume p
      ((SobolevSection.ofContMDiffSection A volume p 1 ∘ₗ ContMDiffSection.ofLE (by simp)) s) =
      smoothZeroOneSectionsToSobolev A p (hD.smoothL hDs s) := by
  rw [LinearMap.comp_apply, ContMDiffSection.ofLE_eq_mk]
  exact sobolevL_ofContMDiffSection A hD hDs s

include hD hDs in
/-- **Regularity of Sobolev preimages of smooth forms**, in the form used by
`LinearMap.cokerEquivOfRegularity`: a Sobolev preimage of a smooth form is the Sobolev class of a
smooth section. -/
private theorem exists_eq_ofContMDiffSection_of_sobolevL_eq (hp : 1 < p)
    (w : SobolevSection A volume p 1) (η : smoothZeroOneSections F V)
    (h : hD.sobolevL A hDs volume p w = smoothZeroOneSectionsToSobolev A p η) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      (SobolevSection.ofContMDiffSection A volume p 1 ∘ₗ ContMDiffSection.ofLE (by simp)) s =
        w := by
  have h' := congrArg Subtype.val h
  rw [coe_smoothZeroOneSectionsToSobolev] at h'
  obtain ⟨s, hws, -⟩ := exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection A hD hDs hp h'
  exact ⟨s, by rw [LinearMap.comp_apply, ContMDiffSection.ofLE_eq_mk, hws]⟩

include hD hDs in
/-- A smooth `(0,1)`-form is in the smooth image of `D` exactly when its Sobolev section is in
the Sobolev image. This holds for every `1 < p ≤ ∞`. -/
theorem smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff (hp : 1 < p)
    (η : smoothZeroOneSections F V) :
    smoothZeroOneSectionsToSobolev A p η ∈ (hD.sobolevL A hDs volume p).range ↔
      η ∈ (hD.smoothL hDs).range := by
  rw [← Submodule.mem_comap, LinearMap.comap_range_eq_range_of_regularity
    (sobolevL_ofContMDiffSection_ofLE (p := p) A hD hDs)
    (smoothZeroOneSectionsToSobolev_injective A p)
    (exists_eq_ofContMDiffSection_of_sobolevL_eq A hD hDs hp)]

include hD hDs in
/-- **Cokernel regularity** (McDuff–Salamon, Theorem C.1.10 (i)). On a closed Riemann surface the
natural map identifies the smooth and Sobolev cokernels of a real Cauchy–Riemann operator for
`1 < p < ∞`. -/
noncomputable def cokerSmoothLEquivSobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (smoothZeroOneSections F V ⧸ (hD.smoothL hDs).range) ≃ₗ[ℝ]
      zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range :=
  LinearMap.cokerEquivOfRegularity (sobolevL_ofContMDiffSection_ofLE (p := p) A hD hDs)
    (smoothZeroOneSectionsToSobolev_injective A p)
    (exists_eq_ofContMDiffSection_of_sobolevL_eq A hD hDs hp)
    ((isFredholm_sobolevL A hD hDs hp hp_top).range_sup_range_eq_top
      (TauCeti.denseRange_smoothZeroOneSectionsToSobolev A hp_top))

@[simp]
theorem cokerSmoothLEquivSobolevL_mk (hp : 1 < p) (hp_top : p ≠ ⊤)
    (η : smoothZeroOneSections F V) :
    hD.cokerSmoothLEquivSobolevL A hDs hp hp_top (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (smoothZeroOneSectionsToSobolev A p η) :=
  LinearMap.cokerEquivOfRegularity_mk _ _ _ _ η

include hD hDs in
/-- **The smooth cokernel is finite-dimensional.** On a closed Riemann surface, the smooth
`(0,1)`-forms modulo the image of a smooth real Cauchy–Riemann operator on smooth sections form a
finite-dimensional real vector space. -/
theorem finiteDimensional_quotient_range_smoothL [CompactSpace M] :
    FiniteDimensional ℝ (smoothZeroOneSections F V ⧸ (hD.smoothL hDs).range) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  have := finiteDimensional_quotient_range_sobolevL A hD hDs (p := 2) (by norm_num) (by norm_num)
  exact (hD.cokerSmoothLEquivSobolevL A hDs (p := 2)
    (by norm_num) (by norm_num)).symm.finiteDimensional

include hD hDs in
/-- **Kernel regularity.** On a closed Riemann surface the smooth solutions of `D s = 0` are the
Sobolev solutions, for `1 < p`: a smooth section is sent to its Sobolev class. -/
noncomputable def kerSmoothLEquivSobolevL (hp : 1 < p) :
    (hD.smoothL hDs).ker ≃ₗ[ℝ] (hD.sobolevL A hDs volume p).ker :=
  LinearMap.kerEquivOfRegularity (sobolevL_ofContMDiffSection_ofLE (p := p) A hD hDs)
    ((SobolevSection.ofContMDiffSection_injective A volume p 1).comp
      (ContMDiffSection.ofLE_injective _))
    (smoothZeroOneSectionsToSobolev_injective A p)
    (exists_eq_ofContMDiffSection_of_sobolevL_eq A hD hDs hp)

@[simp]
theorem coe_kerSmoothLEquivSobolevL (hp : 1 < p) (s : (hD.smoothL hDs).ker) :
    (hD.kerSmoothLEquivSobolevL A hDs hp s : SobolevSection A volume p 1) =
      SobolevSection.ofContMDiffSection A volume p 1
        ⟨s.val, s.val.contMDiff.of_le (by simp)⟩ := by
  refine (LinearMap.coe_kerEquivOfRegularity_apply _ _ _ _ s).trans ?_
  rw [LinearMap.comp_apply, ContMDiffSection.ofLE_eq_mk]

include hD hDs in
/-- **The smooth kernel is finite-dimensional.** On a closed Riemann surface, the smooth solutions
of `D s = 0`, for a smooth real Cauchy–Riemann operator `D`, form a finite-dimensional real vector
space. -/
theorem finiteDimensional_ker_smoothL [CompactSpace M] :
    FiniteDimensional ℝ (hD.smoothL hDs).ker := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  have := finiteDimensional_ker_sobolevL A hD hDs (p := 2) (by norm_num) (by norm_num)
  exact Module.Finite.equiv (hD.kerSmoothLEquivSobolevL A hDs (p := 2) (by norm_num)).symm

include hD hDs in
/-- **The smooth index is the Sobolev index.** On a closed Riemann surface, a smooth real
Cauchy–Riemann operator has the same index on smooth sections as on `W^{1,p}`, `1 < p < ∞`. -/
theorem index_smoothL_eq_index_sobolevL (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.smoothL hDs).index = (hD.sobolevL A hDs volume p).index := by
  rw [ContinuousLinearMap.index_def]
  exact LinearMap.index_eq_of_regularity (sobolevL_ofContMDiffSection_ofLE (p := p) A hD hDs)
    ((SobolevSection.ofContMDiffSection_injective A volume p 1).comp
      (ContMDiffSection.ofLE_injective _))
    (smoothZeroOneSectionsToSobolev_injective A p)
    (exists_eq_ofContMDiffSection_of_sobolevL_eq A hD hDs hp)
    ((isFredholm_sobolevL A hD hDs hp hp_top).range_sup_range_eq_top
      (TauCeti.denseRange_smoothZeroOneSectionsToSobolev A hp_top))

include hD hDs in
/-- On a closed Riemann surface, a smooth real Cauchy–Riemann operator is onto on smooth sections
exactly when it is onto on `W^{1,p}`, `1 < p < ∞`. -/
theorem smoothL_surjective_iff_sobolevL_surjective (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (hD.smoothL hDs) ↔ Function.Surjective (hD.sobolevL A hDs volume p) := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    (hD.cokerSmoothLEquivSobolevL A hDs hp hp_top).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff]
  exact LinearMap.range_eq_top

end IsRealCauchyRiemannOperator

end TauCeti
