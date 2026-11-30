/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# The smooth and Sobolev cokernels of a real Cauchy–Riemann operator

The map from a smooth `(0,1)`-form to its Sobolev class identifies the two cokernels.
Smooth range regularity proves injectivity. Density of smooth forms and the Fredholm property
of the Sobolev realization prove surjectivity for finite exponents.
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
    Submodule.subtype_apply]
  apply congrArg (SobolevSection.ofContMDiffSection A.tangentHom volume p 0)
  exact ContMDiffSection.ext fun x ↦ congrFun (ContMDiffSection.coe_ofLE _ _) x

namespace IsRealCauchyRiemannOperator

variable [T2Space M]

include hD hDs in
/-- The smooth and Sobolev realizations agree on smooth sections. -/
theorem sobolevL_ofContMDiffSection (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
    hD.sobolevL A hDs volume p
      (SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩) =
      smoothZeroOneSectionsToSobolev A p (hD.smoothL hDs s) := by
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦ ?_)
  have hs := chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume p
    ⟨s, s.contMDiff.of_le (by simp)⟩ i
  have hη := SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom volume p 0
    ⟨(hD.smoothL hDs s).val, (hD.smoothL hDs s).val.contMDiff.of_le (by simp)⟩ i
  rw [coe_smoothZeroOneSectionsToSobolev]
  apply (A.ae_image_tangentHom_iff volume i).2
  have hValue : (fun x ↦ (hD.smoothL hDs s).val x) = D s := funext (hD.smoothL_apply hDs s)
  rw [A.image_tangentHom] at hη
  exact hs.trans (hη.trans (Filter.EventuallyEq.of_eq
    (congrArg (A.tangentHom.coord i) hValue))).symm

include hD hDs in
/-- A smooth `(0,1)`-form is in the smooth image of `D` exactly when its Sobolev section is in
the Sobolev image. This holds for every `1 < p ≤ ∞`. -/
theorem smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff (hp : 1 < p)
    (η : smoothZeroOneSections F V) :
    smoothZeroOneSectionsToSobolev A p η ∈ (hD.sobolevL A hDs volume p).range ↔
      η ∈ (hD.smoothL hDs).range := by
  rw [LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    have h := congrArg Subtype.val hw
    rw [coe_smoothZeroOneSectionsToSobolev] at h
    obtain ⟨s, -, hs⟩ := exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection A hD hDs hp h
    exact ⟨s, Subtype.ext (ContMDiffSection.ext fun x ↦
      (hD.smoothL_apply hDs s x).trans (congrFun hs x))⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, sobolevL_ofContMDiffSection A hD hDs s⟩

include hD hDs in
private theorem ker_mkQ_comp_smoothZeroOneSectionsToSobolev (hp : 1 < p) :
    ((hD.sobolevL A hDs volume p).range.mkQ ∘ₗ smoothZeroOneSectionsToSobolev A p).ker =
      (hD.smoothL hDs).range := by
  ext η
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff A hD hDs hp]

private theorem denseRange_smoothZeroOneSectionsToSobolev (hp_top : p ≠ ⊤) :
    DenseRange (smoothZeroOneSectionsToSobolev A p) :=
  (dense_ofContMDiffSection_zeroOneSobolevSections A volume 0 hp_top).mono <| by
    rintro w ⟨σ, hσ, hw⟩
    refine ⟨⟨σ, mem_smoothZeroOneSections_iff.2 hσ⟩, Subtype.ext ?_⟩
    rw [coe_smoothZeroOneSectionsToSobolev, hw]
    exact congrArg (SobolevSection.ofContMDiffSection A.tangentHom volume p 0)
      (ContMDiffSection.ext fun x ↦ (congrFun (ContMDiffSection.coe_ofLE _ σ) x).symm)

include hD hDs in
private theorem surjective_mkQ_comp_smoothZeroOneSectionsToSobolev (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective
      ((hD.sobolevL A hDs volume p).range.mkQ ∘ₗ smoothZeroOneSectionsToSobolev A p) := by
  let P := (hD.sobolevL A hDs volume p).range
  have hsup : P ⊔ (smoothZeroOneSectionsToSobolev A p).range = ⊤ :=
    (isFredholm_sobolevL A hD hDs hp hp_top).range_sup_range_eq_top
      (denseRange_smoothZeroOneSectionsToSobolev A hp_top)
  intro y
  obtain ⟨w, rfl⟩ := P.mkQ_surjective y
  have hw : w ∈ P ⊔ (smoothZeroOneSectionsToSobolev A p).range := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, ⟨η, rfl⟩, hab⟩ := Submodule.mem_sup.1 hw
  have ha₀ : P.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero P).2 ha
  refine ⟨η, ?_⟩
  rw [LinearMap.comp_apply]
  calc
    _ = P.mkQ (a + smoothZeroOneSectionsToSobolev A p η) := by rw [map_add, ha₀, zero_add]
    _ = P.mkQ w := congrArg P.mkQ hab

include hD hDs in
/-- On a closed Riemann surface the natural map identifies the smooth and Sobolev cokernels
of a real Cauchy–Riemann operator for `1 < p < ∞`. -/
def smoothCokernelEquivSobolev (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (smoothZeroOneSections F V ⧸ (hD.smoothL hDs).range) ≃ₗ[ℝ]
      zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range := by
  let L := (hD.sobolevL A hDs volume p).range.mkQ ∘ₗ smoothZeroOneSectionsToSobolev A p
  exact ((hD.smoothL hDs).range.quotEquivOfEq L.ker
    (ker_mkQ_comp_smoothZeroOneSectionsToSobolev A hD hDs hp).symm).trans
    (L.quotKerEquivOfSurjective
      (surjective_mkQ_comp_smoothZeroOneSectionsToSobolev A hD hDs hp hp_top))

@[simp]
theorem smoothCokernelEquivSobolev_apply_mk (hp : 1 < p) (hp_top : p ≠ ⊤)
    (η : smoothZeroOneSections F V) :
    hD.smoothCokernelEquivSobolev A hDs hp hp_top (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (smoothZeroOneSectionsToSobolev A p η) := by
  unfold smoothCokernelEquivSobolev
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply, Submodule.mkQ_apply]

end IsRealCauchyRiemannOperator

end TauCeti
