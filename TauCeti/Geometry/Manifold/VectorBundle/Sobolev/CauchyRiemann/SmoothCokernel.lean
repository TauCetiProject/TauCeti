/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothRange
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# The smooth and Sobolev cokernels of a real Cauchy–Riemann operator

The map from a smooth `(0,1)`-form to its Sobolev class identifies the two cokernels.
Smooth range regularity proves injectivity, and the smooth formal-adjoint representatives
of Sobolev cokernel classes prove surjectivity.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace TauCeti.ComplexManifold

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

variable (F V) in
/-- The real submodule of smooth forms of type `(0,1)` on a complex curve. -/
def smoothZeroOneSections :
    Submodule ℝ (Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯) where
  carrier := {s | ∀ x, s x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule x}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hs ht x := Submodule.add_mem _ (hs x) (ht x)
  smul_mem' c _ hs x := Submodule.smul_mem
    (((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x).restrictScalars ℝ) c (hs x)

omit [FiniteDimensional ℝ F] in
@[simp]
theorem mem_smoothZeroOneSections_iff
    {s : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯} :
    s ∈ smoothZeroOneSections F V ↔ ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (s x) := by
  change (∀ x, s x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule x) ↔ _
  simp only [mem_zeroOneFormSubmodule_iff]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace IsRealCauchyRiemannOperator

/-- The real Cauchy–Riemann operator as a linear map on smooth sections. -/
def smoothL : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯ →ₗ[ℝ] smoothZeroOneSections F V where
  toFun s := ⟨⟨D s, contMDiffOn_univ.1 (hDs.contMDiff (by simpa using s.contMDiff.contMDiffOn))⟩,
    mem_smoothZeroOneSections_iff.2 (hD.isZeroOneForm s)⟩
  map_add' s t := Subtype.ext <| ContMDiffSection.ext fun x ↦
    hD.add ((s.contMDiff x).mdifferentiableAt (by simp))
      ((t.contMDiff x).mdifferentiableAt (by simp))
  map_smul' c s := Subtype.ext <| ContMDiffSection.ext fun x ↦
    hD.smul_const c ((s.contMDiff x).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
@[simp]
theorem smoothL_apply (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) (x : M) :
    (hD.smoothL hDs s).val x = D s x := by
  simp [smoothL]

end IsRealCauchyRiemannOperator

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
theorem sobolevL_ofSmoothSection (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) :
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
  change _ =ᵐ[volume.restrict (A.tangentHom.image i)]
    A.tangentHom.coord i (fun x ↦ (hD.smoothL hDs s).val x) at hη
  rw [A.image_tangentHom, hValue] at hη
  exact hs.trans hη.symm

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
    exact ⟨s, Subtype.ext (ContMDiffSection.ext (congrFun hs))⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, sobolevL_ofSmoothSection A hD hDs s⟩

include hD hDs in
private theorem ker_mkQ_comp_smoothZeroOneSectionsToSobolev (hp : 1 < p) :
    ((hD.sobolevL A hDs volume p).range.mkQ ∘ₗ smoothZeroOneSectionsToSobolev A p).ker =
      (hD.smoothL hDs).range := by
  ext η
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff A hD hDs hp]

variable [RiemannianBundle V] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  (cov : CovariantDerivative 𝓘(ℝ, ℂ) F V) [cov.ContMDiffCovariantDerivative ∞]

include hD hDs in
/-- On a closed Riemann surface the natural map identifies the smooth and Sobolev cokernels
of a real Cauchy–Riemann operator for `1 < p < ∞`. -/
def smoothCokernelEquivSobolev (hp : 1 < p) (hp_top : p ≠ ⊤) (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫) :
    (smoothZeroOneSections F V ⧸ (hD.smoothL hDs).range) ≃ₗ[ℝ]
      zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range := by
  let L := (hD.sobolevL A hDs volume p).range.mkQ ∘ₗ smoothZeroOneSectionsToSobolev A p
  have hsurj : Function.Surjective L := by
    intro y
    let e := hD.kerFormalAdjointEquivQuotientRange A hDs cov hp hp_top hcov hJ hV
    obtain ⟨η, rfl⟩ := e.surjective y
    obtain ⟨hs, hη01, -⟩ := (hD.mem_kerFormalAdjoint cov).1 η.property
    refine ⟨⟨⟨η, hs⟩, mem_smoothZeroOneSections_iff.2 hη01⟩, ?_⟩
    rw [kerFormalAdjointEquivQuotientRange_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    rw [coe_smoothZeroOneSectionsToSobolev, coe_kerFormalAdjointToZeroOne]
    exact congrArg (SobolevSection.ofContMDiffSection A.tangentHom volume p 0)
      (ContMDiffSection.ext fun _ ↦ rfl)
  exact ((hD.smoothL hDs).range.quotEquivOfEq L.ker
    (ker_mkQ_comp_smoothZeroOneSectionsToSobolev A hD hDs hp).symm).trans
    (L.quotKerEquivOfSurjective hsurj)

@[simp]
theorem smoothCokernelEquivSobolev_apply_mk (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (η : smoothZeroOneSections F V) :
    hD.smoothCokernelEquivSobolev A hDs cov hp hp_top hcov hJ hV (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (smoothZeroOneSectionsToSobolev A p η) := by
  unfold smoothCokernelEquivSobolev
  rfl

end IsRealCauchyRiemannOperator

end TauCeti
