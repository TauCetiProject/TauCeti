/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Inhomogeneous
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.AEEq
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Local

/-!
# Smooth preimages under a real Cauchy–Riemann operator

A Sobolev section whose image under a smooth real Cauchy–Riemann operator is the Sobolev
representative of a smooth form has a smooth representative satisfying the equation everywhere.
This applies to arbitrary finite bundle atlases and all `1 < p ≤ ∞`.
-/

public noncomputable section

open Bundle Complex MeasureTheory Set
open ContinuousLinearMap
  (complexAntilinearPartL_apply_one lsmul lsmul_I_mul_lsmul_I)
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace TauCeti.IsRealCauchyRiemannOperator

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSmoothRange : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
  {w : SobolevSection A volume p 1}

include hD hDs in
private theorem exists_contDiffOn_ae_eq_chartValueL_of_sobolevL_eq_ofContMDiffSection
    (hp : 1 < p)
    (hw : (hD.sobolevL A hDs volume p w : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0 ⟨η, η.contMDiff.of_le (by simp)⟩)
    (i : Fin A.n) :
    ∃ g : ℂ → F, ContDiffOn ℝ ∞ g (A.image i) ∧
      A.sectionChartData.chartValueL volume p 1 i w =ᵐ[volume.restrict (A.image i)] g := by
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i w
  have hChart := chartValueL_sobolevL_ae A hD hDs volume p w hDu
  rw [hw] at hChart
  have hEta := SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom volume p 0
    ⟨η, η.contMDiff.of_le (by simp)⟩ i
  rw [A.image_tangentHom] at hEta
  have hSmooth : ContDiffOn ℝ ∞ (A.tangentHom.coord i η) (A.image i) := by
    rw [← A.image_tangentHom i]
    exact (A.tangentHom.contDiffOn_coord η.contMDiff i).mono
      (A.tangentHom.image_subset_target_inter_preimage_baseSet i)
  refine exists_contDiffOn_ae_eq_of_hasWeakFDerivOn_cauchyRiemann_eq (ℓ := ⊤)
    (J := fun _ ↦ lsmul ℝ ℂ I) (S := fun z ↦ (2 : ℝ) •
      (ContinuousLinearMap.apply ℝ F (1 : ℂ)).comp (A.chartZeroOrder D i z))
    (f := fun z ↦ (2 : ℝ) • A.tangentHom.coord i η z 1)
    contDiffOn_const
    ((contDiffOn_const.clm_comp (A.contDiffOn_chartZeroOrder_image hD hDs i)).const_smul _)
    (fun _ _ ↦ lsmul_I_mul_lsmul_I) hp (Lp.memLp _).memLpLoc hDu
    ((hSmooth.clm_apply contDiffOn_const).const_smul _) ?_
  filter_upwards [hChart, hEta] with z hz he
  have hz' := congrArg (fun L : ℂ →L[ℝ] F ↦ L 1) (hz.symm.trans he)
  simp only [add_apply, complexAntilinearPartL_apply_one, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hz' ⊢
  linear_combination (norm := module) (2 : ℝ) • hz'

include hD hDs in
/-- A Sobolev preimage of a smooth form under a smooth real Cauchy–Riemann operator
has a smooth representative satisfying the equation everywhere. -/
theorem exists_contMDiffSection_of_sobolevL_eq_ofContMDiffSection (hp : 1 < p)
    (hw : (hD.sobolevL A hDs volume p w : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0 ⟨η, η.contMDiff.of_le (by simp)⟩) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      w = SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩ ∧
        D s = η := by
  choose g hg hwg using
    exists_contDiffOn_ae_eq_chartValueL_of_sobolevL_eq_ofContMDiffSection A hD hDs hp hw
  obtain ⟨s₀, hs₀⟩ := SobolevSection.exists_ae_eq_coord w
  obtain ⟨s, -, hsg⟩ := A.exists_continuous_coord_eqOn_of_ae_eq (μ := volume)
    (fun i ↦ (hg i).continuousOn) fun i ↦ (hs₀ i).symm.trans (hwg i)
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% s) :=
    A.contMDiff_of_forall_contDiffOn_coord fun i ↦ (hg i).congr (hsg i)
  let s₁ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨s, hs.of_le (by simp)⟩
  have hws : w = SobolevSection.ofContMDiffSection A volume p 1 s₁ :=
    SobolevSection.eq_of_ae_eq_coord (s := s)
      (fun i ↦ (hwg i).trans (ae_restrict_of_forall_mem (A.image i).isOpen.measurableSet
        fun z hz ↦ (hsg i hz).symm))
      (fun i ↦ SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 s₁ i)
  refine ⟨⟨s, hs⟩, hws, ?_⟩
  have hDsc := (contMDiffOn_univ.1 (hDs.contMDiff (by simpa using hs.contMDiffOn))).continuous
  refine A.tangentHom.eq_of_continuous_of_coord_ae_eq (μ := volume)
    hDsc η.contMDiff.continuous fun (i : Fin A.n) ↦ ?_
  have hChart := chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume p s₁ i
  rw [← hws, hw] at hChart
  have hEta := SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom volume p 0
    ⟨η, η.contMDiff.of_le (by simp)⟩ i
  rw [A.image_tangentHom] at hEta ⊢
  exact hChart.symm.trans hEta

end TauCeti.IsRealCauchyRiemannOperator
