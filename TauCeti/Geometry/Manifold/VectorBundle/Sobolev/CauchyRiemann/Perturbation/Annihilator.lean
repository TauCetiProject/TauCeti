/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.Basic
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Covector
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ChartSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Local covectors for annihilators of a rough Sobolev Cauchy–Riemann operator

For an open set `Q` with closure inside `A.image i`, a range annihilator on
forms supported in the chart patch over `Q` is integration against an `L^{q'}` field of
real covectors, where `q'` is conjugate to the source exponent `q`. The chart equation
uses the actual projected rough coefficient. At `q = 2` the representing covector has
one local weak derivative and satisfies the transpose equation almost everywhere.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.2.3, the cokernel step.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace Complex
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal NNReal ContDiff TauCeti.ComplexManifold Distributions Topology

namespace TauCeti

open IsRealCauchyRiemannOperator

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealRoughAnnihilator : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))]

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

local notation "HomAtlas" => A.hom (𝕜 := ℝ) A.tangentHom.closure_dom_subset_baseSet
local notation "Coefficient" => SobolevSection HomAtlas volume r 0

section CompactTests

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {q' : ℝ≥0∞} [Fact (1 ≤ q')] [(q : ℝ≥0∞).HolderConjugate q']

local notation "Source" => SobolevSection A volume q 1
local notation "OrdinaryForms" => SobolevSection A.tangentHom volume q 0
local notation "Forms" => zeroOneSobolevSections A volume q 0

local notation "H" => (ℂ →L[ℝ] F)

private def antiPostcomp : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] H :=
  ContinuousLinearMap.compL ℝ F H H complexAntilinearPartL

private def chartPerturbation (α : Coefficient) (i : Fin A.n) (z : ℂ) : F →L[ℝ] H :=
  antiPostcomp ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z)

include hD hDs in
private theorem perturbed_chart_from_smooth_section
    (hr : 2 < r) (hqr : q ≤ r) (α : Coefficient)
    (ξ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume q 0 i
        ((hD.perturbedSobolevL A hDs volume hr hqr α
          (SobolevSection.ofContMDiffSection A volume q 1 ξ) : Forms) : OrdinaryForms)
      =ᵐ[volume.restrict (A.image i : Set ℂ)] fun z ↦ A.tangentHom.coord i (D ξ) z +
        chartPerturbation A α i z (A.coord i ξ z) := by
  let u : Source := SobolevSection.ofContMDiffSection A volume q 1 ξ
  let b : OrdinaryForms := hD.sobolevL A hDs volume q u
  let a : OrdinaryForms := perturbationL A volume hr hqr α u
  have hadd := (ae_image_tangentHom_iff A volume i).1 (Lp.coeFn_add
    (A.tangentHom.sectionChartData.chartValueL volume q 0 i b)
    (A.tangentHom.sectionChartData.chartValueL volume q 0 i a))
  filter_upwards [hadd,
    IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume q ξ i,
    chartValueL_perturbationL_ae A volume hr hqr α u i,
    SobolevSection.chartValueL_ofContMDiffSection_ae A volume q 1 ξ i]
    with z hz hbase hpert hξ
  rw [perturbedSobolevL_apply, Submodule.coe_add]
  -- The chart-value reader takes the underlying Sobolev data of the two ambient form sections.
  change A.tangentHom.sectionChartData.chartValueL volume q 0 i
    ((b : _) + (a : _)) z = _
  rw [map_add, hz, Pi.add_apply, hbase, hpert, hξ]
  simp only [chartPerturbation, antiPostcomp, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply]
  -- The two ambient chart readings use definitionally equal Sobolev data coercions.
  rfl

include hD hDs in
/-- Compactly supported tests of the actual rough Sobolev realization give the local covector
annihilator equation. -/
theorem exists_memLp_forall_integral_eq_zero_of_rough_annihilator
    (hr : 2 < r) (hqr : q ≤ r) (hq : 1 < q) (α : Coefficient)
    (Λ : Forms →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.perturbedSobolevL A hDs volume hr hqr α w) = 0)
    (i : Fin A.n) {Q : Opens ℂ} (hQi : closure (Q : Set ℂ) ⊆ A.image i) :
    ∃ θ : ℂ → F →L[ℝ] ℝ, MemLp θ q' (volume.restrict Q) ∧
      (∀ w : Forms, (w : OrdinaryForms) ∈
          SobolevSection.aeZeroOff A.tangentHom volume q 0 ((A.chart i).symm '' Q) →
        Λ w = ∫ z in Q, θ z (A.tangentHom.sectionChartData.chartValueL volume q 0 i
          (w : OrdinaryForms) z 1)) ∧
      ∀ φ : 𝓓(Q, F), ∫ z, θ z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) +
        A.chartZeroOrder D i z ((φ : ℂ → F) z) + complexAntilinearPartL
          ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z (φ z))) 1) = 0 := by
  simpa only [chartPerturbation, antiPostcomp, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply] using
    exists_memLp_forall_integral_eq_zero_of_chart_perturbed_annihilator
      (q := q') A hD (by exact_mod_cast hq) ENNReal.coe_ne_top
      (hD.perturbedSobolevL A hDs volume hr hqr α) Λ hΛ
      (Z := chartPerturbation A α) (perturbed_chart_from_smooth_section A hD hDs hr hqr α) i hQi

end CompactTests

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ((2 : ℝ≥0) : ℝ≥0∞).HolderConjugate 2 := by
  simpa using NNReal.HolderConjugate.two_two.coe_ennreal

local notation "Forms" => zeroOneSobolevSections A volume 2 0
local notation "OrdinaryForms" => SobolevSection A.tangentHom volume 2 0
local notation "H" => (ℂ →L[ℝ] F)

private def chartPerturbedOneForm (α : Coefficient) (i : Fin A.n) (z : ℂ) : F →L[ℝ] H :=
  A.chartZeroOrder D i z + chartPerturbation A α i z

include hD hDs in
private theorem memLpLoc_roughChart
    (α : Coefficient) (i : Fin A.n) {Q : Opens ℂ} (hQimg : (Q : Set ℂ) ⊆ A.image i) :
    MemLpLoc r Q (chartPerturbedOneForm A (D := D) α i) := by
  -- Use the canonical operator norms for the nested Hom model before elaborating the Lp class.
  let : NormedAddCommGroup (ℂ →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (F →L[ℝ] ℂ →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  let a : Lp (F →L[ℝ] H) r (volume.restrict ((HomAtlas).sectionChartData.image i : Set ℂ)) :=
    (HomAtlas).sectionChartData.chartValueL volume r 0 i α
  have himage : (HomAtlas).sectionChartData.image i = A.image i :=
    FiniteBundleAtlas.image_hom (A := A) (𝕜 := ℝ)
      (h := fun j ↦ A.tangentHom.closure_dom_subset_baseSet j) i
  have hi : (Q : Set ℂ) ⊆ (HomAtlas).sectionChartData.image i :=
    (congrArg (fun s : Opens ℂ ↦ (Q : Set ℂ) ⊆ s) himage).mpr hQimg
  have ha : MemLpLoc r Q (fun z : ℂ ↦ a z) (volume : Measure ℂ) :=
    ((Lp.memLp a).mono_measure (Measure.restrict_mono hi le_rfl)).memLpLoc
  have h₁ : MemLpLoc r Q (A.chartZeroOrder D i) :=
    ((A.contDiffOn_chartZeroOrder_image hD hDs i).continuousOn.mono hQimg).memLpLoc
  have h₂ : MemLpLoc (r : ℝ≥0∞) (Q : Set ℂ)
      (fun z ↦ antiPostcomp (F := F) (a z)) (volume : Measure ℂ) := by
    exact ha.clm_comp (F := F →L[ℝ] H) (G := F →L[ℝ] H) (antiPostcomp (F := F))
  exact h₁.add h₂

/-- Twice the value on `1` of the total zeroth-order coefficient of the rough realization,
with the actual type-(0,1) projection on the rough part. -/
def twoChartPerturbedZeroOrderAtOne (α : Coefficient) (i : Fin A.n) (z : ℂ) : F →L[ℝ] F :=
  evalTwiceAtOneL (chartPerturbedOneForm A (D := D) α i z)

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
/-- The normalized chart coefficient acts by twice the value at `1` of the zeroth-order terms. -/
@[simp]
theorem twoChartPerturbedZeroOrderAtOne_apply (α : Coefficient) (i : Fin A.n) (z : ℂ) (v : F) :
    twoChartPerturbedZeroOrderAtOne A (D := D) α i z v =
      (2 : ℝ) • (A.chartZeroOrder D i z v +
        complexAntilinearPartL ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z v)) 1 := by
  simp only [twoChartPerturbedZeroOrderAtOne, evalTwiceAtOneL_apply, chartPerturbedOneForm,
    chartPerturbation, antiPostcomp, smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_apply]

include hD hDs in
/-- The local covector representing a rough Sobolev annihilator at exponent two has a weak
Fréchet derivative and satisfies the transpose equation almost everywhere in the chart. -/
theorem exists_hasWeakFDerivOn_ae_transpose_eq_zero_of_rough_annihilator
    (hr : 2 < r) (α : Coefficient) (Λ : Forms →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.perturbedSobolevL A hDs volume hr (le_of_lt hr) α w) = 0)
    (i : Fin A.n) {Q : Opens ℂ} (hQi : closure (Q : Set ℂ) ⊆ A.image i) :
    ∃ (θ : ℂ → F →L[ℝ] ℝ) (Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ),
      MemLp θ 2 (volume.restrict Q) ∧ HasWeakFDerivOn volume Q θ Dθ ∧ MemLpLoc 2 Q Dθ ∧
      (∀ᵐ z ∂volume.restrict (Q : Set ℂ), cauchyRiemannTranspose
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
        (twoChartPerturbedZeroOrderAtOne A (D := D) α i) θ Dθ z = 0) ∧
      ∀ w : Forms, (w : OrdinaryForms) ∈
          SobolevSection.aeZeroOff A.tangentHom volume 2 0 ((A.chart i).symm '' Q) →
        Λ w = ∫ z in Q, θ z (A.tangentHom.sectionChartData.chartValueL volume 2 0 i
          (w : OrdinaryForms) z 1) := by
  obtain ⟨θ, hθ, hrep, htest⟩ := exists_memLp_forall_integral_eq_zero_of_rough_annihilator
    (q := 2) (q' := 2) A hD hDs hr (le_of_lt hr) (by norm_num) α Λ hΛ i hQi
  let Zf := chartPerturbedOneForm A (D := D) α i
  have hZ := memLpLoc_roughChart A hD hDs α i (subset_closure.trans hQi)
  have hS : MemLpLoc r Q (twoChartPerturbedZeroOrderAtOne A (D := D) α i) := by
    exact hZ.clm_comp (F := F →L[ℝ] H) (G := F →L[ℝ] F) evalTwiceAtOneL
  have hr' : (2 : ℝ≥0∞) < r := by exact_mod_cast hr
  have hexp : (r : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < 1 :=
    lt_of_lt_of_eq (ENNReal.add_lt_add_right (by norm_num) (ENNReal.inv_lt_inv.2 hr'))
      ENNReal.inv_two_add_inv_two
  have htest' (φ : 𝓓(Q, F)) :
      ∫ z, θ z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) + Zf z (φ z)) 1) = 0 := by
    simpa only [Zf, chartPerturbedOneForm, chartPerturbation, antiPostcomp,
      ContinuousLinearMap.compL_apply, add_apply, ContinuousLinearMap.comp_apply, ← add_assoc]
      using htest φ
  have hW := memWkpLoc_one_of_forall_integral_apply_complexAntilinearPartL_eq_zero
    hr' hexp hθ.memLpLoc hZ htest' ENNReal.one_lt_two ENNReal.ofNat_ne_top hr'.le
  obtain ⟨_, Dθ, hDθ, hDθp⟩ := memWkpLoc_succ_iff_of_isOpen.1 hW
  refine ⟨θ, Dθ, hθ, hDθ, hDθp.memLpLoc, ?_, hrep⟩
  have hpair := hθ.memLpLoc.locallyIntegrableOn_clm_comp hS
    (by simpa only [add_comm] using hexp.le) Q.isOpen.isLocallyClosed
  exact ae_cauchyRiemannTranspose_eq_zero_of_forall_integral_apply_cauchyRiemann_eq_zero
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) hDθ hpair fun φ ↦ by
      simpa only [twoChartPerturbedZeroOrderAtOne, evalTwiceAtOneL_apply, Zf] using
        integral_apply_cauchyRiemann_eq_zero_of_integral_eq_zero (htest' φ)

end TauCeti
