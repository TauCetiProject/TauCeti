/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Annihilator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Perturbation.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Covector
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ChartSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Local covectors for annihilators of a rough Sobolev Cauchy–Riemann operator

An annihilator of the range of the native rough perturbation is, on each relatively
compact chart domain, integration against a real continuous covector field. Compactly
supported chart tests give the annihilator equation with the actual rough projected
coefficient. At exponent two, local rough Sobolev regularity gives one weak derivative.
The two derivative terms and the zeroth-order transpose then sum to zero almost everywhere.

The chart argument allows each finite admitted source exponent and its Hölder conjugate.
The weak derivative and exact transpose result use source and target exponent two.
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

include hD hDs in
/-- The chart data of the realization of a smooth section `ξ` are, in chart `j`, the reading of
`D ξ`. -/
private theorem chartValueL_sobolevL_ae (ξ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) (j : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume q 0 j
      ((hD.sobolevL A hDs volume q (SobolevSection.ofContMDiffSection A volume q 1 ξ) :
        SobolevSection A.tangentHom volume q 0) :
          A.tangentHom.sectionChartData.SobolevData volume q 0)
      =ᵐ[volume.restrict (A.tangentHom.sectionChartData.image j)]
        A.tangentHom.coord j (D ξ) :=
  (ae_image_tangentHom_iff A volume j).2
    (IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume q ξ j)

include hD in
omit [T2Space M] in
/-- On the image of chart `i`, the reading of `D ξ` for a section `ξ` read as `φ` in chart `i` is
`∂bar φ + Zᵢ φ`. -/
private theorem coord_tangentHom_eq_of_eqOn {i : Fin A.n} {ξ : Π x, V x}
    (hξ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (T% ξ)) {φ : ℂ → F}
    (hξi : EqOn (A.coord i ξ) φ (A.image i)) {z : ℂ} (hz : z ∈ A.image i) :
    A.tangentHom.coord i (D ξ) z =
      complexAntilinearPartL (fderiv ℝ φ z) + A.chartZeroOrder D i z (φ z) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hev : A.coord i ξ =ᶠ[𝓝 z] φ :=
    Filter.eventuallyEq_of_mem ((A.image i).isOpen.mem_nhds hz) hξi
  refine (A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hξ _).mdifferentiableAt (by simp))).trans ?_
  rw [hev.fderiv_eq, hξi hz]

local notation "Source" => SobolevSection A volume q 1
local notation "OrdinaryForms" => SobolevSection A.tangentHom volume q 0
local notation "Forms" => zeroOneSobolevSections A volume q 0

include hD hDs in
private theorem perturbed_chart_from_smooth_section
    (hr : 2 < r) (hqr : q ≤ r) (α : Coefficient)
    (ξ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume q 0 i
        ((hD.perturbedSobolevL A hDs volume hr hqr α
          (SobolevSection.ofContMDiffSection A volume q 1 ξ) : Forms) : OrdinaryForms)
      =ᵐ[volume.restrict (A.image i : Set ℂ)] fun z ↦ A.tangentHom.coord i (D ξ) z +
        complexAntilinearPartL ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z
          (A.coord i ξ z)) := by
  let u : Source := SobolevSection.ofContMDiffSection A volume q 1 ξ
  let b : OrdinaryForms := hD.sobolevL A hDs volume q u
  let a : OrdinaryForms := perturbationL A volume hr hqr α u
  have hadd := (ae_image_tangentHom_iff A volume i).1 (Lp.coeFn_add
    (A.tangentHom.sectionChartData.chartValueL volume q 0 i b)
    (A.tangentHom.sectionChartData.chartValueL volume q 0 i a))
  filter_upwards [hadd, (ae_image_tangentHom_iff A volume i).1
    (chartValueL_sobolevL_ae A (q := q) hD hDs ξ i),
    chartValueL_perturbationL_ae A volume hr hqr α u i,
    SobolevSection.chartValueL_ofContMDiffSection_ae A volume q 1 ξ i]
    with z hz hbase hpert hξ
  rw [perturbedSobolevL_apply, Submodule.coe_add]
  change A.tangentHom.sectionChartData.chartValueL volume q 0 i
    ((b : _) + (a : _)) z = _
  rw [map_add, hz, Pi.add_apply, hbase, hpert, hξ]
  rfl

include hD hDs in
private theorem perturbed_smooth_mem_aeZeroOff (hr : 2 < r) (hqr : q ≤ r)
    (α : Coefficient) (ξ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) {K : Set M}
    (hξ : closure {x | ξ x ≠ 0} ⊆ K) :
    ((hD.perturbedSobolevL A hDs volume hr hqr α
      (SobolevSection.ofContMDiffSection A volume q 1 ξ) : Forms) : OrdinaryForms) ∈
        SobolevSection.aeZeroOff A.tangentHom volume q 0 K := by
  refine SobolevSection.mem_aeZeroOff.2 (fun j ↦ ?_)
  have hImage : (A.tangentHom.image j : Set ℂ) = A.image j :=
    congrArg (fun U : Opens ℂ ↦ (U : Set ℂ)) (A.image_tangentHom j)
  rw [hImage]
  filter_upwards [perturbed_chart_from_smooth_section A hD hDs hr hqr α ξ j,
    ae_restrict_mem (A.image j).isOpen.measurableSet] with z hz hzj hnot
  have hx : (A.chart j).symm z ∉ closure {x | ξ x ≠ 0} := fun h ↦ hnot (hξ h)
  have hxzero : ξ ((A.chart j).symm z) = 0 :=
    Classical.byContradiction (fun h ↦ hx (subset_closure h))
  rw [hz, A.coord_eq_zero hzj (s := (ξ : ∀ x, V x)) hxzero,
    A.tangentHom.coord_eq_zero ((A.image_tangentHom j).symm ▸ hzj)
      (hD.apply_eq_zero_of_notMem_closure (σ := (ξ : ∀ x, V x)) hx), map_zero, map_zero, zero_add]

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
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  obtain ⟨θ, hθ, hrep⟩ := exists_memLp_forall_eq_setIntegral_of_mem_aeZeroOff
    (q := q') A (by exact_mod_cast hq) ENNReal.coe_ne_top Λ i hQi
  refine ⟨θ, hθ, hrep, fun φ ↦ ?_⟩
  have hQimg : (Q : Set ℂ) ⊆ A.image i := subset_closure.trans hQi
  obtain ⟨ξ, hξ, hξi, hξK⟩ := A.exists_contMDiff_eqOn_coord (i := i) φ.contDiff
    φ.hasCompactSupport (φ.tsupport_subset.trans hQimg)
  let ξ₁ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨ξ, hξ.of_le (by simp)⟩
  let ξW : Source := SobolevSection.ofContMDiffSection A volume q 1 ξ₁
  let w : Forms := hD.perturbedSobolevL A hDs volume hr hqr α ξW
  have hw' := perturbed_chart_from_smooth_section A hD hDs hr hqr α ξ₁
  have hw : (w : OrdinaryForms) ∈
      SobolevSection.aeZeroOff A.tangentHom volume q 0 ((A.chart i).symm '' Q) :=
    perturbed_smooth_mem_aeZeroOff A hD hDs hr hqr α ξ₁
      (hξK.trans (image_mono φ.tsupport_subset))
  have hw0 := hΛ ξW
  rw [hrep w hw] at hw0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set ℂ)) fun z hz ↦ by
    have hzφ : z ∉ tsupport (φ : ℂ → F) := fun h ↦ hz (φ.tsupport_subset h)
    simp [fderiv_of_notMem_tsupport ℝ hzφ, image_eq_zero_of_notMem_tsupport hzφ]]
  refine Eq.trans (integral_congr_ae ?_) hw0
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hQimg (hw' i),
    ae_restrict_mem Q.isOpen.measurableSet] with z hzw hz
  have hzi := hQimg hz
  have hφ : A.coord i ξ₁ z = φ z := hξi hzi
  rw [hzw, coord_tangentHom_eq_of_eqOn A hD (ξ := ξ₁) hξ hξi hzi, hφ]

end CompactTests

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ((2 : ℝ≥0) : ℝ≥0∞).HolderConjugate 2 := by
  simpa using NNReal.HolderConjugate.two_two.coe_ennreal

local notation "Forms" => zeroOneSobolevSections A volume 2 0
local notation "OrdinaryForms" => SobolevSection A.tangentHom volume 2 0
local notation "H" => (ℂ →L[ℝ] F)

private theorem memWkpLoc_two_covector_of_weak
    {R : ℝ≥0∞} (hR : 2 < R) {Q : Opens ℂ} {θ : ℂ → F →L[ℝ] ℝ}
    (hθ : MemLpLoc 2 Q θ) {Z : ℂ → F →L[ℝ] H} (hZ : MemLpLoc R Q Z)
    (hweak : ∀ φ : 𝓓(Q, F), ∫ z, θ z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) +
      Z z (φ z)) 1) = 0) : MemWkpLoc 2 Q 1 θ := by
  let e : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] F :=
    (2 : ℝ) • ContinuousLinearMap.compL ℝ F H F (ContinuousLinearMap.apply ℝ F (1 : ℂ))
  let J : F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hJ : J * J = -1 := by
    ext1 v
    simp [J, smul_smul, Complex.I_mul_I]
  have hexp : R⁻¹ + (2 : ℝ≥0∞)⁻¹ < 1 :=
    lt_of_lt_of_eq (ENNReal.add_lt_add_right (by norm_num) (ENNReal.inv_lt_inv.2 hR))
      ENNReal.inv_two_add_inv_two
  have hS : MemLpLoc R Q (fun z ↦ e (Z z)) := hZ.clm_comp e
  have hweak' (φ : 𝓓(Q, F)) : ∫ z, θ z (fderiv ℝ (φ : ℂ → F) z 1 +
      J (fderiv ℝ (φ : ℂ → F) z I) + e (Z z) (φ z)) = 0 := by
    exact integral_apply_cauchyRiemann_eq_zero_of_integral_eq_zero (hweak φ)
  exact memWkpLoc_one_of_forall_integral_apply_cauchyRiemann_eq_zero_const
    (p := R) (q := 2) (r := 2) hR hJ hS hexp hθ hweak' ENNReal.one_lt_two ENNReal.ofNat_ne_top hR.le

private def antiPostcomp : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] H :=
  ContinuousLinearMap.compL ℝ F H H complexAntilinearPartL

include hD hDs in
private theorem memLpLoc_roughChart
    (α : Coefficient) (i : Fin A.n) {Q : Opens ℂ} (hQimg : (Q : Set ℂ) ⊆ A.image i) :
    MemLpLoc r Q (fun z ↦ A.chartZeroOrder D i z +
      antiPostcomp (F := F) ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z)) := by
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

private def evalTwiceAtOne : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] F :=
  (2 : ℝ) • ContinuousLinearMap.compL ℝ F H F (ContinuousLinearMap.apply ℝ F (1 : ℂ))

/-- Twice the value on `1` of the total zeroth-order coefficient of the rough realization,
with the actual type-(0,1) projection on the rough part. -/
def chartPerturbedZeroOrderAtOne (α : Coefficient) (i : Fin A.n) (z : ℂ) : F →L[ℝ] F :=
  evalTwiceAtOne (A.chartZeroOrder D i z +
    antiPostcomp ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z))

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
/-- The normalized chart coefficient acts by twice the value at `1` of the zeroth-order terms. -/
theorem chartPerturbedZeroOrderAtOne_apply (α : Coefficient) (i : Fin A.n) (z : ℂ) (v : F) :
    chartPerturbedZeroOrderAtOne A (D := D) α i z v =
      (2 : ℝ) • (A.chartZeroOrder D i z v +
        complexAntilinearPartL ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z v)) 1 := by
  unfold chartPerturbedZeroOrderAtOne evalTwiceAtOne antiPostcomp
  rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] in
private theorem pairCoefficient_locallyIntegrable {R : ℝ≥0∞} {Q : Opens ℂ}
    {θ : ℂ → F →L[ℝ] ℝ} (hθ : MemLpLoc 2 Q θ) {S : ℂ → F →L[ℝ] F}
    (hS : MemLpLoc R Q S) (hR : 2 < R) :
    LocallyIntegrableOn (fun z ↦ (θ z).comp (S z)) Q volume := by
  have hpq : R⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ 1 :=
    (lt_of_lt_of_eq (ENNReal.add_lt_add_right (by norm_num) (ENNReal.inv_lt_inv.2 hR))
      ENNReal.inv_two_add_inv_two).le
  let T : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ F F ℝ).flip
  have hT : MemLpLoc R Q (fun z ↦ T (S z)) := by
    exact hS.clm_comp (F := F →L[ℝ] F) (G := (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ) T
  exact hT.locallyIntegrableOn_clm_apply hθ hpq Q.isOpen.isLocallyClosed

include hD hDs in
/-- The true rough Hilbert annihilator solves the exact transpose equation in each compactly
contained native chart. Its two first derivatives are taken in the weak sense. -/
theorem exists_native_hilbert_covector_and_weakAdjoint
    (hr : 2 < r) (α : Coefficient) (Λ : Forms →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.perturbedSobolevL A hDs volume hr (le_of_lt hr) α w) = 0)
    (i : Fin A.n) {Q : Opens ℂ} (hQi : closure (Q : Set ℂ) ⊆ A.image i) :
    ∃ (θ : ℂ → F →L[ℝ] ℝ) (Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ),
      MemLp θ 2 (volume.restrict Q) ∧ HasWeakFDerivOn volume Q θ Dθ ∧ MemLpLoc 2 Q Dθ ∧
      (∀ᵐ z ∂volume.restrict (Q : Set ℂ), -(Dθ z 1) -
        (Dθ z Complex.I).comp (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) +
        (θ z).comp (chartPerturbedZeroOrderAtOne A (D := D) α i z) = 0) ∧
      ∀ w : Forms, (w : OrdinaryForms) ∈
          SobolevSection.aeZeroOff A.tangentHom volume 2 0 ((A.chart i).symm '' Q) →
        Λ w = ∫ z in Q, θ z (A.tangentHom.sectionChartData.chartValueL volume 2 0 i
          (w : OrdinaryForms) z 1) := by
  obtain ⟨θ, hθ, hrep, htest⟩ := exists_memLp_forall_integral_eq_zero_of_rough_annihilator
    (q := 2) (q' := 2) A hD hDs hr (le_of_lt hr) (by norm_num) α Λ hΛ i hQi
  let Zf : ℂ → F →L[ℝ] H := fun z ↦ A.chartZeroOrder D i z +
    antiPostcomp ((HomAtlas).sectionChartData.chartValueL volume r 0 i α z)
  have hZ := memLpLoc_roughChart A hD hDs α i (subset_closure.trans hQi)
  have hS : MemLpLoc r Q (chartPerturbedZeroOrderAtOne A (D := D) α i) := by
    exact hZ.clm_comp (F := F →L[ℝ] H) (G := F →L[ℝ] F) evalTwiceAtOne
  have hr' : (2 : ℝ≥0∞) < r := by exact_mod_cast hr
  have htest' (φ : 𝓓(Q, F)) :
      ∫ z, θ z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) + Zf z (φ z)) 1) = 0 := by
    simpa only [Zf, antiPostcomp, ContinuousLinearMap.compL_apply, add_apply,
      ContinuousLinearMap.comp_apply, ← add_assoc] using htest φ
  have hW := memWkpLoc_two_covector_of_weak hr' hθ.memLpLoc hZ htest'
  obtain ⟨_, Dθ, hDθ, hDθp⟩ := memWkpLoc_succ_iff_of_isOpen.1 hW
  refine ⟨θ, Dθ, hθ, hDθ, hDθp.memLpLoc, ?_, hrep⟩
  exact ae_weakCovectorTranspose_eq_zero (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) hDθ
    (pairCoefficient_locallyIntegrable hθ.memLpLoc hS hr') (fun φ ↦
      integral_apply_cauchyRiemann_eq_zero_of_integral_eq_zero (htest' φ))

end TauCeti
