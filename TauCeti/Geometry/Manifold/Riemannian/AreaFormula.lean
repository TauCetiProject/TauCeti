/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.FrozenChart
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# The Riemannian area formula

The Riemannian Jacobian integrates to the normalized Hausdorff integral of the fiber
cardinality. Locally one compares both the Riemannian distance and the Jacobian to their
Euclidean counterparts using the tangent norm at the chart center.
-/

public section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Bundle ENNReal Manifold NNReal Topology

namespace TauCeti

private noncomputable def areaMultiplicity {X Y : Type*} (f : X → Y) (s : Set X) (y : Y) : ℝ≥0∞ :=
  ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)

private theorem support_areaMultiplicity {X Y : Type*} (f : X → Y) (s : Set X) :
    Function.support (areaMultiplicity f s) ⊆ f '' s := by
  intro y hy
  by_contra hn
  have he : s ∩ f ⁻¹' {y} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxy⟩
    exact hn ⟨x, hx, hxy⟩
  exact hy (by simp [areaMultiplicity, he])

private theorem areaMultiplicity_chart_comparison {X Y Z : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Y} {g : X → Z} {j : Y → Z} {i : Z → Y} {s : Set X} {U : Set Y}
    {r : ℝ≥0} (hU : MeasurableSet U)
    (hj : LipschitzOnWith r j U) (hi : LipschitzOnWith r i (j '' U))
    (hij : LeftInvOn i j U) (hfs : MapsTo f s U) (hg : EqOn g (j ∘ f) s) (d : ℕ)
    (hameas : AEMeasurable (areaMultiplicity g s) μHE[d]) :
    AEMeasurable (areaMultiplicity f s) μHE[d] ∧
    (∫⁻ y, areaMultiplicity f s y ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ z, areaMultiplicity g s z ∂μHE[d]) ∧
    (∫⁻ z, areaMultiplicity g s z ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ y, areaMultiplicity f s y ∂μHE[d]) := by
  let μ : Measure Y := μHE[d].restrict U
  let ν : Measure Z := μHE[d].restrict (j '' U)
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  have hμ : μ.map j ≤ k • ν :=
    hi.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn hij hU hj.continuousOn d
  have hν : ν ≤ k • μ.map j := hj.restrict_euclideanHausdorffMeasure_image_le_smul_map hU d
  have ha : AEMeasurable (areaMultiplicity g s) (μ.map j) :=
    hameas.mono_ac ((Measure.absolutelyContinuous_of_le hμ).trans
      (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous))
  have hcomp (y : Y) (hy : y ∈ U) :
      areaMultiplicity g s (j y) = areaMultiplicity f s y := by
    have hset : s ∩ g ⁻¹' {j y} = s ∩ f ⁻¹' {y} := by
      ext x
      refine and_congr_right fun hx ↦ ?_
      simp only [mem_preimage, mem_singleton_iff, hg hx, Function.comp_apply]
      exact hij.injOn.eq_iff (hfs hx) hy
    unfold areaMultiplicity
    rw [hset]
  have hae : (areaMultiplicity g s) ∘ j =ᵐ[μ] areaMultiplicity f s :=
    (ae_restrict_mem hU).mono hcomp
  have hmapmeas : AEMeasurable j μ := hj.continuousOn.aemeasurable hU
  have hameasμ := (ha.comp_aemeasurable hmapmeas).congr hae
  have hsupport : Function.support (areaMultiplicity f s) ⊆ U :=
    (support_areaMultiplicity f s).trans hfs.image_subset
  have hgSupport : Function.support (areaMultiplicity g s) ⊆ j '' U :=
    (support_areaMultiplicity g s).trans (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, hfs hx, (hg hx).symm⟩)
  have hameas' : AEMeasurable (areaMultiplicity f s) μHE[d] := by
    have hp := (aemeasurable_indicator_iff hU).mpr hameasμ
    rwa [indicator_eq_self.2 hsupport] at hp
  have hIntegral : ∫⁻ y, areaMultiplicity f s y ∂μ = ∫⁻ z, areaMultiplicity g s z ∂μ.map j := by
    rw [lintegral_map' ha hmapmeas]
    exact lintegral_congr_ae hae.symm
  refine ⟨hameas', ?_, ?_⟩ <;>
    rw [← setLIntegral_eq_of_support_subset hsupport,
      ← setLIntegral_eq_of_support_subset hgSupport]
  · rw [hIntegral]
    simpa only [lintegral_smul_measure, smul_eq_mul] using
      (lintegral_mono' (f := areaMultiplicity g s) hμ le_rfl)
  · rw [hIntegral]
    simpa only [lintegral_smul_measure, smul_eq_mul] using
      (lintegral_mono' (f := areaMultiplicity g s) hν le_rfl)

variable {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- On a sufficiently small coordinate neighborhood, the Hausdorff integral of each
fiber cardinality and the integral of the Riemannian Jacobian compare with constants
arbitrarily close to one. -/
theorem exists_open_riemannian_area_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) (p : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ (f : F → M) (O s : Set F) (K : ℝ≥0),
      IsOpen O → MeasurableSet s → s ⊆ O → MapsTo f O U → LipschitzOnWith K f O →
      let d := Module.finrank ℝ F
      let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
      let N := fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)
      AEMeasurable N μHE[d] ∧
      (∫⁻ y, N y ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ x in s, J x) ∧
      (∫⁻ x in s, J x) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ y, N y ∂μHE[d]) := by
  let T := trivializationAt E (TangentSpace I) p
  have hpT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let A := (T.continuousLinearEquivAt ℝ p hpT).symm
  let j : M → TangentSpace I p := A ∘ extChartAt I p
  let i : TangentSpace I p → M := (extChartAt I p).symm ∘ A.symm
  have hAeq : A.toContinuousLinearMap = T.symmL ℝ p :=
    Trivialization.symm_continuousLinearEquivAt_eq' T hpT
  obtain ⟨U₁, hU₁, hp₁, h₁⟩ :=
    Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace (I := I) p hr
  obtain ⟨U₂, hU₂, hp₂, h₂⟩ :=
    Manifold.exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) p hr
  obtain ⟨U₃, hU₃, hp₃, h₃⟩ :=
    exists_open_riemannianJacobian_le_mul_normDet_extChartAt_tangentSpace
      (I := I) b p (show 1 < (r : ℝ) from hr)
  let U := U₁ ∩ U₂ ∩ U₃ ∩ (extChartAt I p).source
  have hU : IsOpen U := ((hU₁.inter hU₂).inter hU₃).inter (isOpen_extChartAt_source p)
  have hpU : p ∈ U := ⟨⟨⟨hp₁, hp₂⟩, hp₃⟩, by simp⟩
  have hj : LipschitzOnWith r j U := by
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₁.mono (show U ⊆ U₁ from fun _ h ↦ h.1.1.1)
  have hij : LeftInvOn i j U := by
    intro y hy
    simp only [i, j, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I p).left_inv hy.2
  have hi : LipschitzOnWith r i (j '' U) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hij hy, hij hz]
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₂ y hy.1.1.2 z hz.1.1.2
  refine ⟨U, hU, hpU, fun f O s K hO hs hsO hfU hf ↦ ?_⟩
  let d := Module.finrank ℝ F
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
  let _ : MeasurableSpace (TangentSpace I p) := borel _
  let _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hL := hj.comp hf hfU
  obtain ⟨g, hg, hfg⟩ := hL.extend_finite_dimension
  have hDiff (x : F) (hx : x ∈ O) :
      fderiv ℝ g x = fderiv ℝ (j ∘ f) x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.2
      ⟨O, hO.mem_nhds hx, hfg.symm⟩)
  let Jg := fun x ↦ ENNReal.ofReal (fderiv ℝ g x).toLinearMap.normDet
  have hArea : (∫⁻ x in s, Jg x) = ∫⁻ y, areaMultiplicity g s y ∂μHE[d] :=
    hg.lintegral_normDet_fderiv_eq_lintegral_encard hs.nullMeasurableSet
  have hmultiplicity : AEMeasurable (areaMultiplicity g s) μHE[d] := by
    -- The multiplicity is the extended cardinality of the restricted fiber.
    change AEMeasurable (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) μHE[d]
    simpa only [d, ENNReal.tsum_set_one] using
      hg.aemeasurable_tsum_fiber hs.nullMeasurableSet (g := fun _ ↦ 1) measurable_const
  obtain ⟨hameas, hN₁, hN₂⟩ := areaMultiplicity_chart_comparison hU.measurableSet
    hj hi hij (hfU.mono hsO subset_rfl) (hfg.symm.mono hsO) d hmultiplicity
  have hJpoint (x : F) (hx : x ∈ s) : J x ≤ k * Jg x ∧ Jg x ≤ k * J x := by
    have hfc := (hf.continuousOn x (hsO hx)).continuousAt (hO.mem_nhds (hsO hx))
    obtain ⟨h₄, h₅⟩ := h₃ f x hfc (hfU (hsO hx)).1.2
    have hE : ENNReal.ofReal ((r : ℝ) ^ Module.finrank ℝ F) = k := by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    have hdeq : fderiv ℝ (j ∘ f) x =
        fderiv ℝ (T.symmL ℝ p ∘ extChartAt I p ∘ f) x := by
      simp only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, Function.comp_def]
    have hh : ENNReal.ofReal (fderiv ℝ (T.symmL ℝ p ∘ extChartAt I p ∘ f) x).toLinearMap.normDet =
        Jg x := by rw [← hdeq, ← hDiff x (hsO hx)]
    constructor
    · simpa only [J, T, ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _), hE, hh] using
        ENNReal.ofReal_le_ofReal h₄
    · simpa only [J, T, ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _), hE, hh] using
        ENNReal.ofReal_le_ofReal h₅
  have hJ₁ : (∫⁻ x in s, J x) ≤ k * ∫⁻ x in s, Jg x := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact setLIntegral_mono' hs fun x hx ↦ (hJpoint x hx).1
  have hJ₂ : (∫⁻ x in s, Jg x) ≤ k * ∫⁻ x in s, J x := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact setLIntegral_mono' hs fun x hx ↦ (hJpoint x hx).2
  change AEMeasurable (areaMultiplicity f s) μHE[d] ∧
    (∫⁻ y, areaMultiplicity f s y ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ x in s, J x) ∧
    (∫⁻ x in s, J x) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ y, areaMultiplicity f s y ∂μHE[d])
  rw [pow_add, mul_assoc, mul_assoc]
  refine ⟨hameas, hN₁.trans ?_, hJ₁.trans ?_⟩
  · rw [← hArea]
    exact mul_le_mul' le_rfl hJ₂
  · rw [hArea]
    exact mul_le_mul' le_rfl hN₂

/-- **Riemannian area formula with multiplicity.** A locally Lipschitz map on an open subset
of a finite-dimensional inner product space has a Riemannian Jacobian integral on every Borel
subset of its domain. That integral equals the normalized Hausdorff integral of the extended
cardinalities of the corresponding fibers, in the dimension of the source. -/
theorem riemannian_area_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s) (hsO : s ⊆ O) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  classical
  let d := Module.finrank ℝ F
  let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)
  let ν : Measure M := μHE[d]
  change (∫⁻ x in s, J x) = ∫⁻ y, areaMultiplicity f s y ∂ν
  have happrox (r : ℝ≥0) (hr : 1 < r) :
      let k := (r : ℝ≥0∞) ^ (d + d)
      (∫⁻ y, areaMultiplicity f s y ∂ν) ≤ k * (∫⁻ x in s, J x) ∧
      (∫⁻ x in s, J x) ≤ k * (∫⁻ y, areaMultiplicity f s y ∂ν) := by
    intro k
    have hpatch (x : F) (hx : x ∈ s) : ∃ P : Set F, IsOpen P ∧ x ∈ P ∧
        ∀ t ⊆ P, MeasurableSet t →
          AEMeasurable (areaMultiplicity f t) ν ∧
          (∫⁻ y, areaMultiplicity f t y ∂ν) ≤ k * (∫⁻ z in t, J z) ∧
          (∫⁻ z in t, J z) ≤ k * (∫⁻ y, areaMultiplicity f t y ∂ν) := by
      obtain ⟨U, hU, hxU, hchart⟩ := exists_open_riemannian_area_comparison
        (I := I) b (f x) hr
      obtain ⟨K, W, hW, hK⟩ := hf (hsO hx)
      have hOmem : O ∈ 𝓝 x := hO.mem_nhds (hsO hx)
      rw [nhdsWithin_eq_nhds.mpr hOmem] at hW
      have hfc := (hf.continuousOn x (hsO hx)).continuousAt hOmem
      obtain ⟨P, hP, hPopen, hxP⟩ :=
        mem_nhds_iff.1 (inter_mem hW (hfc (hU.mem_nhds hxU)))
      exact ⟨P, hPopen, hxP, fun t htP ht ↦
        hchart f P t K hPopen ht htP (fun _ h ↦ (hP h).2) (hK.mono (fun _ h ↦ (hP h).1))⟩
    choose P hPopen hxP hP using hpatch
    obtain ⟨S, hSc, hCover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
      P (fun x hx ↦ (hPopen x hx).mem_nhds (hxP x hx))
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have hse : s = ∅ := by simpa using hCover
      simp only [hse, empty_inter, areaMultiplicity, encard_empty, ENat.toENNReal_zero,
        lintegral_zero, Measure.restrict_empty, lintegral_zero_measure, mul_zero, le_refl, and_self]
    obtain ⟨p, rfl⟩ := hSc.exists_eq_range hS
    let C : ℕ → Set F := fun n ↦ s ∩ P (p n) (p n).property
    let D := disjointed C
    have hDcover : ⋃ n, D n = s := by
      rw [iUnion_disjointed, ← inter_iUnion]
      refine inter_eq_self_of_subset_left ?_
      simpa only [mem_range, iUnion_exists, iUnion_iUnion_eq'] using hCover
    have hDmeas (n : ℕ) : MeasurableSet (D n) :=
      MeasurableSet.disjointed (fun m ↦ hs.inter (hPopen (p m) (p m).property).measurableSet) n
    have hDpair : Pairwise (Disjoint on D) := disjoint_disjointed C
    have hEach (n : ℕ) :=
      hP (p n) (p n).property (D n) ((disjointed_subset C n).trans inter_subset_right) (hDmeas n)
    have hNsum (y : M) : areaMultiplicity f s y = ∑' n, areaMultiplicity f (D n) y := by
      have hsets : s ∩ f ⁻¹' {y} = ⋃ n, D n ∩ f ⁻¹' {y} := by
        rw [← iUnion_inter, hDcover]
      unfold areaMultiplicity
      simp only [← ENNReal.tsum_set_one, hsets]
      exact _root_.tsum_iUnion (f := fun _ : F ↦ (1 : ℝ≥0∞))
        (fun _ _ _ _ h ↦ (hDpair h).mono inter_subset_left inter_subset_left)
    simp_rw [hNsum]
    rw [lintegral_tsum (fun n ↦ (hEach n).1), ← hDcover, lintegral_iUnion hDmeas hDpair]
    simp_rw [← ENNReal.tsum_mul_left]
    exact ⟨tsum_le_tsum fun n ↦ (hEach n).2.1,
      tsum_le_tsum fun n ↦ (hEach n).2.2⟩
  have hlimit {a b : ℝ≥0∞} (h : ∀ r : ℝ≥0, 1 < r → a ≤ (r : ℝ≥0∞) ^ (d + d) * b) :
      a ≤ b := by
    rcases eq_or_ne b ⊤ with rfl | hb
    · exact le_top
    have hpow : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) ^ (d + d)) (𝓝[>] 1) (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.coe_pow, ENNReal.coe_one, one_pow] using
        ((ENNReal.continuous_coe.comp (continuous_pow (d + d))).tendsto
          (1 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) ^ (d + d) * b) (𝓝[>] 1) (𝓝 b) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hb)
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)
  exact le_antisymm (hlimit fun r hr ↦ (happrox r hr).2) (hlimit fun r hr ↦ (happrox r hr).1)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Rademacher's theorem in manifold coordinates, restricted to an open Lipschitz domain. -/
theorem ae_mdifferentiableAt_of_locallyLipschitzOn {f : F → M} {O : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) :
    ∀ᵐ x ∂volume.restrict O, MDifferentiableAt 𝓘(ℝ, F) I f x := by
  classical
  have hpatch (x : F) (hx : x ∈ O) :
      ∃ U : Set F, x ∈ U ∧ IsOpen U ∧
        ∀ᵐ y ∂volume.restrict U, MDifferentiableAt 𝓘(ℝ, F) I f y := by
    let p := f x
    let W := extChartAt I p
    obtain ⟨V, hV, hpV, hVlip⟩ :=
      Manifold.exists_open_enorm_apply_extChartAt_sub_le (I := I) (F := E) p one_lt_two
    let L := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
    have hchartLip : LipschitzOnWith (2 * ‖L‖₊) W V := by
      intro y hy z hz
      rw [edist_comm, eDist_eq_eNorm_sub]
      have h := hVlip y hy z hz L
      have hL (v : E) : L v = v :=
        Manifold.continuousLinearMapAt_trivializationAt_self (I := I) p v
      rw [hL] at h
      simpa only [W, ← ofReal_norm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_ofNat] using h
    obtain ⟨K, S, hS, hK⟩ := hf hx
    rw [nhdsWithin_eq_nhds.mpr (hO.mem_nhds hx)] at hS
    have hcont := (hf.continuousOn x hx).continuousAt (hO.mem_nhds hx)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.1 (inter_mem hS
      (hcont ((hV.inter (isOpen_extChartAt_source (I := I) p)).mem_nhds ⟨hpV, by simp [p]⟩)))
    have hWU : MapsTo f U V := fun _ hy ↦ (hUsub hy).2.1
    have hWs (y : F) (hy : y ∈ U) : f y ∈ (chartAt H p).source := by
      rw [← extChartAt_source I]
      exact (hUsub hy).2.2
    have hL := hchartLip.comp (hK.mono (fun _ h ↦ (hUsub h).1)) hWU
    obtain ⟨g, hg, heq⟩ := hL.extend_finite_dimension
    refine ⟨U, hxU, hUopen, ?_⟩
    filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume)),
      ae_restrict_mem hUopen.measurableSet] with y hyd hyU
    have hd : DifferentiableAt ℝ (W ∘ f) y :=
      hyd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.2
        ⟨U, hUopen.mem_nhds hyU, heq⟩)
    exact (mdifferentiableAt_iff_target_of_mem_source (hWs y hyU)).2
      ⟨(hK.continuousOn y (hUsub hyU).1).continuousAt
        (mem_of_superset (hUopen.mem_nhds hyU) fun _ h ↦ (hUsub h).1), hd.mdifferentiableAt⟩
  choose U hxU hU hdiff using hpatch
  obtain ⟨S, hS, hcover⟩ := (HereditarilyLindelofSpace.isLindelof O).elim_nhds_subcover'
    U (fun x hx ↦ (hU x hx).mem_nhds (hxU x hx))
  let _ : Countable S := hS.to_subtype
  have hsub : O ⊆ ⋃ i : S, U i.val i.val.property := by
    simpa only [biUnion_eq_iUnion] using hcover
  apply ae_mono (Measure.restrict_mono hsub le_rfl)
  exact (ae_restrict_iUnion_iff _ _).2 fun i ↦ hdiff i.val i.val.property

/-- The Riemannian area formula also holds on a closed convex carrier. Its boundary
has volume zero and a Lipschitz map sends that boundary to a Hausdorff-null set. -/
theorem riemannian_area_formula_of_convex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : Convex ℝ s) (hclosed : IsClosed s) (hf : LipschitzOnWith K f s) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  have hnull : volume (s \ interior s) = 0 := by
    simpa only [frontier, hclosed.closure_eq] using hs.addHaar_frontier volume
  have heq : s =ᵐ[volume] interior s := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact hnull
    · rw [sdiff_eq_empty.mpr interior_subset, measure_empty]
  have himg : μHE[Module.finrank ℝ F] (f '' (s \ interior s)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hnull, mul_zero] using
      (hf.mono (show s \ interior s ⊆ s from sdiff_subset)).euclideanHausdorffMeasure_image_le
        (Module.finrank ℝ F)
  have hloc : LocallyLipschitzOn (interior s) f :=
    fun {_} _ ↦ ⟨K, interior s, self_mem_nhdsWithin, hf.mono interior_subset⟩
  rw [setLIntegral_congr heq, riemannian_area_formula (I := I) b isOpen_interior
    hloc isOpen_interior.measurableSet subset_rfl]
  apply lintegral_congr_ae
  have ha : ∀ᵐ y ∂μHE[Module.finrank ℝ F], y ∉ f '' (s \ interior s) :=
    ae_iff.mpr (by
      simp only [not_not]
      exact himg)
  filter_upwards [ha] with y hy
  have hset : interior s ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
    apply Subset.antisymm (inter_subset_inter_left _ interior_subset)
    intro x hx
    refine ⟨?_, hx.2⟩
    by_contra hn
    exact hy ⟨x, ⟨hx.1, hn⟩, hx.2⟩
  rw [hset]

end TauCeti
