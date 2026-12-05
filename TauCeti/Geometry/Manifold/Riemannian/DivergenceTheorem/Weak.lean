/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Rademacher
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# Weak integration by parts on Riemannian manifolds

A scalar function on a Riemannian manifold without boundary satisfies the
divergence integration-by-parts formula against a compactly supported `C¹`
vector field when it is locally Lipschitz near the field's support. Taking the
gradient of a compactly supported `C²` function gives Green's first identity,
including the case of distance functions.

The proof applies weak integration by parts to the density-weighted fluxes in a
chart, then sums the identities for a partition of the vector field.

## References

* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture), for the weak
  Green formula and the chartwise integration argument.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions), for the
  Poincaré formalization and its distance comparison context.
-/

public section

noncomputable section

open Bundle FiberBundle Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] :
    IsManifold I (1 + 1) M := by
  rw [one_add_one_eq_two]
  infer_instance

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)

section Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {f : M → ℝ} {X : (x : M) → TangentSpace I x} {α : M}

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Multiplying the flux divergence by the scalar function gives the weighted
coordinate expression for the divergence term in integration by parts. -/
private theorem sum_fderiv_chartFlux_mul_eq (hX : ContMDiff I I.tangent 1 (T% X)) :
    let e := extChartAt I α
    let b := Module.finBasis ℝ E
    let ρ := chartVolumeDensity (I := I) α
    EqOn (fun z ↦ ∑ k, fderiv ℝ (b.chartFlux ρ α X k) z (b k) * f (e.symm z))
      (fun z ↦ ρ (e.symm z) • (f (e.symm z) * divergence I X (e.symm z))) e.target := by
  intro e b ρ z hz
  dsimp only
  rw [← Finset.sum_mul]
  rw [sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence α hz
    ((hX _).mdifferentiableAt one_ne_zero), smul_eq_mul]
  ring

omit [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The sum of the chart fluxes paired with the coordinate derivative gives the weighted
manifold derivative term. -/
private theorem sum_chartFlux_mul_fderiv_eq :
    let e := extChartAt I α
    let b := Module.finBasis ℝ E
    let ρ := chartVolumeDensity (I := I) α
    EqOn (fun z ↦ ∑ k, b.chartFlux ρ α X k z * fderiv ℝ (f ∘ e.symm) z (b k))
      (fun z ↦ ρ (e.symm z) • mvfderiv I f (e.symm z) (X (e.symm z))) e.target := by
  intro e b ρ z hz
  simpa only [I.range_eq_univ, fderivWithin_univ, smul_eq_mul] using
    b.sum_chartFlux_mul_fderivWithin_eq_mul_mvfderiv (X := X) ρ f hz

omit [I.Boundaryless] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Both integrands of the manifold identity are supported in the chart when the vector field
is supported there. -/
private theorem weakIntegrationByParts_support_subset_chart
    (hs : tsupport (α := E) X ⊆ (chartAt H α).source) :
    Function.support (fun x ↦ f x * divergence I X x) ⊆ (chartAt H α).source ∧
      Function.support (fun x ↦ mvfderiv I f x (X x)) ⊆ (chartAt H α).source := by
  refine ⟨support_subset_iff'.2 fun x hx ↦ ?_, support_subset_iff'.2 fun x hx ↦ ?_⟩
  · exact mul_eq_zero_of_right _ (divergence_eq_zero_of_notMem_tsupport I (fun h ↦ hx (hs h)))
  · simp only [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))]
    exact (mvfderiv I f x).map_zero

/-- Weak integration by parts for a compactly supported `C¹` vector field whose topological
support lies in an open region of a chart where the scalar function is locally Lipschitz. -/
theorem integral_mul_divergence_of_tsupport_subset_chart {U : Set M} (hU : IsOpen U)
    (hf : LocallyLipschitzOn ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U)
      (f ∘ (extChartAt I α).symm))
    (hX : ContMDiff I I.tangent 1 (T% X)) (hK : HasCompactSupport (β := E) X)
    (hKs : tsupport (α := E) X ⊆ (chartAt H α).source ∩ U) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (X x)) (riemannianVolume I M) ∧
      ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  let e := extChartAt I α
  let b := Module.finBasis ℝ E
  let W := b.chartFlux (chartVolumeDensity (I := I) α) α X
  let Ω : Opens E := ⟨e.target ∩ e.symm ⁻¹' U,
    (continuousOn_extChartAt_symm α).isOpen_inter_preimage (isOpen_extChartAt_target α) hU⟩
  let F := f ∘ e.symm
  let L := fun x ↦ f x * divergence I X x
  let R := fun x ↦ mvfderiv I f x (X x)
  -- Apply weak integration by parts to each compactly supported coordinate flux.
  have hweak : HasWeakFDerivOn b.addHaar Ω F (fderiv ℝ F) :=
    hf.hasWeakFDerivOn_fderiv
  have hs := hKs.trans inter_subset_left
  have hsub : tsupport (α := E) X ⊆ e.source ∩ U := by
    simpa only [e, extChartAt_source] using hKs
  have himage : e '' tsupport (α := E) X ⊆ Ω := by
    have himage_eq : e '' (e.source ∩ U) = (Ω : Set E) := e.image_source_inter_eq' U
    rw [← himage_eq]
    exact Set.image_mono hsub
  have hρ : ContMDiffOn I 𝓘(ℝ) 1 (chartVolumeDensity (I := I) α) (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
  have hflux k := b.contDiffOn_hasCompactSupport_chartFlux hρ hX.contMDiffOn hK hs k
  have hφ k : ContDiff ℝ 1 (W k) := contDiffOn_univ.1 (I.range_eq_univ ▸ (hflux k).1)
  have hφs k : tsupport (W k) ⊆ Ω := (hflux k).2.2.trans himage
  -- Sum the signed identities and identify the two weighted coordinate integrands.
  have hpair_sum := integral_finsetSum_eq_neg_of_integral_eq_neg
    (μ := b.addHaar.restrict e.target) (s := Finset.univ)
    (L := fun k z ↦ fderiv ℝ (W k) z (b k) * F z)
    (R := fun k z ↦ W k z * fderiv ℝ F z (b k)) fun k _ ↦ by
      have hk := hweak.hasWeakLineDerivOn (b k)
      have hc : HasCompactSupport (W k) := (hflux k).2.1
      have hs' := (hφs k).trans (inter_subset_left : (Ω : Set E) ⊆ e.target)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [smul_eq_mul, IntegrableOn] using
          (hk.integrable_fderiv_smul (hφ k) hc (hφs k)).integrableOn (s := e.target)
      · simpa only [smul_eq_mul, IntegrableOn] using
          (hk.integrable_smul (hφ k).continuous hc (hφs k)).integrableOn (s := e.target)
      · have hderiv_zero (z : E) (hz : z ∉ e.target) :
            fderiv ℝ (W k) z (b k) * F z = 0 := by
          rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hs' h)), zero_apply, zero_mul]
        have hflux_zero (z : E) (hz : z ∉ e.target) :
            W k z * fderiv ℝ F z (b k) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs' h)), zero_mul]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_zero,
          setIntegral_eq_integral_of_forall_compl_eq_zero hflux_zero]
        simpa only [smul_eq_mul] using
          hk.integral_fderiv_smul_eq_neg_integral_smul (hφ k) hc (hφs k)
  have hLcoord : EqOn (fun z ↦ ∑ k, fderiv ℝ (W k) z (b k) * F z)
      (fun z ↦ chartVolumeDensity (I := I) α (e.symm z) • L (e.symm z)) e.target :=
    sum_fderiv_chartFlux_mul_eq hX
  have hRcoord : EqOn (fun z ↦ ∑ k, W k z * fderiv ℝ F z (b k))
      (fun z ↦ chartVolumeDensity (I := I) α (e.symm z) • R (e.symm z)) e.target :=
    sum_chartFlux_mul_fderiv_eq
  -- Transport the integrals from coordinates back to Riemannian volume.
  obtain ⟨hLs, hRs⟩ := weakIntegrationByParts_support_subset_chart (I := I) (f := f) hs
  have ht := (isOpen_extChartAt_target (I := I) α).measurableSet
  refine ⟨(integrable_riemannianVolume_iff_of_support_subset hLs).2 <|
    (integrableOn_congr_fun hLcoord ht).1 hpair_sum.1,
    (integrable_riemannianVolume_iff_of_support_subset hRs).2 <|
      (integrableOn_congr_fun hRcoord ht).1 hpair_sum.2.1, ?_⟩
  rw [integral_riemannianVolume_eq_setIntegral_of_support_subset hLs,
    integral_riemannianVolume_eq_setIntegral_of_support_subset hRs,
    ← setIntegral_congr_fun ht hLcoord, ← setIntegral_congr_fun ht hRcoord]
  exact hpair_sum.2.2

variable [T2Space M]

/-- Integration by parts for a compactly supported `C¹` field, when the scalar function is
locally Lipschitz in charts on an open neighborhood of the field's topological support. -/
theorem integral_mul_divergence_of_locallyLipschitzOn_chart_of_tsupport_subset {U : Set M}
    (hU : IsOpen U) (hXs : tsupport (α := E) X ⊆ U)
    (hf : ∀ α : M, LocallyLipschitzOn ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U)
      (f ∘ (extChartAt I α).symm))
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (X x)) (riemannianVolume I M) ∧
      ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  obtain ⟨ι, _, c, Y, hY, hK, hsub, hsum⟩ :=
    hXc.exists_subordinate_vectorField_sum I hX (U := fun x ↦ (chartAt H x).source ∩ U)
      fun x hx ↦ Filter.inter_mem (chart_source_mem_nhds H x) (hU.mem_nhds (hXs hx))
  have hloc i := integral_mul_divergence_of_tsupport_subset_chart hU
    (hf (c i)) (hY i) (hK i) (hsub i)
  have hL (x : M) : f x * divergence I X x = ∑ i, f x * divergence I (Y i) x := by
    rw [← Finset.mul_sum, ← divergence_finsetSum I Finset.univ Y x
      fun i _ ↦ (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (fun Z ↦ f x * divergence I Z x) (funext hsum)
  have hR (x : M) : mvfderiv I f x (X x) = ∑ i, mvfderiv I f x (Y i x) := by
    rw [← map_sum, ← hsum]
  simp_rw [hL, hR]
  exact integral_finsetSum_eq_neg_of_integral_eq_neg fun i _ ↦ hloc i

/-- Integration by parts for a scalar function locally Lipschitz in charts and a
compactly supported `C¹` vector field. Both integrands are integrable. -/
theorem integral_mul_divergence_of_locallyLipschitzOn_chart
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (X x)) (riemannianVolume I M) ∧
      ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M :=
  integral_mul_divergence_of_locallyLipschitzOn_chart_of_tsupport_subset
    isOpen_univ (subset_univ _) (by simpa only [preimage_univ, inter_univ] using hf) hX hXc

/-- Weak Green's first identity when the scalar function is locally Lipschitz in charts on an
open neighborhood of the compactly supported `C²` test function's topological support. -/
theorem integral_mul_laplaceBeltrami_of_locallyLipschitzOn_chart_of_tsupport_subset
    {U : Set M} {φ : M → ℝ} (hU : IsOpen U) (hφs : tsupport φ ⊆ U)
    (hf : ∀ α : M, LocallyLipschitzOn ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U)
      (f ∘ (extChartAt I α).symm))
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ f x * laplaceBeltrami I φ x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (mgradient I φ x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I φ x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (mgradient I φ x) ∂riemannianVolume I M := by
  simp only [laplaceBeltrami_def]
  exact integral_mul_divergence_of_locallyLipschitzOn_chart_of_tsupport_subset hU
    ((tsupport_mgradient_subset I).trans hφs) hf
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))
    (hφc.mgradient I)

/-- Weak Green's first identity for a scalar function locally Lipschitz in charts
and a compactly supported `C²` test function. -/
theorem integral_mul_laplaceBeltrami_of_locallyLipschitzOn_chart {φ : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ f x * laplaceBeltrami I φ x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (mgradient I φ x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I φ x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (mgradient I φ x) ∂riemannianVolume I M :=
  integral_mul_laplaceBeltrami_of_locallyLipschitzOn_chart_of_tsupport_subset
    isOpen_univ (subset_univ _) (by simpa only [preimage_univ, inter_univ] using hf) hφ hφc

end Chartwise

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [PseudoEMetricSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Integration by parts for a compactly supported `C¹` field, when the scalar function is
intrinsically locally Lipschitz on an open neighborhood of the field's topological support. -/
theorem integral_mul_divergence_of_locallyLipschitzOn_of_tsupport_subset {f : M → ℝ}
    {X : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hXs : tsupport (α := E) X ⊆ U) (hf : LocallyLipschitzOn U f)
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (X x)) (riemannianVolume I M) ∧
      ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M := by
  refine integral_mul_divergence_of_locallyLipschitzOn_chart_of_tsupport_subset hU hXs
    (fun α ↦ ?_) hX hXc
  simpa only [(isOpen_extChartAt_target α).interior_eq] using
    hf.comp_extChartAt_symm (I := I) hU α

/-- Integration by parts for an intrinsically locally Lipschitz scalar function
and a compactly supported `C¹` vector field. -/
theorem integral_mul_divergence_of_locallyLipschitz {f : M → ℝ} (hf : LocallyLipschitz f)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    Integrable (fun x ↦ f x * divergence I X x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (X x)) (riemannianVolume I M) ∧
      ∫ x, f x * divergence I X x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (X x) ∂riemannianVolume I M :=
  integral_mul_divergence_of_locallyLipschitzOn_of_tsupport_subset
    isOpen_univ (subset_univ _) hf.locallyLipschitzOn hX hXc

/-- Weak Green's first identity when the scalar function is intrinsically locally Lipschitz
on an open neighborhood of the compactly supported `C²` test function's topological support. -/
theorem integral_mul_laplaceBeltrami_of_locallyLipschitzOn_of_tsupport_subset
    {f φ : M → ℝ} {U : Set M} (hU : IsOpen U) (hφs : tsupport φ ⊆ U)
    (hf : LocallyLipschitzOn U f) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ f x * laplaceBeltrami I φ x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (mgradient I φ x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I φ x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (mgradient I φ x) ∂riemannianVolume I M := by
  simp only [laplaceBeltrami_def]
  exact integral_mul_divergence_of_locallyLipschitzOn_of_tsupport_subset hU
    ((tsupport_mgradient_subset I).trans hφs) hf
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (hφc.mgradient I)

/-- Weak Green's first identity for an intrinsically locally Lipschitz function
and a compactly supported `C²` test function. -/
theorem integral_mul_laplaceBeltrami_of_locallyLipschitz {f φ : M → ℝ}
    (hf : LocallyLipschitz f) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ f x * laplaceBeltrami I φ x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I f x (mgradient I φ x)) (riemannianVolume I M) ∧
      ∫ x, f x * laplaceBeltrami I φ x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (mgradient I φ x) ∂riemannianVolume I M :=
  integral_mul_laplaceBeltrami_of_locallyLipschitzOn_of_tsupport_subset
    isOpen_univ (subset_univ _) hf.locallyLipschitzOn hφ hφc

end Intrinsic

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [PseudoMetricSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The distance to `p` satisfies Green's first identity against any compactly supported `C²`
test function. The integral uses `mvfderiv`, which agrees almost everywhere with the classical
differential and vanishes at points of nondifferentiability. -/
theorem integral_dist_mul_laplaceBeltrami (p : M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ dist p x * laplaceBeltrami I φ x) (riemannianVolume I M) ∧
      Integrable (fun x ↦ mvfderiv I (dist p) x (mgradient I φ x)) (riemannianVolume I M) ∧
      ∫ x, dist p x * laplaceBeltrami I φ x ∂riemannianVolume I M =
        -∫ x, mvfderiv I (dist p) x (mgradient I φ x) ∂riemannianVolume I M := by
  exact integral_mul_laplaceBeltrami_of_locallyLipschitz
    (LipschitzWith.dist_right p).locallyLipschitz hφ hφc

end Distance

end TauCeti.Manifold
