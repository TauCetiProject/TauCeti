/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.BundleTest.Forms
public import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
public import TauCeti.Geometry.Manifold.Measure.Chart
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.HodgeDecomposition
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartCutoffs
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Elliptic regularity of `L²` harmonic forms

Let `M` be an oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth
metric, of dimension `m = k + 2 + l`. The `L²` harmonic space `ℋᵏ⁺¹`
(`TauCeti.L2Form.harmonicSpace`) consists of the square-integrable `(k + 1)`-forms that are weakly
closed and weakly coclosed. This file proves **Weyl's lemma** for them, in the form of local
Sobolev regularity of every order: such a form is `H^s` near every point, for every real `s`.

An `L²` `k`-form `u` acts on the test forms, the compactly supported smooth `k`-forms
(`TauCeti.BundleTest` of the bundle of `k`-forms, read as forms by
`TauCeti.BundleTest.toCompactlySupportedForms`), through the metric:

`β ↦ ⟪u, β⟫ = ∫ ⟨u x, β x⟩ d(vol_g)` (`TauCeti.L2Form.testPairing`).

This is a continuous functional for the test topology. In a smooth chart `c`, in which the
Riemannian volume reads as `w(y) dy`, the pairing with a test form extended through `c` and a
frame `t` is `∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ φ(y)⟫ dy`
(`TauCeti.L2Form.testPairing_chartTestCLM`). Since `u` is square integrable, this integrand is
locally integrable on the chart target, so on the tests supported in a fixed compact set the
pairing is a finite sum, over chart cutoffs, of integrals of chart localizations against locally
integrable functions, each continuous.

If `u` lies in `ℋᵏ⁺¹`, it is orthogonal to the Hodge Laplacians `Δ β = d d* β + d* d β` of all
compactly supported smooth forms (`TauCeti.L2Form.inner_toL2Form_hodgeLaplacian_eq_zero`), so the
transpose of the Hodge Laplacian annihilates the functional `testPairing u`
(`TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing_eq_zero`). The Hodge
Laplacian is of Laplace type, hence elliptic, and interior elliptic regularity for elliptic
differential operators between bundles
(`TauCeti.IsSectionEllipticAt.isLocallySobolevAt_of_localOperatorDualCLM`) gains two orders:
`testPairing u` is `H^(s + 2)` wherever `0` is `H^s`, that is everywhere
(`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_mem_harmonicSpace`).

## Main definitions

* `TauCeti.L2Form.testPairing`: the functional `β ↦ ⟪u, β⟫` on test forms of an `L²` form `u`.

## Main results

* `TauCeti.L2Form.testPairing_apply`, `TauCeti.L2Form.testPairing_eq_inner`: its values.
* `TauCeti.L2Form.testPairing_add`, `TauCeti.L2Form.testPairing_smul`: it is linear in the form.
* `TauCeti.L2Form.testPairing_injective`: an `L²` form is determined by its pairing with test
  forms.
* `TauCeti.L2Form.testPairing_chartTestCLM`: its values on tests extended through a chart.
* `TauCeti.L2Form.localOperatorDualCLM_hodgeLaplacianSection_testPairing_eq_zero`: an `L²`
  harmonic form is a distributional solution of `Δ u = 0`.
* `TauCeti.L2Form.isLocallySobolevAt_testPairing_of_mem_harmonicSpace`: **Weyl's lemma**, an `L²`
  harmonic form is `H^s` near every point, for every real `s`.

## References

* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. 7 (1940),
  411–444 (harmonic forms in `L²` are smooth).
* K. Kodaira, *Harmonic fields in Riemannian manifolds (generalized potential theory)*, Ann. of
  Math. 50 (1949), 587–665.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.5–6.8 (elliptic regularity and the Hodge theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace Distributions CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRegularity :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

variable (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)

section Pairing

/-- The pairing `β ↦ ⟪u, β⟫` of an `L²` form with the bundle tests of the bundle of forms, as a
linear functional. -/
private def testPairingₗ :
    BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →ₗ[ℝ]
      ℝ :=
  (innerSL ℝ u).toLinearMap ∘ₗ compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ
    (BundleTest.toCompactlySupportedForms M k).toLinearMap

omit [T2Space M] in
/-- The pairing of `u` with a test form `β` is the `L²` inner product of `u` with the class of
`β`. -/
private theorem testPairingₗ_eq_inner
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    testPairingₗ u β = ⟪u, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (BundleTest.toCompactlySupportedForms M k β)⟫_ℝ := by
  rw [testPairingₗ, LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_toLinearMap, innerSL_apply_apply]

omit [T2Space M] in
/-- The pointwise inner product of `u` with the `L²` class of a test form `β` is a.e. the
pointwise inner product of `u` with `β`. -/
private theorem inner_toL2Form_toCompactlySupportedForms_ae_eq
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    (fun x ↦ ⟪u x, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
        (BundleTest.toCompactlySupportedForms M k β) x⟫_ℝ) =ᵐ[riemannianVolume
          𝓘(ℝ, CoordinateSpace n) M]
      fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ := by
  filter_upwards [compactlySupportedForms.coeFn_toL2Form
    (BundleTest.toCompactlySupportedForms M k β)] with x hx
  rw [hx, BundleTest.toCompactlySupportedForms_apply]

omit [T2Space M] in
/-- The pointwise inner product of `u` with a test form `β` is integrable. -/
private theorem integrable_inner_bundleTest
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    Integrable (fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
  (LpSection.integrable_inner u _).congr (inner_toL2Form_toCompactlySupportedForms_ae_eq u β)

omit [T2Space M] in
/-- The pairing of `u` with a test form `β` is `∫ ⟨u x, β x⟩ d(vol_g)`. -/
private theorem testPairingₗ_apply
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    testPairingₗ u β = ∫ x, ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ
      ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [testPairingₗ_eq_inner, LpSection.inner_def]
  exact integral_congr_ae (inner_toL2Form_toCompactlySupportedForms_ae_eq u β)

/-- The pairing in a chart: let `μ = vol_g` read in a smooth chart `c` as `w(y) dy` on the
chart target. The pairing of an `L²` form `u` with the extension through `c` and a frame `t` of a
test function `φ` on the chart target is `∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ (φ y)⟫ dy`. -/
private theorem testPairingₗ_chartTestCLM
    {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
    [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hct : c.source ⊆ t.baseSet) {w : CoordinateSpace n → ℝ}
    (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
      (volume.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (volume.restrict c.target)) (hw0 : ∀ y ∈ c.target, 0 < w y)
    (φ : 𝓓(⟨c.target, c.open_target⟩, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) :
    testPairingₗ u (t.chartTestCLM c hc hct φ) =
      ∫ y in c.target, w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
        (t.symmL ℝ (c.symm y) (φ y))⟫_ℝ := by
  set G : M → ℝ := fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x
    (t.chartTestCLM c hc hct φ x)⟫_ℝ
  have hG : AEStronglyMeasurable G (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
    (integrable_inner_bundleTest u _).aestronglyMeasurable
  rw [testPairingₗ_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.source)
      fun x hx ↦ by simp [t.chartTestCLM_apply_of_notMem c hc hct φ hx],
    c.setIntegral_source_eq_setIntegral_target_smul hμ hw (fun y hy ↦ (hw0 y hy).le)
      (c.aestronglyMeasurable_comp_symm_restrict_target hμ hw hw0 hG.restrict)]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y hy ↦ ?_
  simp only [smul_eq_mul, G, t.chartTestCLM_apply_of_mem c hc hct φ (c.map_target hy),
    c.right_inv hy]

/-- The reading of the pairing with `u` in a chart `c` and a frame `t`, against the chart density
`w`, along a vector `v` of the model fibre: `y ↦ w(y) ⟪u(c⁻¹ y), t⁻¹ v⟫`. -/
private def chartPairing
    (t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)))
    [MemTrivializationAtlas t]
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) (w : CoordinateSpace n → ℝ)
    (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) (y : CoordinateSpace n) : ℝ :=
  w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y) (t.symmL ℝ (c.symm y) v)⟫_ℝ

variable {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
  (hct : c.source ⊆ t.baseSet) {w : CoordinateSpace n → ℝ}
  (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
    (volume.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
  (hw : AEMeasurable w (volume.restrict c.target)) (hw0 : ∀ y ∈ c.target, 0 < w y)

include hμ hw hw0 in
/-- The pairing with the extension of a scalar test function `ψ` times a vector `v` of the model
fibre is the integral of `ψ` against the chart reading of the pairing along `v`. -/
private theorem testPairingₗ_chartTestCLM_postcompCLM
    (ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    testPairingₗ u (t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) =
      ∫ y in c.target, ψ y * chartPairing u t c w v y := by
  rw [testPairingₗ_chartTestCLM u hc hct hμ hw hw0]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y _ ↦ ?_
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, map_smul, inner_smul_right, chartPairing]
  ring

include hc hct hμ hw hw0 in
/-- The chart reading of the pairing with `u` is integrable on every compact subset of the chart
target. -/
private theorem integrableOn_chartPairing {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKt : K ⊆ c.target) (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    IntegrableOn (chartPairing u t c w v) K := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨c.target, c.open_target⟩)
    (n := ⊤) hK hKt
  set β := t.chartTestCLM c hc hct
    (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) χ)
  set G : M → ℝ := fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ
  have hG : Integrable G (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
    integrable_inner_bundleTest u β
  refine ((c.integrableOn_target_smul_comp_symm hμ hw (fun y hy ↦ (hw0 y hy).le)
    hG.integrableOn).mono_set hKt).congr_fun (fun y hy ↦ ?_) hK.measurableSet
  have hy1 : χ y = 1 := hχ1.self_of_nhdsSet y hy
  simp only [smul_eq_mul, G, β, chartPairing,
    t.chartTestCLM_apply_of_mem c hc hct _ (c.map_target (hKt hy)), c.right_inv (hKt hy),
    TestFunction.postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, hy1, one_smul]

include hμ hw hw0 in
/-- The pairing with the extension of a scalar test function `ψ` times `v` is the distribution of
the chart reading of the pairing along `v`, evaluated at `ψ`. -/
private theorem testPairingₗ_chartTestCLM_postcompCLM_eq_integralAgainstBilinCLM
    (ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    testPairingₗ u (t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) =
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume
        (chartPairing u t c w v) ψ := by
  have hloc : LocallyIntegrableOn (chartPairing u t c w v) c.target volume :=
    (locallyIntegrableOn_iff c.open_target.isLocallyClosed).2 fun K hKt hK ↦
      integrableOn_chartPairing u hc hct hμ hw hw0 hK hKt v
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hloc,
    testPairingₗ_chartTestCLM_postcompCLM u hc hct hμ hw hw0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.target)
      (f := fun y ↦ ContinuousLinearMap.lsmul ℝ ℝ (ψ y) (chartPairing u t c w v y)) fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)]]
  simp

/-- **Continuity of the pairing with an `L²` form.** On the bundle tests supported in a fixed
compact set, the pairing is a finite sum, over chart cutoffs, of integrals of chart localizations
against the chart readings of the pairing. -/
private theorem continuous_testPairingₗ : Continuous (testPairingₗ u) := by
  set V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x
  set F := CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨A, hA, ht⟩ := ChartCutoffs.exists_mem_maximalAtlas_source_subset
    (E := CoordinateSpace n) (n := ⊤)
    (fun x ↦ (trivializationAt F V x).open_baseSet) FiberBundle.mem_baseSet_trivializationAt'
  -- The Riemannian volume reads in each chart as a smooth positive density `w x`.
  have hμ := hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)
  choose w hwc hw0 hwμ using fun x ↦ hμ.exists_map_restrict_source_eq_withDensity (hA x)
  have hw (x : M) : AEMeasurable (w x) (volume.restrict (A.chart x).target) :=
    (hwc x).continuousOn.aemeasurable (A.chart x).open_target.measurableSet
  let b := Module.finBasis ℝ F
  let := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (fun x : M ↦ trivializationAt F V x) (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩)
    fun _ ↦ subset_rfl
  refine (BundleTest.continuous_iff_continuous_comp (testPairingₗ u)).2 fun K ↦ ?_
  have heq : ⇑(testPairingₗ u) ∘ BundleTest.ofCompactlySupported _ _ _ ∘
      ContMDiffSection.ofSupportedIn K = fun σ ↦ ∑ x ∈ A.meeting K K.isCompact, ∑ j,
        TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume
          (chartPairing u (trivializationAt F V x) (A.chart x) (w x) (b j))
          (TestFunction.postcompCLM (LinearMap.toContinuousLinearMap (b.coord j))
            (A.localize (fun x ↦ trivializationAt F V x) ht x
              (BundleTest.ofCompactlySupported _ _ _ (ContMDiffSection.ofSupportedIn K σ)))) := by
    funext σ
    conv_lhs => rw [Function.comp_apply, Function.comp_apply,
      ← A.sum_chartTestCLM_localize (fun x ↦ trivializationAt F V x) ht K.isCompact
        (BundleTest.tsupport_ofSupportedIn_subset K σ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [← TestFunction.sum_postcompCLM_toSpanSingleton_coord b (A.localize _ ht x _)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact testPairingₗ_chartTestCLM_postcompCLM_eq_integralAgainstBilinCLM u
      (A.contMDiffOn_chart x) (ht x) (hwμ x) (hw x) (hw0 x) _ _
  rw [heq]
  exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun j _ ↦
    ((TestFunction.integralAgainstBilinCLM _ _ _).comp ((TestFunction.postcompCLM _).comp
      (A.localize _ ht x))).continuous.comp (BundleTest.continuous_ofSupportedIn K)

/-- **The pairing of an `L²` form with test forms.** An `L²` `k`-form `u` acts on the bundle tests
`β` of the bundle of `k`-forms, the compactly supported smooth `k`-forms, by
`β ↦ ⟪u, β⟫ = ∫ ⟨u x, β x⟩ d(vol_g)`. This continuous functional is the distribution that `u`
defines through the metric. -/
def testPairing :
    BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L_c[ℝ]
      ℝ :=
  { testPairingₗ u with cont := continuous_testPairingₗ u }

/-- The pairing of `u` with a test form `β` is `∫ ⟨u x, β x⟩ d(vol_g)`. -/
theorem testPairing_apply
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    testPairing u β = ∫ x, ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ
      ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
  testPairingₗ_apply u β

/-- The pairing of `u` with a test form `β` is the `L²` inner product of `u` with the class of
`β`. -/
theorem testPairing_eq_inner
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    testPairing u β = ⟪u, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (BundleTest.toCompactlySupportedForms M k β)⟫_ℝ :=
  testPairingₗ_eq_inner u β

/-- The pairing with test forms is additive in the `L²` form. -/
theorem testPairing_add (v : L2Form 𝓘(ℝ, CoordinateSpace n) M k) :
    testPairing (u + v) = testPairing u + testPairing v := by
  ext β
  simp only [add_apply, testPairing_eq_inner, inner_add_left]

/-- The pairing with test forms is homogeneous in the `L²` form. -/
theorem testPairing_smul (a : ℝ) : testPairing (a • u) = a • testPairing u := by
  ext β
  simp only [smul_apply, testPairing_eq_inner, real_inner_smul_left, smul_eq_mul]

/-- An `L²` form is determined by its pairing with test forms, since the compactly supported
smooth forms are dense in the `L²` forms. -/
theorem testPairing_injective :
    Function.Injective (testPairing : L2Form 𝓘(ℝ, CoordinateSpace n) M k → _) := by
  intro u v h
  refine compactlySupportedForms.denseRange_toL2Form.eq_of_inner_left ℝ fun α ↦ ?_
  rw [← (BundleTest.toCompactlySupportedForms M k).apply_symm_apply α, ← testPairing_eq_inner,
    ← testPairing_eq_inner, h]

/-- The pairing of `u` with a test form extended through a chart: let the Riemannian volume read
in a smooth chart `c` as `w(y) dy` on the chart target, and let `t` be a frame of the bundle of
forms over the chart source. The pairing of `u` with the extension through `c` and `t` of a test
function `φ` on the chart target is `∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ φ(y)⟫ dy`. -/
theorem testPairing_chartTestCLM
    {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
    [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hct : c.source ⊆ t.baseSet) {w : CoordinateSpace n → ℝ}
    (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
      (volume.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
    (hw : AEMeasurable w (volume.restrict c.target)) (hw0 : ∀ y ∈ c.target, 0 < w y)
    (φ : 𝓓(⟨c.target, c.open_target⟩, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) :
    testPairing u (t.chartTestCLM c hc hct φ) =
      ∫ y in c.target, w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
        (t.symmL ℝ (c.symm y) (φ y))⟫_ℝ :=
  testPairingₗ_chartTestCLM u hc hct hμ hw hw0 φ

end Pairing

section Harmonic

variable {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- An `L²` form in the harmonic space is annihilated, as a functional on test forms, by the
transpose of the Hodge Laplacian: `⟪u, Δ β⟫ = 0` for every test form `β`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_eq_zero (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    (hu : u ∈ harmonicSpace o hkl) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hkl')
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hkl')) (testPairing u) = 0 := by
  ext β
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection,
    inner_toL2Form_hodgeLaplacian_eq_zero o hkl hkl' hu, zero_apply]

/-- **Weyl's lemma for `L²` harmonic forms.** On an oriented Riemannian manifold without boundary,
an `L²` form `u` that is weakly closed and weakly coclosed is `H^s` near every point, for every real
`s`, as a distribution: the functional `β ↦ ⟪u, β⟫` on test forms has empty `H^s` singular support.
-/
theorem isLocallySobolevAt_testPairing_of_mem_harmonicSpace (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} (hu : u ∈ harmonicSpace o hkl) (s : ℝ)
    (x : M) : BundleTest.IsLocallySobolevAt s (testPairing u) x := by
  have hkl' : k + 1 + (l + 1) = m := by omega
  have h := (isSectionElliptic_iff.1 (isSectionLaplaceType_hodgeLaplacianSection o
    hkl').isSectionElliptic x).isLocallySobolevAt_of_localOperatorDualCLM
    (hodgeLaplacianSection_mem_differentialOperators_two o hkl') (s := s - 2)
    (by rw [localOperatorDualCLM_hodgeLaplacianSection_testPairing_eq_zero o hkl hkl' hu]
        exact BundleTest.isLocallySobolevAt_zero _ x)
  simpa using h

end Harmonic

end L2Form

end TauCeti
