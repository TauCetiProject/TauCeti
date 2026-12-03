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
import TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Topology.FiberBundle.Separation

/-!
# Elliptic regularity of `L²` harmonic forms

Let `M` be an oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth
metric, of dimension `m = k + 2 + l`. The `L²` harmonic space `ℋᵏ⁺¹`
(`TauCeti.L2Form.harmonicSpace`) consists of the square-integrable `(k + 1)`-forms that are weakly
closed and weakly coclosed. This file proves **Weyl's lemma** for them: such a form is `H^s` near
every point, for every real `s`, and hence agrees almost everywhere with a smooth form. On a
compact manifold, `ℋᵏ⁺¹` therefore consists of the classes of the smooth harmonic forms.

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

A functional on test forms that is `H^s` near every point for every `s` has empty singular support
(`TauCeti.BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt`), and an `L²`
form whose functional `testPairing u` is smooth near `x` agrees almost everywhere near `x` with a
smooth form
(`TauCeti.L2Form.exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing`). Indeed, in a
chart `c` and a frame `t` of the bundle of forms, the components of `testPairing u` along a basis
`(bᵢ)` of the model fibre are the functions `y ↦ w(y) ⟪u(c⁻¹ y), t⁻¹ bᵢ⟫`. Where these are smooth,
so are the coordinates of `u` in the frame: they are obtained by inverting the weighted Gram
matrix `w(y) ⟪t⁻¹ bᵢ, t⁻¹ bⱼ⟫` of the frame, which is smooth and invertible. Local smooth
representatives glue to a global one (`TauCeti.exists_contMDiff_ae_eq_of_locally`), so an `L²`
form whose functional has empty singular support is a smooth form
(`TauCeti.L2Form.exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty`). On a compact
manifold every smooth form is compactly supported, and a compactly supported smooth form lies in
`ℋᵏ⁺¹` exactly when it is harmonic
(`TauCeti.L2Form.toL2Form_mem_harmonicSpace_iff_mem_harmonicForms`).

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
* `TauCeti.L2Form.exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing`,
  `TauCeti.L2Form.exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty`: an `L²` form
  whose pairing with test forms is smooth near a point, or everywhere, agrees almost everywhere
  with a smooth form there.
* `TauCeti.L2Form.exists_smoothForm_ae_eq_of_mem_harmonicSpace`: an `L²` harmonic form agrees
  almost everywhere with a smooth form.
* `TauCeti.L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms`: on a compact manifold, the
  `L²` harmonic forms are the classes of the smooth harmonic forms.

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
open scoped Manifold ContDiff InnerProductSpace Distributions CompactConvergenceCLM Topology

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

/-- The continuous functional `testPairing u` evaluates as the linear pairing it is built from. -/
private theorem testPairing_apply_eq_testPairingₗ
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    testPairing u β = testPairingₗ u β :=
  rfl

end Pairing

section Smooth

variable {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
  (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
  (hct : c.source ⊆ t.baseSet) {w : CoordinateSpace n → ℝ}
  (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
    (volume.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
  (hw : AEMeasurable w (volume.restrict c.target)) (hw0 : ∀ y ∈ c.target, 0 < w y)

include hμ hw hw0 in
/-- Near a point of the chart target outside the singular support of the component of the pairing
with `u` along `v`, the chart reading of the pairing along `v` agrees almost everywhere with a
smooth function. -/
private theorem exists_contDiffOn_ae_eq_chartPairing (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    {y₀ : CoordinateSpace n} (hy₀ : y₀ ∈ c.target)
    (h : y₀ ∉ Distribution.singularSupport (t.chartComponent c hc hct (testPairing u) v)) :
    ∃ U, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ∃ f : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ f U ∧
      chartPairing u t c w v =ᵐ[volume.restrict U] f := by
  obtain ⟨U, hU, hyU, f, hf, hT⟩ :=
    (Distribution.notMem_singularSupport_iff (Ω := ⟨c.target, c.open_target⟩) hy₀).1 h
  have hUt : IsOpen (U ∩ c.target) := hU.inter c.open_target
  refine ⟨U ∩ c.target, hUt, ⟨hyU, hy₀⟩, inter_subset_right, fun y ↦ (f y).re,
    (Complex.reCLM.contDiff.comp_contDiffOn hf).mono inter_subset_left, ?_⟩
  have hP : LocallyIntegrableOn (chartPairing u t c w v) c.target volume :=
    (locallyIntegrableOn_iff c.open_target.isLocallyClosed).2 fun K hKt hK ↦
      integrableOn_chartPairing u hc hct hμ hw hw0 hK hKt v
  have hPC : LocallyIntegrableOn (fun y ↦ (chartPairing u t c w v y : ℂ)) (U ∩ c.target) volume :=
    (locallyIntegrableOn_iff hUt.isLocallyClosed).2 fun K hKt hK ↦
      (integrableOn_chartPairing u hc hct hμ hw hw0 hK (hKt.trans inter_subset_right) v).ofReal
  have hf' : LocallyIntegrableOn f (U ∩ c.target) volume :=
    (hf.continuousOn.mono inter_subset_left).locallyIntegrableOn hUt.measurableSet
  -- Tested against smooth functions supported in `U ∩ c.target`, the chart reading and `f` have
  -- the same integrals, since both represent the component of the pairing there.
  have h0 := hUt.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (hPC.sub hf')
    fun g hg hgc hgU ↦ by
      let φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) :=
        ⟨g, hg.of_le (mod_cast le_top), hgc, hgU.trans inter_subset_right⟩
      have hint {h : CoordinateSpace n → ℂ} (hh : LocallyIntegrableOn h (U ∩ c.target) volume) :
          Integrable (fun y ↦ g y • h y) :=
        ((hh.integrableOn_compact_subset hgU hgc.isCompact).continuousOn_smul
          hg.continuous.continuousOn hgc.isCompact).integrable_of_forall_notMem_eq_zero
          fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
      have h1 := hT φ (hgU.trans inter_subset_left)
      rw [Bundle.Trivialization.chartComponent_apply, testPairing_apply_eq_testPairingₗ,
        testPairingₗ_chartTestCLM_postcompCLM_eq_integralAgainstBilinCLM u hc hct hμ hw hw0,
        TestFunction.integralAgainstBilinCLM_eq_integral hP, ← integral_complex_ofReal] at h1
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub (hint hPC) (hint hf')]
      refine sub_eq_zero.2 ((integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans h1)
      simp [φ, Complex.real_smul]
  rw [Filter.EventuallyEq, ae_restrict_iff' hUt.measurableSet]
  filter_upwards [h0] with y hy hyU
  simpa using congrArg Complex.re (sub_eq_zero.1 (hy hyU))

/-- The frame `t` at `c⁻¹ y`, read in the fibre of `k`-forms carrying the Gram metric. -/
private def chartFrame
    (t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)))
    [MemTrivializationAtlas t]
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) (y : CoordinateSpace n) :
    (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      WithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k) (c.symm y) :=
  (WithFiberMetric.toWithFiberMetric (formMetric 𝓘(ℝ, CoordinateSpace n) M k)
    (c.symm y)).toContinuousLinearMap.comp (t.symmL ℝ (c.symm y))

/-- The Gram form of the frame `t` at `c⁻¹ y` against the basis `Module.finBasis` of the model
fibre, weighted by the chart density: `p ↦ (w(y) ⟪t⁻¹ p, t⁻¹ bᵢ⟫)ᵢ`. The chart readings of the
pairing with `u` along the basis are its value at the coordinates of `u (c⁻¹ y)`
(`chartPairing_eq_chartGram`). -/
private def chartGram
    (t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)))
    [MemTrivializationAtlas t]
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) (w : CoordinateSpace n → ℝ)
    (y : CoordinateSpace n) :
    (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) → ℝ) :=
  w y • ContinuousLinearMap.pi fun i ↦ (innerSL ℝ (chartFrame t c y
    (Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) i))).comp (chartFrame t c y)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
private theorem chartGram_apply (y : CoordinateSpace n) (p : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    chartGram t c w y p i = w y * ⟪chartFrame t c y p,
      chartFrame t c y (Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) i)⟫_ℝ := by
  simp [chartGram, real_inner_comm]

omit [T2Space M] in
include hct in
/-- At a point `y` of the chart target, the chart reading of the pairing with `u` along a basis
vector is the corresponding entry of the weighted Gram form at the coordinates of `u (c⁻¹ y)` in
the frame `t`. -/
private theorem chartPairing_eq_chartGram {y : CoordinateSpace n} (hy : y ∈ c.target)
    (i : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))) :
    chartPairing u t c w (Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) i) y =
      chartGram t c w y (t.continuousLinearMapAt ℝ (c.symm y)
        ((WithFiberMetric.toWithFiberMetric _ (c.symm y)).symm (u (c.symm y)))) i := by
  rw [chartGram_apply, chartPairing, chartFrame, ContinuousLinearMap.comp_apply,
    t.symmL_continuousLinearMapAt (hct (c.map_target hy))]
  simp

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hcs hct in
/-- The weighted Gram form is smooth on the chart target. -/
private theorem contDiffOn_chartGram (hwc : ContDiffOn ℝ ∞ w c.target) :
    ContDiffOn ℝ ∞ (chartGram t c w) c.target := by
  refine contDiffOn_clm_apply.2 fun p ↦ contDiffOn_pi.2 fun i ↦ ?_
  simp_rw [chartGram_apply, chartFrame, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithFiberMetric.inner_toWithFiberMetric, formMetric_inner]
  refine hwc.mul fun y hy ↦ ?_
  have hz : c.symm y ∈ t.baseSet := hct (c.map_target hy)
  have hs (p : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
      ContMDiffAt 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
        𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ) z
          (t.symmL ℝ z p)) (c.symm y) :=
    ((t.contMDiffOn_section_symm t.open_baseSet subset_rfl contMDiffOn_const).congr
      fun z hz ↦ by rw [t.symmL_apply hz]).contMDiffAt (t.open_baseSet.mem_nhds hz)
  exact ((ContMDiffAt.alternatingFormInner_bundle (hs p) (hs _)).comp_contMDiffWithinAt y
    (hcs y hy)).contDiffWithinAt

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hct hw0 in
/-- On the chart target the weighted Gram form is bijective: its kernel vanishes, since `w` is
positive and the Gram metric is definite. -/
private theorem bijective_chartGram {y : CoordinateSpace n} (hy : y ∈ c.target) :
    Function.Bijective (chartGram t c w y) := by
  set b := Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
  have hinj : Function.Injective (chartGram t c w y) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
    have hi (i) : ⟪chartFrame t c y p, chartFrame t c y (b i)⟫_ℝ = 0 := by
      have := congrFun hp i
      rw [chartGram_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (hw0 y hy).ne'
    have hS : chartFrame t c y p = 0 := by
      refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
      calc ⟪chartFrame t c y p, chartFrame t c y p⟫_ℝ =
          ⟪chartFrame t c y p, chartFrame t c y (∑ i, b.repr p i • b i)⟫_ℝ := by
            rw [b.sum_repr]
        _ = 0 := by
          simp only [map_sum, map_smul, inner_sum, inner_smul_right, hi, mul_zero,
            Finset.sum_const_zero]
    rw [chartFrame, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.map_eq_zero_iff] at hS
    rw [← t.continuousLinearMapAt_symmL (R := ℝ) (hct (c.map_target hy)) p, hS, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (chartGram t c w y : (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] _))
    (Module.finrank_fin_fun ℝ).symm).1 hinj⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hct hw0 in
/-- On the chart target the weighted Gram form is an invertible continuous linear map. -/
private theorem isInvertible_chartGram {y : CoordinateSpace n} (hy : y ∈ c.target) :
    (chartGram t c w y).IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ (bijective_chartGram hct hw0 hy)).toContinuousLinearEquiv,
    ContinuousLinearMap.coe_injective (LinearEquiv.coe_toContinuousLinearEquiv _)⟩

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hcs hct hw0 in
/-- Inverting the weighted Gram form is smooth on the chart target. -/
private theorem contDiffOn_inverse_chartGram (hwc : ContDiffOn ℝ ∞ w c.target) :
    ContDiffOn ℝ ∞ (fun y ↦ (chartGram t c w y).inverse) c.target := fun y hy ↦ by
  obtain ⟨e, he⟩ := isInvertible_chartGram hct hw0 hy
  exact ((he ▸ contDiffAt_map_inverse e).comp y ((contDiffOn_chartGram hcs hct hwc).contDiffAt
    (c.open_target.mem_nhds hy))).contDiffWithinAt

omit [T2Space M] in
include hct hw0 in
/-- On a part `U` of the chart target where the chart readings of the pairing with `u` along the
basis vectors are given by functions `fᵢ`, the coordinates of `u` in the frame `t` are almost
everywhere the inverse weighted Gram form applied to `(fᵢ)`. -/
private theorem ae_eq_symmL_inverse_chartGram {U : Set (CoordinateSpace n)} (hU : MeasurableSet U)
    (hUt : U ⊆ c.target)
    {f : Fin (Module.finrank ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) → CoordinateSpace n → ℝ}
    (hf : ∀ᵐ y ∂volume.restrict U, ∀ i,
      chartPairing u t c w (Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) i) y = f i y) :
    ∀ᵐ y ∂volume.restrict U, u (c.symm y) = WithFiberMetric.toWithFiberMetric _ (c.symm y)
      (t.symmL ℝ (c.symm y) ((chartGram t c w y).inverse fun i ↦ f i y)) := by
  filter_upwards [hf, ae_restrict_mem hU] with y hy hyU
  have hyt := hUt hyU
  -- The coordinates of `u (c⁻¹ y)` are sent by the Gram form to the values of the `f i`.
  have hG : chartGram t c w y (t.continuousLinearMapAt ℝ (c.symm y)
      ((WithFiberMetric.toWithFiberMetric _ (c.symm y)).symm (u (c.symm y)))) = fun i ↦ f i y :=
    funext fun i ↦ (chartPairing_eq_chartGram u hct hyt i).symm.trans (hy i)
  rw [← hG, (isInvertible_chartGram hct hw0 hyt).inverse_apply_self,
    t.symmL_continuousLinearMapAt (R := ℝ) (hct (c.map_target hyt)),
    ContinuousLinearEquiv.apply_symm_apply]

include hc hcs hct hμ hw hw0 in
/-- **Local smoothness in a chart.** If every component of the pairing with `u` in the chart `c`
and the frame `t` is smooth near `c x`, then near `x` the form `u` agrees almost everywhere with a
smooth section of the bundle of `k`-forms. -/
private theorem exists_contMDiffOn_ae_eq_of_forall_notMem_singularSupport
    (hwc : ContDiffOn ℝ ∞ w c.target) {x : M} (hx : x ∈ c.source)
    (h : ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct (testPairing u) v)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ,
        ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
          𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) z (α z)) U ∧
        ∀ᵐ z ∂(riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict U,
          u z = WithFiberMetric.toWithFiberMetric _ z (α z) := by
  set b := Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
  -- Each component along a basis vector agrees almost everywhere near `c x` with a smooth function.
  choose U hUo hxU _ f hf hae using fun i ↦
    exists_contDiffOn_ae_eq_chartPairing u hc hct hμ hw hw0 (b i) (c.map_source hx) (h (b i))
  set U' := c.target ∩ ⋂ i, U i
  have hU'o : IsOpen U' := c.open_target.inter (isOpen_iInter_of_finite hUo)
  have hU't : U' ⊆ c.target := inter_subset_left
  -- The coordinates of `u` in the frame are the inverse Gram form applied to these functions.
  set A : CoordinateSpace n → CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ := fun y ↦
    (chartGram t c w y).inverse fun i ↦ f i y
  have hA : ContDiffOn ℝ ∞ A U' :=
    ((contDiffOn_inverse_chartGram hcs hct hw0 hwc).mono hU't).clm_apply
      (contDiffOn_pi.2 fun i ↦ (hf i).mono (inter_subset_right.trans (iInter_subset _ i)))
  have hAe : ∀ᵐ y ∂volume.restrict c.target, y ∈ U' →
      u (c.symm y) =
        WithFiberMetric.toWithFiberMetric _ (c.symm y) (t.symmL ℝ (c.symm y) (A y)) :=
    ae_restrict_of_ae <| (ae_restrict_iff' hU'o.measurableSet).1 <|
      ae_eq_symmL_inverse_chartGram u hct hw0 hU'o.measurableSet hU't <| ae_all_iff.2 fun i ↦
        ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans (iInter_subset _ i)) (hae i)
  set W := c.source ∩ c ⁻¹' U'
  have hWo : IsOpen W := c.isOpen_inter_preimage hU'o
  have hWs : W ⊆ t.baseSet := inter_subset_left.trans hct
  refine ⟨W, hWo, ⟨hx, c.map_source hx, mem_iInter.2 hxU⟩, fun z ↦ t.symmL ℝ z (A (c z)), ?_, ?_⟩
  · exact (t.contMDiffOn_section_symm hWo hWs (hA.contMDiffOn.comp (hc.mono inter_subset_left)
      fun z hz ↦ hz.2)).congr fun z hz ↦ by
        simp only [Function.comp_apply, t.symmL_apply (R := ℝ) (hWs hz)]
  · -- Transport the identity from the chart target to `W`, through the chart reading of the volume.
    have h1 : ∀ᵐ y ∂((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c,
        y ∈ U' → u (c.symm y) = WithFiberMetric.toWithFiberMetric _ (c.symm y)
          (t.symmL ℝ (c.symm y) (A y)) := by
      rw [hμ]
      exact (withDensity_absolutelyContinuous _ _).ae_le hAe
    have h2 := (ae_restrict_iff' c.open_source.measurableSet).1
      (ae_of_ae_map (hc.continuousOn.aemeasurable c.open_source.measurableSet) h1)
    rw [ae_restrict_iff' hWo.measurableSet]
    filter_upwards [h2] with z hz hzW
    have hz' := hz hzW.1 hzW.2
    rwa [c.left_inv hzW.1] at hz'

end Smooth

/-- **Local smoothness of an `L²` form.** Near a point outside the singular support of the
functional `β ↦ ⟪u, β⟫` on test forms, the `L²` form `u` agrees almost everywhere with a smooth
section of the bundle of `k`-forms. -/
theorem exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing {x : M}
    (hx : x ∉ BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing u)) :
    ∃ U ∈ 𝓝 x, ∃ α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
        𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) z (α z)) U ∧
      ∀ᵐ z ∂(riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict U,
        u z = WithFiberMetric.toWithFiberMetric _ z (α z) := by
  -- Read `u` in a chart of the maximal atlas over the base set of the trivialization at `x`.
  set t := trivializationAt (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) x
  set c := (chartAt (CoordinateSpace n) x).restr t.baseSet
  have he : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) t.open_baseSet
  have hcsrc : c.source = (chartAt (CoordinateSpace n) x).source ∩ t.baseSet :=
    (chartAt (CoordinateSpace n) x).restr_source' _ t.open_baseSet
  have hct : c.source ⊆ t.baseSet := hcsrc ▸ inter_subset_right
  have hxc : x ∈ c.source :=
    hcsrc ▸ ⟨mem_chart_source _ x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨w, hwc, hw0, hμ⟩ :=
    hasSmoothPositiveDensity_riemannianVolume.exists_map_restrict_source_eq_withDensity he
  obtain ⟨U, hUo, hxU, α, hα, hae⟩ := exists_contMDiffOn_ae_eq_of_forall_notMem_singularSupport u
    hc hcs hct hμ (hwc.continuousOn.aemeasurable c.open_target.measurableSet) hw0 hwc hxc
    ((BundleTest.notMem_singularSupport_iff _ hc hcs hct hxc).1 hx)
  exact ⟨U, hUo.mem_nhds hxU, α, hα, hae⟩

/-- **An `L²` form that is smooth as a distribution is a smooth form.** On a manifold modelled on
`ℝⁿ` with a smooth Riemannian metric, if the functional `β ↦ ⟪u, β⟫` on test forms has empty
singular support, then the `L²` form `u` agrees almost everywhere with a smooth `k`-form. -/
theorem exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty
    (h : BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing u) = ∅) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) := by
  set F := CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ
  -- The local smooth representatives glue to one smooth map into the total space.
  have hloc (x : M) : ∃ U ∈ 𝓝 x, ∃ g : M → TotalSpace F
      (fun z : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ),
      ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, F)) ∞ g U ∧
        (fun z ↦ TotalSpace.mk' F z ((WithFiberMetric.toWithFiberMetric _ z).symm (u z))) =ᵐ[
          (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict U] g := by
    obtain ⟨U, hU, α, hα, hae⟩ :=
      exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing u (x := x) (by simp [h])
    refine ⟨U, hU, _, hα, ?_⟩
    filter_upwards [hae] with z hz
    rw [hz, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, huG⟩ := exists_contMDiff_ae_eq_of_locally hloc
  -- The glued representative is a section: its projection is continuous and is the identity
  -- almost everywhere.
  have hae : (fun z ↦ (G z).proj) =ᵐ[riemannianVolume 𝓘(ℝ, CoordinateSpace n) M] id :=
    huG.mono fun z hz ↦ by simp only [id, ← hz]
  have hproj (z : M) : (G z).proj = z :=
    congrFun ((Continuous.ae_eq_iff_eq _ ((FiberBundle.continuous_proj F _).comp hG.continuous)
      continuous_id).1 hae) z
  let α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ :=
    fun z ↦ cast (congrArg (fun z : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ)
      (hproj z)) (G z).snd
  have hαG : (fun z ↦ TotalSpace.mk' F z (α z)) = G :=
    funext fun z ↦ (TotalSpace.mk_cast (hproj z) _).trans (TotalSpace.eta _)
  refine ⟨⟨α, IsSmoothForm.mem_smoothBundleForms ((isSmoothForm_def ∞ α).2 (hαG ▸ hG))⟩, ?_⟩
  filter_upwards [huG] with z hz
  rw [← hαG, TotalSpace.mk_inj] at hz
  rw [← hz, ContinuousLinearEquiv.apply_symm_apply]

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

/-- **`L²` harmonic forms are smooth.** On an oriented Riemannian manifold without boundary, an
`L²` form that is weakly closed and weakly coclosed agrees almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_mem_harmonicSpace (hkl : k + 1 + 1 + l = m)
    {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} (hu : u ∈ harmonicSpace o hkl) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty u <|
    Set.eq_empty_of_forall_notMem fun _ ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦
          isLocallySobolevAt_testPairing_of_mem_harmonicSpace o hkl hu s y

/-- **The `L²` harmonic forms of a closed manifold are the harmonic forms.** On a compact oriented
Riemannian manifold without boundary, an `L²` form is weakly closed and weakly coclosed exactly
when it is the class of a smooth harmonic form. -/
theorem mem_harmonicSpace_iff_exists_mem_harmonicForms [CompactSpace M] (hkl : k + 1 + 1 + l = m)
    {l' : ℕ} (hkl' : k + 1 + l' = m) {u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)} :
    u ∈ harmonicSpace o hkl ↔
      ∃ α : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1),
        (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) ∈ harmonicForms o hkl' ∧
          compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) α = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨α, hα, hαu⟩ ↦
    hαu ▸ (toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl' α).2 hα⟩
  obtain ⟨α, hα⟩ := exists_smoothForm_ae_eq_of_mem_harmonicSpace o hkl hu
  have hαc : α ∈ compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
    simp [compactlySupportedForms_eq_top]
  have heq : compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ⟨α, hαc⟩ = u :=
    (LpSection.ext_iff _ _).2 <| by
      filter_upwards [compactlySupportedForms.coeFn_toL2Form ⟨α, hαc⟩, hα] with x h₁ h₂
      rw [h₁, h₂]
  exact ⟨⟨α, hαc⟩, (toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl' _).1 (heq ▸ hu),
    heq⟩

end Harmonic

end L2Form

end TauCeti
