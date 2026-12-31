/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.MetricChange

/-!
# The unitary change of metric on `L²` sections

Let `E` and `E'` be finite-rank vector bundles over the same base, with continuous fibre inner
products over `𝕜 = ℝ` or `ℂ`, and let `G x : E x ≃L[𝕜] E' x` be a continuous bundle isomorphism. The
case to keep in mind is that of one bundle with two metrics `h₀` and `h₁`: then `E` and `E'` are the
copies of the bundle carrying `h₀` and `h₁`, and `G` is the identity. The fibrewise isometric
equivalences `|G x| (G x)⁻¹ : E' x ≃ₗᵢ[𝕜] E x` (`TauCeti.metricChangeUnitary`) induce the isometric
equivalence

`Lᵖ(E', μ) ≃ₗᵢ Lᵖ(E, μ)`, `t ↦ (x ↦ |G x| (G x)⁻¹ (t x))`

(`TauCeti.LpSection.metricChangeEquiv`), which is unitary for `p = 2`. For two metrics on one bundle
it is `s ↦ H^{1/2} s`, a unitary from the `L²` space of `h₁` to that of `h₀`, where `H` is the
positive operator with `h₀(H u, v) = h₁(u, v)`. The base need not be compact, and the two `L²`
spaces need not consist of the same sections.

The construction of `TauCeti.LpSection.metricChangeEquiv` and of its lemmas on representatives and
on classes is modelled on that of `TauCeti.LpSection.withInducedMetricEquiv` in
`TauCeti.MeasureTheory.Function.LpSection.InducedMetric`, the isometric equivalence
`s ↦ (x ↦ G x (s x))` for the metric on `E` induced by `G`.

Over a compact base the identity itself is a continuous linear equivalence between the two `L²`
spaces, so the two `L²` norms are equivalent: see `TauCeti.LpSection.clmEquivL` and
`TauCeti.LpSection.exists_norm_clmEquivL_le_and_le`.

## Main definitions

* `TauCeti.LpSection.metricChangeEquiv`: the linear isometric equivalence `Lᵖ(E', μ) ≃ₗᵢ Lᵖ(E, μ)`.

## Main results

* `TauCeti.LpSection.coeFn_metricChangeEquiv`, `TauCeti.LpSection.coeFn_metricChangeEquiv_symm`:
  representatives of the images.
* `TauCeti.LpSection.metricChangeEquiv_mk`, `TauCeti.LpSection.metricChangeEquiv_symm_mk`: the
  values on classes of sections.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the comparison
  of the `L²` spaces of sections for two metrics.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace 𝕜 (E' x)] [∀ x, CompleteSpace (E' x)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] [ContinuousFiberNorm F' E']
  {G : ∀ x, E x ≃L[𝕜] E' x}
  (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))

include hG in
/-- The metric change unitaries of a continuous bundle isomorphism are continuous in charts. -/
theorem isContinuousBundleMap_metricChangeUnitary :
    IsContinuousBundleMap 𝕜 F' F id
      fun x ↦ (metricChangeUnitary G x).toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (continuous_metricChangeUnitary G hG)

include hG in
/-- The inverses of the metric change unitaries of a continuous bundle isomorphism are continuous in
charts. -/
theorem isContinuousBundleMap_metricChangeUnitary_symm :
    IsContinuousBundleMap 𝕜 F F' id
      fun x ↦ (metricChangeUnitary G x).symm.toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous (continuous_metricChangeUnitary_symm G hG)

namespace LpSection

variable [MeasurableSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] (p : ℝ≥0∞)
  [Fact (1 ≤ p)] (μ : Measure B)

/-- **The unitary change of metric.** A continuous bundle isomorphism `G x : E x ≃L[𝕜] E' x` between
bundles with continuous fibre inner products induces the linear isometric equivalence
`t ↦ (x ↦ |G x| (G x)⁻¹ (t x))` from `Lᵖ(E', μ)` to `Lᵖ(E, μ)`, a unitary operator for `p = 2`. When
`E` and `E'` are one bundle with two metrics `h₀` and `h₁` and `G` is the identity, it is
multiplication by `H^{1/2}`, where `h₀(H u, v) = h₁(u, v)`. -/
def metricChangeEquiv : LpSection 𝕜 F' E' p μ ≃ₗᵢ[𝕜] LpSection 𝕜 F E p μ :=
  compBundleMapEquiv p (MeasurePreserving.id μ) (MeasurePreserving.id μ)
    (fun x ↦ (metricChangeUnitary G x).toLinearIsometry)
    (fun x ↦ (metricChangeUnitary G x).symm.toLinearIsometry)
    ((isContinuousBundleMap_metricChangeUnitary hG).aestronglyMeasurableBundleMap aemeasurable_id)
    ((isContinuousBundleMap_metricChangeUnitary_symm hG).aestronglyMeasurableBundleMap
      aemeasurable_id)
    (fun t x ↦ (metricChangeUnitary G x).symm_apply_apply (t x))
    (fun s x ↦ (metricChangeUnitary G x).apply_symm_apply (s x))

variable {p μ}

/-- The image of `t` under `TauCeti.LpSection.metricChangeEquiv` is `x ↦ |G x| (G x)⁻¹ (t x)`,
almost everywhere. -/
theorem coeFn_metricChangeEquiv (t : LpSection 𝕜 F' E' p μ) :
    ∀ᵐ x ∂μ, metricChangeEquiv hG p μ t x = metricChangeUnitary G x (t x) :=
  coeFn_compBundleMapEquiv _ _ _ _ _ _ t

/-- The image of `s` under the inverse of `TauCeti.LpSection.metricChangeEquiv` is given by the
inverses of the metric change unitaries, almost everywhere. -/
theorem coeFn_metricChangeEquiv_symm (s : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ, (metricChangeEquiv hG p μ).symm s x = (metricChangeUnitary G x).symm (s x) :=
  coeFn_compBundleMapEquiv_symm _ _ _ _ _ _ s

/-- `TauCeti.LpSection.metricChangeEquiv` sends the class of a section `t` of `E'` to the class of
`x ↦ |G x| (G x)⁻¹ (t x)`. -/
@[simp]
theorem metricChangeEquiv_mk {t : ∀ x, E' x} (ht : AEStronglyMeasurableSection 𝕜 F' μ t)
    (htp : MemLp (fun x ↦ ‖t x‖) p μ) :
    metricChangeEquiv hG p μ (mk t ht htp) =
      mk (fun x ↦ metricChangeUnitary G x (t x))
        (ht.comp_bundleMap ((isContinuousBundleMap_metricChangeUnitary
          hG).aestronglyMeasurableBundleMap aemeasurable_id) (QuasiMeasurePreserving.id μ))
        (by simpa only [LinearIsometryEquiv.norm_map] using htp) :=
  -- `metricChangeEquiv` is the transport `compBundleMap` along the metric change unitaries.
  (congrFun ((coe_compBundleMapEquiv ..).trans (coe_compBundleMapₗᵢ ..)) (mk t ht htp)).trans <|
    compBundleMap_mk (MeasurePreserving.id μ) _ _ ht htp

/-- The inverse of `TauCeti.LpSection.metricChangeEquiv` sends the class of a section `s` of `E` to
the class of its image under the inverses of the metric change unitaries. -/
@[simp]
theorem metricChangeEquiv_symm_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    (metricChangeEquiv hG p μ).symm (mk s hs hsp) =
      mk (fun x ↦ (metricChangeUnitary G x).symm (s x))
        (hs.comp_bundleMap ((isContinuousBundleMap_metricChangeUnitary_symm
          hG).aestronglyMeasurableBundleMap aemeasurable_id) (QuasiMeasurePreserving.id μ))
        (by simpa only [LinearIsometryEquiv.norm_map] using hsp) :=
  (congrFun ((coe_compBundleMapEquiv_symm ..).trans (coe_compBundleMapₗᵢ ..)) _).trans <|
    compBundleMap_mk (MeasurePreserving.id μ) _ _ hs hsp

end LpSection

end TauCeti
