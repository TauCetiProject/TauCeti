/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Induced.Metric

/-!
# `Lᵖ` sections for a fibre metric induced by a bundle isomorphism

Let `E`, `E'` be vector bundles over a second-countable base `B`, the fibres of `E'` being inner
product spaces over `𝕜 = ℝ` or `ℂ` with continuous fibre norm, and let `G x : E x ≃L[𝕜] E' x` be a
bundle isomorphism, continuous on total spaces together with its inverse. The metric
`⟪G x u, G x v⟫` induced by `G` on `E` is carried by the copy `TauCeti.WithInducedMetric G` of `E`
(`TauCeti.Topology.VectorBundle.Riemannian.Induced.Metric`). This file shows that `G` induces a
linear isometric equivalence

`Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)`, `s ↦ (x ↦ G x (s x))`

from the `Lᵖ` sections of `E` for the induced metric onto those of `E'`
(`TauCeti.LpSection.withInducedMetricEquiv`), for every `1 ≤ p ≤ ∞`. For `p = 2` it is a unitary
operator. For `E = E'` and the metric `h` of `E`, it is the unitary `L²(E, h(G ·, G ·)) ≃ L²(E, h)`
that relates the spectral theory of an operator `P` for the metric `h(G ·, G ·)` to that of
`G P G⁻¹` for `h`.

It is the transport of `Lᵖ` sections along the fibrewise isometries
`TauCeti.WithInducedMetric.linearIsometryEquiv` (`TauCeti.LpSection.compBundleMapEquiv`). The
`Lᵖ` sections of the copy are formed with its continuous fibre norm, which is supplied as an
instance; `TauCeti.WithInducedMetric.continuousFiberNorm` provides it from the continuity of `G`.
The file follows the `Lᵖ` companion of the Hermitian direct sum
(`TauCeti.MeasureTheory.Function.LpSection.HermitianSum`).

## Main definitions

* `TauCeti.LpSection.withInducedMetricEquiv`: the linear isometric equivalence
  `Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)` induced by `G`.

## Main results

* `TauCeti.LpSection.coeFn_withInducedMetricEquiv`,
  `TauCeti.LpSection.coeFn_withInducedMetricEquiv_symm`: its representatives, almost everywhere.
* `TauCeti.LpSection.withInducedMetricEquiv_mk`,
  `TauCeti.LpSection.withInducedMetricEquiv_symm_mk`: its values on classes of sections.

The adjoint of unbounded operators on `L²(E, h_G, μ)`, and with it their self-adjointness, is
provided by an instance `TauCeti.LpSection.instStarLinearPMapWithInducedMetric` specialising
Mathlib's `LinearPMap.instStar`, which instance search does not find through the general instances
for this copy of `E`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti

open WithInducedMetric (linearIsometryEquiv toWithInducedMetric)

variable {B 𝕜 : Type*} [RCLike 𝕜] {E E' : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
  [TopologicalSpace B] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [TopologicalSpace (TotalSpace V E)]
  [TopologicalSpace (TotalSpace V' E')] [FiberBundle V E] [VectorBundle 𝕜 V E]
  [FiberBundle V' E'] [VectorBundle 𝕜 V' E'] [ContinuousFiberNorm V' E']
  [MeasurableSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure B) {G : ∀ x, E x ≃L[𝕜] E' x}
  [ContinuousFiberNorm V (WithInducedMetric G)]
  (hG : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V' z.proj (G z.proj z.snd))
  (hG' : Continuous fun z : TotalSpace V' E' ↦ TotalSpace.mk' V z.proj ((G z.proj).symm z.snd))

namespace LpSection

/-- **`Lᵖ` sections for an induced metric.** A bundle isomorphism `G x : E x ≃L[𝕜] E' x`,
continuous on total spaces together with its inverse, induces the linear isometric equivalence
`s ↦ (x ↦ G x (s x))` from the `Lᵖ` sections of `E` for the metric `⟪G x ·, G x ·⟫` induced by `G`
onto the `Lᵖ` sections of `E'`; for `p = 2` it is a unitary operator. -/
def withInducedMetricEquiv :
    LpSection 𝕜 V (WithInducedMetric G) p μ ≃ₗᵢ[𝕜] LpSection 𝕜 V' E' p μ :=
  compBundleMapEquiv p (MeasurePreserving.id μ) (MeasurePreserving.id μ)
    (fun x ↦ (linearIsometryEquiv G x).toLinearIsometry)
    (fun x ↦ (linearIsometryEquiv G x).symm.toLinearIsometry)
    ((WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv G
      hG).aestronglyMeasurableBundleMap aemeasurable_id)
    ((WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv_symm G
      hG').aestronglyMeasurableBundleMap aemeasurable_id)
    (fun s x ↦ (linearIsometryEquiv G x).symm_apply_apply (s x))
    (fun t x ↦ (linearIsometryEquiv G x).apply_symm_apply (t x))

variable {p μ}

/-- The image of an `Lᵖ` section `f` under `TauCeti.LpSection.withInducedMetricEquiv` is
`x ↦ G x (f x)`, almost everywhere. -/
theorem coeFn_withInducedMetricEquiv (f : LpSection 𝕜 V (WithInducedMetric G) p μ) :
    ∀ᵐ x ∂μ, withInducedMetricEquiv p μ hG hG' f x = linearIsometryEquiv G x (f x) :=
  coeFn_compBundleMapEquiv _ _ _ _ _ _ f

/-- The inverse of `TauCeti.LpSection.withInducedMetricEquiv` sends `g` to `x ↦ G⁻¹ x (g x)`,
almost everywhere. -/
theorem coeFn_withInducedMetricEquiv_symm (g : LpSection 𝕜 V' E' p μ) :
    ∀ᵐ x ∂μ, (withInducedMetricEquiv p μ hG hG').symm g x =
      (linearIsometryEquiv G x).symm (g x) :=
  coeFn_compBundleMapEquiv_symm _ _ _ _ _ _ g

/-- `TauCeti.LpSection.withInducedMetricEquiv` sends the class of a section `s` of `E`, for the
induced metric, to the class of `x ↦ G x (s x)`. -/
@[simp]
theorem withInducedMetricEquiv_mk {s : ∀ x, WithInducedMetric G x}
    (hs : AEStronglyMeasurableSection 𝕜 V μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    withInducedMetricEquiv p μ hG hG' (mk s hs hsp) =
      mk (fun x ↦ linearIsometryEquiv G x (s x))
        (hs.comp_bundleMap ((WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv G
          hG).aestronglyMeasurableBundleMap aemeasurable_id) (QuasiMeasurePreserving.id μ))
        (by simpa only [LinearIsometryEquiv.norm_map] using hsp) :=
  -- `withInducedMetricEquiv` is the transport `compBundleMap` along `linearIsometryEquiv G`.
  (congrFun ((coe_compBundleMapEquiv ..).trans (coe_compBundleMapₗᵢ ..)) (mk s hs hsp)).trans <|
    compBundleMap_mk (MeasurePreserving.id μ) _ _ hs hsp

/-- The inverse of `TauCeti.LpSection.withInducedMetricEquiv` sends the class of a section `t` of
`E'` to the class of `x ↦ G⁻¹ x (t x)`. -/
@[simp]
theorem withInducedMetricEquiv_symm_mk {t : ∀ x, E' x}
    (ht : AEStronglyMeasurableSection 𝕜 V' μ t) (htp : MemLp (fun x ↦ ‖t x‖) p μ) :
    (withInducedMetricEquiv p μ hG hG').symm (mk t ht htp) =
      mk (fun x ↦ (linearIsometryEquiv G x).symm (t x))
        (ht.comp_bundleMap ((WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv_symm G
          hG').aestronglyMeasurableBundleMap aemeasurable_id) (QuasiMeasurePreserving.id μ))
        (by simpa only [LinearIsometryEquiv.norm_map] using htp) :=
  (congrFun ((coe_compBundleMapEquiv_symm ..).trans (coe_compBundleMapₗᵢ ..)) _).trans <|
    compBundleMap_mk (MeasurePreserving.id μ) _ _ ht htp

/-- The adjoint of unbounded operators on the `L²` sections of `E` for the metric induced by `G`,
as a star operation: Mathlib's `LinearPMap.instStar` for this complete inner product space.

Instance search does not find `LinearPMap.instStar` here by itself: it unifies the module structure
of `L²(E, h_G, μ)` with that of an inner product space over a scalar field that is still unknown,
and the resulting search for the fibre instances of the copy `TauCeti.WithInducedMetric G` gets
stuck. This instance names the scalar field and the instances, so that statements such as the
self-adjointness of a realization in `L²(E, h_G, μ)` elaborate. -/
instance instStarLinearPMapWithInducedMetric [FiniteDimensional 𝕜 V] :
    Star (LpSection 𝕜 V (WithInducedMetric G) 2 μ →ₗ.[𝕜] LpSection 𝕜 V (WithInducedMetric G) 2 μ) :=
  @LinearPMap.instStar 𝕜 (LpSection 𝕜 V (WithInducedMetric G) 2 μ) _ _ inferInstance inferInstance

end LpSection

end TauCeti
