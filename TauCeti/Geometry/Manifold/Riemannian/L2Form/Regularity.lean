/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.BundleTest.Forms
public import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Density
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Local
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.Measure.Chart.Subchart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompactSupport.ChartTopology
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# `L²` forms as distributions, and their smoothness

Let `M` be a Riemannian manifold without boundary, modelled on `ℝⁿ`, with a continuous metric. An
`L²` `k`-form `u` acts on the test forms, the compactly supported smooth `k`-forms
(`TauCeti.BundleTest` of the bundle of `k`-forms, read as forms by
`TauCeti.BundleTest.toCompactlySupportedForms`), through the metric:

`β ↦ ⟪u, β⟫ = ∫ ⟨u x, β x⟩ d(vol_g)` (`TauCeti.L2Form.testPairing`).

This is a continuous functional for the test topology, so the local regularity theory of
distributional sections applies to `L²` forms; this file relates it to the forms themselves. It is
the input of the elliptic regularity of the Hodge Laplacian on `L²` forms in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Regularity`.

In a smooth chart `c` in which volume has density `w` with respect to a reference measure `ν`,
the pairing with a test form extended through `c` and a frame `t` is
`∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ φ(y)⟫ dν(y)` (`TauCeti.L2Form.testPairing_chartTestCLM`).
Its components along a basis `(bᵢ)` of the model fibre are the regular distributions of the locally
integrable functions `y ↦ w(y) ⟪u(c⁻¹ y), t⁻¹ bᵢ⟫`. Taking the chart pushforward as `ν` gives
weight one, so the chartwise continuity criterion applies directly. In the preferred chart the
density with respect to Lebesgue measure is continuous. Each component is then square integrable
near every point of the target, so `testPairing u` is `H⁰` near every point
(`TauCeti.L2Form.isLocallySobolevAt_zero_testPairing`).

For the remaining smoothness results, assume the Riemannian metric is smooth.
An `L²` form whose functional `testPairing u` is smooth near `x` agrees almost everywhere near `x`
with a smooth form
(`TauCeti.L2Form.exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing`): where the
components above are smooth, so are the coordinates of `u` in the frame, obtained by
inverting the weighted Gram matrix `w(y) ⟪t⁻¹ bᵢ, t⁻¹ bⱼ⟫` of the frame, which is smooth and
invertible. Local smooth representatives glue to a global one
(`TauCeti.exists_contMDiff_ae_eq_of_locally`), so an `L²` form whose functional has empty singular
support is a smooth form
(`TauCeti.L2Form.exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty`). Conversely,
where `u` agrees almost everywhere with a smooth form, these components are smooth, so
`testPairing u` is smooth there (`TauCeti.L2Form.notMem_singularSupport_testPairing_of_ae_eq`,
`TauCeti.L2Form.singularSupport_testPairing_eq_empty_iff`). The compact range criterion in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic` holds more generally on compact `C¹`
manifolds with continuous Riemannian metrics and arbitrary finite-dimensional models with corners.

## Main definitions

* `TauCeti.L2Form.testPairing`: the functional `β ↦ ⟪u, β⟫` on test forms of an `L²` form `u`.

## Main results

* `TauCeti.L2Form.testPairing_apply`, `TauCeti.L2Form.testPairing_eq_inner`: its values.
* `TauCeti.L2Form.testPairing_add`, `TauCeti.L2Form.testPairing_zero`,
  `TauCeti.L2Form.testPairing_smul`: it is linear in the form.
* `TauCeti.L2Form.testPairing_injective`: an `L²` form is determined by its pairing with test
  forms.
* `TauCeti.L2Form.testPairing_chartTestCLM` gives the values on tests extended through a chart.
* `TauCeti.L2Form.chartComponent_testPairing` identifies each chart component with the regular
  distribution of the corresponding weighted pairing. Both chart formulas allow any reference
  measure with respect to which the volume has an a.e. measurable, a.e. nonnegative density.
* `TauCeti.L2Form.locallyIntegrableOn_chartComponent_testPairing` gives local integrability of this
  weighted pairing for a linear frame and a chart on a `C¹` manifold with corners.
* `TauCeti.L2Form.isLocallySobolevAt_zero_testPairing`: the pairing with an `L²` form is `H⁰` near
  every point.
* `TauCeti.L2Form.exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing`,
  `TauCeti.L2Form.exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty`: an `L²` form
  whose pairing with test forms is smooth near a point, or everywhere, agrees almost everywhere
  with a smooth form there.
* `TauCeti.L2Form.notMem_singularSupport_testPairing_of_ae_eq`,
  `TauCeti.L2Form.singularSupport_testPairing_eq_empty_iff`: conversely, the pairing with an `L²`
  form that agrees almost everywhere with a smooth form near a point, or everywhere, is smooth
  there.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.5–6.8 (elliptic regularity and the Hodge theorem).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §§2.2 and 6.3 (the singular support and distributions on manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff InnerProductSpace Distributions CompactConvergenceCLM Topology

namespace TauCeti.L2Form

section LinearFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ} [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### The frame and its weighted Gram form -/

section Frame

variable {t : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [t.IsLinear ℝ] {c : OpenPartialHomeomorph M H} {w : H → ℝ}

variable (t c) in
/-- The frame `t` at `c⁻¹ y`, read in the fibre of `k`-forms carrying the Gram metric. -/
private def chartFrame (y : H) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      WithFiberMetric (formMetric I M k) (c.symm y) :=
  (WithFiberMetric.toWithFiberMetric (formMetric I M k)
    (c.symm y)).toContinuousLinearMap.comp (t.symmL ℝ (c.symm y))

/-- Evaluate the frame by transporting the inverse trivialization to the metric fibre. -/
private theorem chartFrame_apply (y : H) (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    chartFrame t c y v =
      WithFiberMetric.toWithFiberMetric _ (c.symm y) (t.symmL ℝ (c.symm y) v) :=
  rfl

variable (t c w) in
/-- The Gram form of the frame `t` at `c⁻¹ y` against the basis `Module.finBasis` of the model
fibre, weighted by the chart density: `p ↦ (w(y) ⟪t⁻¹ p, t⁻¹ bᵢ⟫)ᵢ`. The chart readings of the
pairing with `u` along the basis are its value at the coordinates of `u (c⁻¹ y)`
(`chartPairing_eq_chartGram`). -/
private def chartGram (y : H) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (Fin (Module.finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ)) → ℝ) :=
  w y • ContinuousLinearMap.pi fun i ↦ (innerSL ℝ (chartFrame t c y
    (Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ) i))).comp (chartFrame t c y)

private theorem chartGram_apply (y : H) (p : E [⋀^Fin k]→L[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ))) :
    chartGram t c w y p i = w y * ⟪chartFrame t c y p,
      chartFrame t c y (Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ) i)⟫_ℝ := by
  simp [chartGram, real_inner_comm]

/-- At a point in the frame domain, the weighted Gram form is invertible whenever the
weight is nonzero. -/
private theorem isInvertible_chartGram {y : H} (ht : c.symm y ∈ t.baseSet)
    (hw : w y ≠ 0) : (chartGram t c w y).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (Module.finrank_fin_fun ℝ).symm).2 ?_
  set b := Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ)
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  have hi (i) : ⟪chartFrame t c y p, chartFrame t c y (b i)⟫_ℝ = 0 := by
    have := congrFun hp i
    rw [chartGram_apply, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hw
  let e := (t.continuousLinearEquivAt ℝ (c.symm y) ht).symm.trans
    (WithFiberMetric.toWithFiberMetric (formMetric I M k) (c.symm y))
  have he (v) : e v = chartFrame t c y v := by
    rw [chartFrame_apply, ← t.symm_continuousLinearEquivAt_eq (R := ℝ) ht]
    rfl
  apply e.injective
  rw [map_zero]
  refine InnerProductSpace.ext_inner_right_basis (b.map e.toLinearEquiv) fun i ↦ ?_
  simp only [inner_zero_left, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    he, hi]

/-- The squared length of a frame vector varies continuously over its domain. -/
private theorem continuousOn_inner_frame (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousOn (fun z ↦ ⟪WithFiberMetric.toWithFiberMetric
      (formMetric I M k) z (t.symmL ℝ z v),
      WithFiberMetric.toWithFiberMetric _ z (t.symmL ℝ z v)⟫_ℝ) t.baseSet := by
  simp_rw [WithFiberMetric.inner_toWithFiberMetric]
  have hs := t.continuousOn_mk_symmL (𝕜 := ℝ) v
  exact (formMetric I M k).continuousOn_inner hs hs

end Frame

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (u : L2Form I M k)

variable {t : Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [t.IsLinear ℝ] {c : OpenPartialHomeomorph M H} {w : H → ℝ}

/-! ### Coordinates of an `L²` form in a chart -/

section Coordinates

variable (t c w) in
/-- The reading of the pairing with `u` in a chart `c` and a frame `t`, against the chart density
`w`, along a vector `v` of the model fibre: `y ↦ w(y) ⟪u(c⁻¹ y), t⁻¹ v⟫`. -/
private def chartPairing (v : E [⋀^Fin k]→L[ℝ] ℝ) (y : H) : ℝ :=
  w y * ⟪u (c.symm y), chartFrame t c y v⟫_ℝ

/-- Write the weighted pairing directly in terms of the inverse trivialization. -/
private theorem chartPairing_apply (v : E [⋀^Fin k]→L[ℝ] ℝ) (y : H) :
    chartPairing u t c w v y = w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _
      (c.symm y) (t.symmL ℝ (c.symm y) v)⟫_ℝ := by
  rw [chartPairing, chartFrame_apply]

/-- Where the frame is defined, the chart reading of the pairing with `u` along a basis
vector is the corresponding entry of the weighted Gram form at the coordinates of `u (c⁻¹ y)` in
the frame `t`. -/
private theorem chartPairing_eq_chartGram {y : H} (ht : c.symm y ∈ t.baseSet)
    (i : Fin (Module.finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ))) :
    chartPairing u t c w (Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ) i) y =
      chartGram t c w y (t.continuousLinearMapAt ℝ (c.symm y)
        ((WithFiberMetric.toWithFiberMetric _ (c.symm y)).symm (u (c.symm y)))) i := by
  simp only [chartGram_apply, chartPairing, chartFrame_apply,
    t.symmL_continuousLinearMapAt (R := ℝ) ht,
    ContinuousLinearEquiv.apply_symm_apply]

/-- At a point in the frame domain with nonzero weight, the inverse weighted Gram form
recovers the coordinates of `u` from its pairings with the frame vectors. -/
private theorem apply_chart_symm_eq_chartFrame_inverse_chartGram {y : H}
    (ht : c.symm y ∈ t.baseSet)
    (hw : w y ≠ 0)
    {f : Fin (Module.finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ)) → ℝ}
    (hf : ∀ i, chartPairing u t c w (Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ) i) y =
      f i) :
    u (c.symm y) = chartFrame t c y ((chartGram t c w y).inverse f) := by
  have hG : chartGram t c w y (t.continuousLinearMapAt ℝ (c.symm y)
      ((WithFiberMetric.toWithFiberMetric _ (c.symm y)).symm (u (c.symm y)))) = f :=
    funext fun i ↦ (chartPairing_eq_chartGram u ht i).symm.trans (hf i)
  rw [← hG, (isInvertible_chartGram ht hw).inverse_apply_self, chartFrame_apply,
    t.symmL_continuousLinearMapAt (R := ℝ) ht, ContinuousLinearEquiv.apply_symm_apply]

end Coordinates

/-! ### Local integrability in a chart -/

section Integrability

variable [MeasurableSpace H] [BorelSpace H] (hct : c.source ⊆ t.baseSet) {ν : Measure H}
  (hμ : ((riemannianVolume I M).restrict c.source).map c =
    (ν.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
  (hw : AEMeasurable w (ν.restrict c.target))
  (hw0 : ∀ᵐ y ∂ν.restrict c.target, 0 ≤ w y)

include hμ hw hw0

/-- Almost-everywhere equality with a section passes to the weighted chart pairing. -/
private theorem chartPairing_ae_eq_of_ae_eq {s : Set M} (hcs' : c.source ⊆ s)
    {α : (z : M) → TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ}
    (hae : ∀ᵐ z ∂(riemannianVolume I M).restrict s,
      u z = WithFiberMetric.toWithFiberMetric _ z (α z))
    (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    chartPairing u t c w v =ᵐ[ν.restrict c.target] fun y ↦
      w y * ⟪WithFiberMetric.toWithFiberMetric
        (formMetric I M k) (c.symm y) (α (c.symm y)),
          chartFrame t c y v⟫_ℝ := by
  have hsrc := ae_restrict_of_ae_restrict_of_subset hcs' hae
  have hmap := c.ae_comp_symm_map_iff.2 hsrc
  rw [hμ, ae_withDensity_iff' hw.ennreal_ofReal] at hmap
  filter_upwards [hmap, hw0] with y hy hwy
  rcases hwy.eq_or_lt with h | h
  · simp [chartPairing, ← h]
  · simp only [chartPairing, hy (ENNReal.ofReal_pos.2 h).ne']

/-- On a compact subset of the target, the frame is square integrable on the inverse image.
Pair there and transport the integral. This requires only a homeomorphism of open sets. -/
private theorem integrableOn_chartPairing {K : Set H} (hK : IsCompact K)
    (hKt : K ⊆ c.target) (ht : c.symm '' K ⊆ t.baseSet)
    (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    IntegrableOn (chartPairing u t c w v) K ν := by
  have : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  set S := c.symm '' K with hSdef
  have hS : IsCompact S := hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet S := by
    rw [hSdef, c.symm_image_eq_source_inter_preimage hKt, inter_comm]
    exact c.continuousOn.measurableSet_preimage_inter c.open_source.measurableSet hK.measurableSet
  let μ := riemannianVolume I M
  let g := formMetric I M k
  let b := fun z ↦ WithFiberMetric.toWithFiberMetric g z (t.symmL ℝ z v)
  have hb : AEStronglyMeasurableSection ℝ (E [⋀^Fin k]→L[ℝ] ℝ)
      (μ.restrict S) b := by
    have htS : ∀ᵐ z ∂μ.restrict S, z ∈ t.baseSet := (ae_restrict_mem hSm).mono fun _ hz ↦ ht hz
    have he : ∀ᵐ z ∂μ.restrict S, z ∈ (t.withFiberMetric g).baseSet := by
      rwa [Trivialization.baseSet_withFiberMetric]
    refine ((t.withFiberMetric g).aestronglyMeasurableSection_sectionFromCoordinates
      (𝕜 := ℝ) he (aestronglyMeasurable_const (b := v))).congr ?_
    filter_upwards [he, htS] with z hz ht'
    simp only [b, Trivialization.sectionFromCoordinates_apply, (t.withFiberMetric g).symmL_apply hz,
      Trivialization.withFiberMetric_symm_apply, t.symmL_apply ht']
  have hb₂ : MemLp (fun z ↦ ‖b z‖) 2 (μ.restrict S) := by
    rw [memLp_two_iff_integrable_sq hb.aestronglyMeasurable_norm]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((continuousOn_inner_frame (t := t) v).mono ht).integrableOn_compact' hS hSm
  have hG : IntegrableOn (fun z ↦ ⟪u z, b z⟫_ℝ) S μ :=
    ((u.memLp_norm.restrict S).integrable_mul hb₂).mono'
      ((u.aestronglyMeasurableSection.restrict S).aestronglyMeasurable_inner hb)
      (ae_of_all _ fun z ↦ norm_inner_le_norm _ _)
  refine ((c.integrableOn_target_smul_comp_symm hμ hw hw0
    (hG.integrable_indicator hSm).integrableOn).mono_set hKt).congr_fun (fun y hy ↦ ?_)
      hK.measurableSet
  simp only [S, b, g, indicator_of_mem (mem_image_of_mem c.symm hy), smul_eq_mul,
    chartPairing_apply]

/-- On a compact subset of the chart target where the density is essentially bounded, the
chart pairing is square integrable by Cauchy–Schwarz and boundedness of the frame. -/
private theorem memLp_chartPairing
    {K : Set H} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (ht : c.symm '' K ⊆ t.baseSet) (hwK : ∃ W : ℝ, ∀ᵐ y ∂ν.restrict K, w y ≤ W)
    (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    MemLp (chartPairing u t c w v) 2 (ν.restrict K) := by
  have : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  have hf : ContinuousOn (fun y ↦ ⟪chartFrame t c y v, chartFrame t c y v⟫_ℝ) K := by
    simp_rw [chartFrame_apply]
    exact (continuousOn_inner_frame (t := t) v).comp (c.continuousOn_symm.mono hKt)
      (mapsTo_iff_image_subset.2 ht)
  obtain ⟨W, hW⟩ := hwK
  obtain ⟨B, hB⟩ := (hK.bddAbove_image hf).exists_ge 0
  have hmeas : AEStronglyMeasurable (chartPairing u t c w v) (ν.restrict K) :=
    (integrableOn_chartPairing u hμ hw hw0 hK hKt ht v).aestronglyMeasurable
  have hint : IntegrableOn (fun y ↦ w y • ⟪u (c.symm y), u (c.symm y)⟫_ℝ) K ν :=
    (c.integrableOn_target_smul_comp_symm hμ hw hw0
      (LpSection.integrable_inner u u).integrableOn).mono_set hKt
  refine (memLp_two_iff_integrable_sq hmeas).2 <|
    (hint.const_mul (W * B)).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hKt hw0, hW] with y hy hwy hWy
  set a := u (c.symm y)
  set b := chartFrame t c y v
  have hBy : ⟪b, b⟫_ℝ ≤ B := hB.2 _ ⟨y, hy, rfl⟩
  have h₁ : ⟪a, b⟫_ℝ * ⟪a, b⟫_ℝ ≤ ⟪a, a⟫_ℝ * B :=
    (real_inner_mul_inner_self_le a b).trans
      (mul_le_mul_of_nonneg_left hBy real_inner_self_nonneg)
  have h₂ : w y * w y ≤ W * w y := mul_le_mul_of_nonneg_right hWy hwy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), chartPairing, smul_eq_mul]
  calc (w y * ⟪a, b⟫_ℝ) ^ 2 = w y * w y * (⟪a, b⟫_ℝ * ⟪a, b⟫_ℝ) := by ring
    _ ≤ W * w y * (⟪a, a⟫_ℝ * B) :=
      mul_le_mul h₂ h₁ (mul_self_nonneg _) (mul_nonneg (hwy.trans hWy) hwy)
    _ = W * B * (w y * ⟪a, a⟫_ℝ) := by ring

include hct

/-- The chart reading of the pairing with `u` is locally integrable on the chart target. -/
private theorem locallyIntegrableOn_chartPairing (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    LocallyIntegrableOn (chartPairing u t c w v) c.target ν := by
  have := I.locallyCompactSpace
  exact (locallyIntegrableOn_iff c.open_target.isLocallyClosed).2 fun _ hKt hK ↦
    integrableOn_chartPairing u hμ hw hw0 hK hKt
      ((image_mono hKt).trans (c.symm_image_target_eq_source.le.trans hct)) v

/-- The complex-valued integrand representing the component of `testPairing u` along `v` is
locally integrable on the chart target with respect to the reference measure `ν`. This estimate
only needs a `C¹` manifold with corners, a linear trivialization over the chart source and a
homeomorphism of open sets. -/
theorem locallyIntegrableOn_chartComponent_testPairing
    (v : E [⋀^Fin k]→L[ℝ] ℝ) :
    LocallyIntegrableOn (fun y ↦
      ((w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
        (t.symmL ℝ (c.symm y) v)⟫_ℝ : ℝ) : ℂ)) c.target ν := by
  simp_rw [← chartPairing_apply]
  exact Complex.ofRealCLM.locallyIntegrableOn_comp
    (locallyIntegrableOn_chartPairing u hct hμ hw hw0 v)

end Integrability

end LinearFrame

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

section ContinuousMetric

variable [IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-! ### The linear pairing with test forms -/

section LinearPairing

variable (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)

/-- The pairing `β ↦ ⟪u, β⟫` of an `L²` form with the bundle tests of the bundle of forms, as a
linear functional. -/
private def testPairingₗ :
    BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →ₗ[ℝ]
      ℝ :=
  (innerSL ℝ u).toLinearMap ∘ₗ compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ
    (BundleTest.toCompactlySupportedForms M k).toLinearMap

variable (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))

/-- The pairing of `u` with a test form `β` is the `L²` inner product of `u` with the class of
`β`. -/
private theorem testPairingₗ_eq_inner :
    testPairingₗ u β = ⟪u, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (BundleTest.toCompactlySupportedForms M k β)⟫_ℝ := by
  rw [testPairingₗ, LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearEquiv.coe_toLinearMap, innerSL_apply_apply]

/-- The pointwise inner product of `u` with the `L²` class of a test form `β` is a.e. the
pointwise inner product of `u` with `β`. -/
private theorem inner_toL2Form_toCompactlySupportedForms_ae_eq :
    (fun x ↦ ⟪u x, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
        (BundleTest.toCompactlySupportedForms M k β) x⟫_ℝ) =ᵐ[riemannianVolume
          𝓘(ℝ, CoordinateSpace n) M]
      fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ := by
  filter_upwards [compactlySupportedForms.coeFn_toL2Form
    (BundleTest.toCompactlySupportedForms M k β)] with x hx
  rw [hx, BundleTest.toCompactlySupportedForms_apply]

/-- The pointwise inner product of `u` with a test form `β` is integrable. -/
private theorem integrable_inner_bundleTest :
    Integrable (fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
  (LpSection.integrable_inner u _).congr (inner_toL2Form_toCompactlySupportedForms_ae_eq u β)

/-- The pairing of `u` with a test form `β` is `∫ ⟨u x, β x⟩ d(vol_g)`. -/
private theorem testPairingₗ_apply :
    testPairingₗ u β = ∫ x, ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ
      ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [testPairingₗ_eq_inner, LpSection.inner_def]
  exact integral_congr_ae (inner_toL2Form_toCompactlySupportedForms_ae_eq u β)

end LinearPairing

variable [T2Space M] (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)

section Chart

variable {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
  (hct : c.source ⊆ t.baseSet) {w : CoordinateSpace n → ℝ}

section Weighted

variable {ν : Measure (CoordinateSpace n)}
  (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
    (ν.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
  (hw : AEMeasurable w (ν.restrict c.target))
  (hw0 : ∀ᵐ y ∂ν.restrict c.target, 0 ≤ w y)

/-! ### Test forms extended from a chart -/

section ChartTests

include hμ hw hw0

/-- The pairing in a chart: let `μ = vol_g` read in a smooth chart `c` as `w(y) dν(y)` on
the chart target. Pairing `u` with the test function `φ` extended through `c` and a frame `t` gives
`∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ (φ y)⟫ dν(y)`. -/
private theorem testPairingₗ_chartTestCLM
    (φ : 𝓓(⟨c.target, c.open_target⟩, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) :
    testPairingₗ u (t.chartTestCLM c hc hct φ) =
      ∫ y in c.target, w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
        (t.symmL ℝ (c.symm y) (φ y))⟫_ℝ ∂ν := by
  set G : M → ℝ := fun x ↦ ⟪u x, WithFiberMetric.toWithFiberMetric _ x
    (t.chartTestCLM c hc hct φ x)⟫_ℝ
  have hG : AEStronglyMeasurable G (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) :=
    (integrable_inner_bundleTest u _).aestronglyMeasurable
  rw [testPairingₗ_apply, c.integral_eq_setIntegral_target_smul hμ hw hw0
    (c.aestronglyMeasurable_comp_symm_map_iff.2 hG.restrict)
    (ae_of_all _ fun x hx ↦ by
      simp only [G, t.chartTestCLM_apply_of_notMem c hc hct φ hx, map_zero, inner_zero_right])]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y hy ↦ ?_
  simp only [smul_eq_mul, G, t.chartTestCLM_apply_of_mem c hc hct φ (c.map_target hy),
    c.right_inv hy]

/-- The pairing with the extension of a scalar test function `ψ` times a vector `v` of the model
fibre is the integral of `ψ` against the chart reading of the pairing along `v`. -/
private theorem testPairingₗ_chartTestCLM_postcompCLM
    (ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    testPairingₗ u (t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) =
      ∫ y in c.target, ψ y * chartPairing u t c w v y ∂ν := by
  rw [testPairingₗ_chartTestCLM u hc hct hμ hw hw0]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y _ ↦ ?_
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, map_smul, inner_smul_right, chartPairing,
    chartFrame_apply]
  ring

/-- The pairing with the extension of a scalar test function `ψ` times `v` is the distribution of
the chart reading of the pairing along `v`, evaluated at `ψ`. -/
private theorem testPairingₗ_chartTestCLM_postcompCLM_eq_ofFun
    (ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    testPairingₗ u (t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ)) =
      Distribution.ofFun ⟨c.target, c.open_target⟩ (chartPairing u t c w v) ν ⊤ ψ := by
  rw [Distribution.ofFun_apply (locallyIntegrableOn_chartPairing u hct hμ hw hw0 v),
    testPairingₗ_chartTestCLM_postcompCLM u hc hct hμ hw hw0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.target)
      (f := fun y ↦ ψ y • chartPairing u t c w v y) fun y hy ↦ by simp [ψ.zero_on_compl hy]]
  simp

end ChartTests

/-! ### Continuity and linearity of the distribution -/

/-- In each chart, pairing with an `L²` form is a finite sum of regular distributions applied
to scalar test functions. Use the chart pushforward itself as reference measure, so the weight
is one and continuity needs no derivatives of the metric. -/
private theorem continuous_testPairingₗ : Continuous (testPairingₗ u) := by
  set V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x
  set F := CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ
  -- The bundle test topology is the compactly supported topology in the preferred frames.
  refine (ContMDiffSection.continuous_compactlySupportedTopology_iff_chartTestSection
    (fun x : M ↦ trivializationAt F V x) (fun x ↦ ⟨_, (trivializationAt F V x).open_baseSet⟩)
    (fun _ ↦ subset_rfl) (fun x ↦ ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩)
    (testPairingₗ u ∘ₗ (BundleTest.ofCompactlySupported _ _ _).toLinearMap)).2 ?_
  intro t _ c hc hct
  let ν := ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c
  have hν : ν = (ν.restrict c.target).withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ) := by
    simp only [ENNReal.ofReal_one, withDensity_const, one_smul]
    exact OpenPartialHomeomorph.map_restrict_source_eq_restrict_map_restrict_source
      (e := c) (e₁ := c) subset_rfl (Set.eqOn_refl _ _) _
  let b := Module.finBasis ℝ F
  have heq : ⇑(testPairingₗ u) ∘ t.chartTestCLM c hc hct = fun φ ↦ ∑ j,
      Distribution.ofFun ⟨c.target, c.open_target⟩ (chartPairing u t c 1 (b j)) ν ⊤
        (TestFunction.postcompCLM (LinearMap.toContinuousLinearMap (b.coord j)) φ) := by
    funext φ
    conv_lhs => rw [Function.comp_apply, ← TestFunction.sum_postcompCLM_toSpanSingleton_coord b φ]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact testPairingₗ_chartTestCLM_postcompCLM_eq_ofFun u hc hct (w := 1) hν
      aemeasurable_const (ae_of_all _ fun _ ↦ zero_le_one) _ _
  have hext : (BundleTest.ofCompactlySupported _ _ _) ∘ t.chartTestSection (n := ⊤) c hc hct =
      ⇑(t.chartTestCLM c hc hct) := by
    funext φ
    exact BundleTest.ext fun x ↦ by simp only [Function.comp_apply,
      BundleTest.coe_ofCompactlySupported, Trivialization.coe_chartTestCLM]
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_assoc, hext, heq]
  exact continuous_finsetSum _ fun j _ ↦
    (Distribution.ofFun _ _ ν ⊤).continuous.comp (TestFunction.postcompCLM _).continuous

/-- **The pairing of an `L²` form with test forms.** An `L²` `k`-form `u` acts on the bundle tests
`β` of the bundle of `k`-forms, the compactly supported smooth `k`-forms, by
`β ↦ ⟪u, β⟫ = ∫ ⟨u x, β x⟩ d(vol_g)`. This continuous functional is the distribution that `u`
defines through the metric. -/
def testPairing :
    BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L_c[ℝ]
      ℝ :=
  { testPairingₗ u with cont := continuous_testPairingₗ u }

section Evaluation

variable (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))

/-- Evaluation of the continuous pairing agrees with its underlying linear pairing. -/
private theorem testPairing_apply_eq_testPairingₗ : testPairing u β = testPairingₗ u β :=
  rfl

/-- The pairing of `u` with a test form `β` is `∫ ⟨u x, β x⟩ d(vol_g)`. -/
theorem testPairing_apply :
    testPairing u β = ∫ x, ⟪u x, WithFiberMetric.toWithFiberMetric _ x (β x)⟫_ℝ
      ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M :=
  (testPairing_apply_eq_testPairingₗ u β).trans (testPairingₗ_apply u β)

/-- The pairing of `u` with a test form `β` is the `L²` inner product of `u` with the class of
`β`. -/
theorem testPairing_eq_inner :
    testPairing u β = ⟪u, compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (BundleTest.toCompactlySupportedForms M k β)⟫_ℝ :=
  (testPairing_apply_eq_testPairingₗ u β).trans (testPairingₗ_eq_inner u β)

end Evaluation

/-- The pairing with test forms is additive in the `L²` form. -/
theorem testPairing_add (v : L2Form 𝓘(ℝ, CoordinateSpace n) M k) :
    testPairing (u + v) = testPairing u + testPairing v := by
  ext β
  simp only [add_apply, testPairing_eq_inner, inner_add_left]

/-- The pairing of the zero `L²` form with test forms vanishes. -/
@[simp]
theorem testPairing_zero : testPairing (0 : L2Form 𝓘(ℝ, CoordinateSpace n) M k) = 0 := by
  ext β
  simp only [testPairing_eq_inner, inner_zero_left, zero_apply]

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

/-! ### Chart components as regular distributions -/

section Components

include hμ hw hw0

/-- The pairing of `u` with a test form extended through a chart: let the Riemannian volume read
in a smooth chart `c` as `w(y) dν(y)` on the chart target with `w` a.e. measurable and
nonnegative almost everywhere. Let `t` be a frame over the chart source. The pairing
with a test function `φ` extended through `c` and `t` is
`∫_{c.target} w(y) ⟪u(c⁻¹ y), t⁻¹ φ(y)⟫ dν(y)`. -/
theorem testPairing_chartTestCLM
    (φ : 𝓓(⟨c.target, c.open_target⟩, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) :
    testPairing u (t.chartTestCLM c hc hct φ) =
      ∫ y in c.target, w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
        (t.symmL ℝ (c.symm y) (φ y))⟫_ℝ ∂ν :=
  (testPairing_apply_eq_testPairingₗ u _).trans (testPairingₗ_chartTestCLM u hc hct hμ hw hw0 φ)

/-- If the volume in the chart `c` is given by an a.e. measurable, a.e. nonnegative density
`w` with respect to `ν`, the component along `v` in the frame `t` is the regular distribution of
`y ↦ w(y) ⟪u(c⁻¹ y), t⁻¹ v⟫` for `ν`. -/
theorem chartComponent_testPairing (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    t.chartComponent c hc hct (testPairing u) v =
      Distribution.ofFun ⟨c.target, c.open_target⟩ (fun y ↦
        ((w y * ⟪u (c.symm y), WithFiberMetric.toWithFiberMetric _ (c.symm y)
          (t.symmL ℝ (c.symm y) v)⟫_ℝ : ℝ) : ℂ)) ν ⊤ := by
  simp_rw [← chartPairing_apply]
  have hP := locallyIntegrableOn_chartPairing u hct hμ hw hw0 v
  refine Eq.trans ?_ (Distribution.mapCLM_ofFun (Ω := ⟨c.target, c.open_target⟩)
    Complex.ofRealCLM hP)
  ext φ
  rw [Bundle.Trivialization.chartComponent_apply, testPairing_apply_eq_testPairingₗ,
    Distribution.mapCLM_apply]
  exact congrArg Complex.ofReal
    (testPairingₗ_chartTestCLM_postcompCLM_eq_ofFun u hc hct hμ hw hw0 φ v)

end Components

/-! ### Local square integrability -/

/-- **`L²` forms are locally `H⁰`.** On a manifold modelled on `ℝⁿ` with a continuous Riemannian
metric, the functional `β ↦ ⟪u, β⟫` on test forms of an `L²` form `u` is `H⁰` near every point. In
a chart, its components are the products of `u` with the chart density and a smooth frame, which
are square integrable near every point of the chart target. -/
theorem isLocallySobolevAt_zero_testPairing (x : M) :
    BundleTest.IsLocallySobolevAt 0 (testPairing u) x := by
  let c := chartAt (CoordinateSpace n) x
  have hxc := mem_chart_source (CoordinateSpace n) x
  have hc := contMDiffOn_chart (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)
  have hcs := contMDiffOn_chart_symm (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)
  have hct := (trivializationAt_differentialForm_baseSet (I := 𝓘(ℝ, CoordinateSpace n))
    (ι := Fin k) (F := ℝ) x).ge
  have hd := (isPositiveDensityMeasure_riemannianVolume (I := 𝓘(ℝ, CoordinateSpace n))
    (M := M)).exists_density x volume
  rw [extChartAt_modelWithCornersSelf_eq] at hd
  obtain ⟨w, hwc, hw0, hμ⟩ := hd
  have hw := hwc.aemeasurable (μ := volume) c.open_target.measurableSet
  have hw0 := ae_restrict_of_forall_mem (μ := volume) c.open_target.measurableSet
    fun y hy ↦ (hw0 y hy).le
  refine (BundleTest.isLocallySobolevAt_iff _ hc hcs hct hxc).2 fun v ↦ ?_
  rw [chartComponent_testPairing u hc hct hμ hw hw0 v]
  simp_rw [← chartPairing_apply]
  obtain ⟨K, hK, hxK, hKt⟩ := exists_compact_subset c.open_target (c.map_source hxc)
  obtain ⟨W, hW⟩ := hK.bddAbove_image (hwc.mono hKt)
  have hwK : ∀ᵐ y ∂volume.restrict K, w y ≤ W :=
    ae_restrict_of_forall_mem hK.measurableSet fun y hy ↦ hW ⟨y, hy, rfl⟩
  have hL2 := (memLp_chartPairing u hμ hw hw0 hK hKt
    ((image_mono hKt).trans (c.symm_image_target_eq_source.le.trans hct)) ⟨W, hwK⟩ v).mono_measure
      (Measure.restrict_mono interior_subset le_rfl)
  have h := (Distribution.isLocallySobolevAt_ofFun_iff_exists_wkp
    (Ω := ⟨c.target, c.open_target⟩) 0
    (locallyIntegrableOn_chartPairing u hct hμ hw hw0 v)).2
    ⟨⟨interior K, isOpen_interior⟩, hxK, interior_subset.trans hKt, hL2.toLp _, by
      rw [TauCeti.Wkp.value_zero]
      exact hL2.coeFn_toLp⟩
  simpa using h

end Weighted

variable (hμ : ((riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict c.source).map c =
    (volume.restrict c.target).withDensity fun y ↦ ENNReal.ofReal (w y))
  (hw : AEMeasurable w (volume.restrict c.target))
  (hw0 : ∀ᵐ y ∂volume.restrict c.target, 0 ≤ w y)

/-! ### Recovering a smooth representative from the chart components -/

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
  let Ω' : TopologicalSpace.Opens (CoordinateSpace n) := ⟨U ∩ c.target, hUt⟩
  have hΩ' : Ω' ≤ ⟨c.target, c.open_target⟩ := inter_subset_right
  have hP := locallyIntegrableOn_chartComponent_testPairing u hct hμ hw hw0 v
  simp_rw [← chartPairing_apply] at hP
  have hf' : LocallyIntegrableOn f Ω' volume :=
    (hf.continuousOn.mono inter_subset_left).locallyIntegrableOn hUt.measurableSet
  -- On `U ∩ c.target`, the component of the pairing is the regular distribution of `f`.
  have hres : (Distribution.restrictCLM (t.chartComponent c hc hct (testPairing u) v) :
      𝓓'(Ω', ℂ)) = Distribution.ofFun Ω' f volume ⊤ := by
    ext φ
    rw [Distribution.restrictCLM_apply, Distribution.ofFun_apply hf', hT,
      TestFunction.coe_monoCLM_of_le le_rfl hΩ']
    rw [TestFunction.coe_monoCLM_of_le le_rfl hΩ']
    exact φ.tsupport_subset.trans inter_subset_left
  rw [chartComponent_testPairing u hc hct hμ hw hw0] at hres
  simp_rw [← chartPairing_apply,
    Distribution.restrictCLM_ofFun hΩ' hP] at hres
  filter_upwards [Distribution.ofFun_injective (hP.mono_set hΩ') hf' hres] with y hy
  simpa using congrArg Complex.re hy

end Chart

end ContinuousMetric

variable
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- Use the continuity of the smooth metric for the volume and the `L²` pairing. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRegularity :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

section SmoothFrame

variable {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  {w : CoordinateSpace n → ℝ}

variable (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
  (hct : c.source ⊆ t.baseSet)

include hcs hct

/-- A smooth section paired with a frame vector gives a smooth function on the chart target. -/
private theorem contDiffOn_inner_chartFrame
    {α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
      𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) z (α z)) c.source)
    (v : CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ ⟪WithFiberMetric.toWithFiberMetric
      (formMetric 𝓘(ℝ, CoordinateSpace n) M k) (c.symm y) (α (c.symm y)), chartFrame t c y v⟫_ℝ)
      c.target := by
  simp_rw [chartFrame_apply, WithFiberMetric.inner_toWithFiberMetric, formMetric_inner]
  exact ((hα.alternatingFormInner_bundle
    (t.contMDiffOn_section_symmL hct (contMDiffOn_const (c := v)))).comp hcs
      c.mapsTo_symm).contDiffOn

/-- The weighted Gram form is smooth on the chart target. -/
private theorem contDiffOn_chartGram (hwc : ContDiffOn ℝ ∞ w c.target) :
    ContDiffOn ℝ ∞ (chartGram t c w) c.target := by
  refine contDiffOn_clm_apply.2 fun p ↦ contDiffOn_pi.2 fun i ↦ ?_
  simp_rw [chartGram_apply]
  refine hwc.mul ((contDiffOn_inner_chartFrame hcs hct
    (t.contMDiffOn_section_symmL hct (contMDiffOn_const (c := p)))
      (Module.finBasis ℝ (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) i)).congr fun y _ ↦ ?_)
  rw [chartFrame_apply]

end SmoothFrame

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)

section Chart

variable {t : Trivialization (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (π (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))}
  [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
  (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
  (hct : c.source ⊆ t.baseSet)

include hcs in
/-- **Local smoothness in a chart.** If every component of the pairing with `u` in the chart `c`
and the frame `t` is smooth near `c x`, then near `x` the form `u` agrees almost everywhere with a
smooth section of the bundle of `k`-forms. -/
private theorem exists_contMDiffOn_ae_eq_of_forall_notMem_singularSupport
    {x : M} (hx : x ∈ c.source)
    (h : ∀ v, c x ∉ Distribution.singularSupport (t.chartComponent c hc hct (testPairing u) v)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ,
        ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
          𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) z (α z)) U ∧
        ∀ᵐ z ∂(riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict U,
          u z = WithFiberMetric.toWithFiberMetric _ z (α z) := by
  obtain ⟨w, hwc, hpos, hμ⟩ :=
    hasSmoothPositiveDensity_riemannianVolume.exists_map_restrict_source_eq_withDensity
      (c.mem_maximalAtlas_of_contMDiffOn hc hcs)
  have hw : AEMeasurable w (volume.restrict c.target) :=
    hwc.continuousOn.aemeasurable c.open_target.measurableSet
  have hw0 := ae_restrict_of_forall_mem (μ := volume) c.open_target.measurableSet
    fun y hy ↦ (hpos y hy).le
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
  have hinv := (contDiffOn_chartGram hcs hct hwc).clm_inverse fun y hy ↦
    isInvertible_chartGram (hct (c.map_target hy)) (hpos y hy).ne'
  have hA : ContDiffOn ℝ ∞ A U' :=
    (hinv.mono hU't).clm_apply
      (contDiffOn_pi.2 fun i ↦ (hf i).mono (inter_subset_right.trans (iInter_subset _ i)))
  have hAe : ∀ᵐ y ∂volume.restrict c.target, y ∈ U' →
      u (c.symm y) =
        WithFiberMetric.toWithFiberMetric _ (c.symm y) (t.symmL ℝ (c.symm y) (A y)) :=
    ae_restrict_of_ae <| (ae_all_iff.2 fun i ↦ (ae_restrict_iff' (hUo i).measurableSet).1
      (hae i)).mono fun y hy hyU ↦ by
        rw [← chartFrame_apply]
        exact apply_chart_symm_eq_chartFrame_inverse_chartGram u (hct (c.map_target hyU.1))
          (hpos y hyU.1).ne' fun i ↦ hy i (mem_iInter.1 hyU.2 i)
  set W := c.source ∩ c ⁻¹' U'
  have hWo : IsOpen W := c.isOpen_inter_preimage hU'o
  have hWs : W ⊆ t.baseSet := inter_subset_left.trans hct
  refine ⟨W, hWo, ⟨hx, c.map_source hx, mem_iInter.2 hxU⟩, fun z ↦ t.symmL ℝ z (A (c z)), ?_, ?_⟩
  · exact t.contMDiffOn_section_symmL hWs (hA.contMDiffOn.comp (hc.mono inter_subset_left)
      fun z hz ↦ hz.2)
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

end Chart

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
  have hxc := mem_chart_source (CoordinateSpace n) x
  have hc := contMDiffOn_chart (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)
  have hcs := contMDiffOn_chart_symm (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (x := x)
  have hct := (trivializationAt_differentialForm_baseSet (I := 𝓘(ℝ, CoordinateSpace n))
    (ι := Fin k) (F := ℝ) x).ge
  obtain ⟨U, hUo, hxU, α, hα, hae⟩ := exists_contMDiffOn_ae_eq_of_forall_notMem_singularSupport u
    hc hcs hct hxc
    ((BundleTest.notMem_singularSupport_iff _ hc hcs hct hxc).1 hx)
  exact ⟨U, hUo.mem_nhds hxU, α, hα, hae⟩

/-- **An `L²` form that is smooth near a point is smooth there as a distribution.** If near `x`
the `L²` form `u` agrees almost everywhere with a smooth section `α` of the bundle of `k`-forms,
then `x` lies outside the singular support of the functional `β ↦ ⟪u, β⟫` on test forms. This is
the converse of
`TauCeti.L2Form.exists_contMDiffOn_ae_eq_of_notMem_singularSupport_testPairing`. -/
theorem notMem_singularSupport_testPairing_of_ae_eq {x : M} {U : Set M} (hU : U ∈ 𝓝 x)
    {α : (z : M) → TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod
      𝓘(ℝ, CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) z (α z)) U)
    (hae : ∀ᵐ z ∂(riemannianVolume 𝓘(ℝ, CoordinateSpace n) M).restrict U,
      u z = WithFiberMetric.toWithFiberMetric _ z (α z)) :
    x ∉ BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing u) := by
  -- Choose the chart inside `U` so that its components are smooth on the whole target.
  set t := trivializationAt (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) z [⋀^Fin k]→L[ℝ] Trivial M ℝ z) x
  obtain ⟨c, he, hxc, hsub⟩ :=
    OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset (I := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (t.open_baseSet.inter isOpen_interior)
      ⟨FiberBundle.mem_baseSet_trivializationAt' x, mem_interior_iff_mem_nhds.2 hU⟩
  have hcU : c.source ⊆ U := hsub.trans (inter_subset_right.trans interior_subset)
  have hct : c.source ⊆ t.baseSet := hsub.trans inter_subset_left
  obtain ⟨w, hwc, hw0, hμ⟩ :=
    hasSmoothPositiveDensity_riemannianVolume.exists_map_restrict_source_eq_withDensity he
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hw : AEMeasurable w (volume.restrict c.target) :=
    hwc.continuousOn.aemeasurable c.open_target.measurableSet
  have hw0 := ae_restrict_of_forall_mem (μ := volume) c.open_target.measurableSet
    fun y hy ↦ (hw0 y hy).le
  -- Each component is integration against a function smooth on the chart target.
  refine (BundleTest.notMem_singularSupport_iff _ hc hcs hct hxc).2 fun v ↦ ?_
  have heq := (chartPairing_ae_eq_of_ae_eq u (t := t) hμ hw hw0
    hcU hae v).fun_comp Complex.ofReal
  rw [chartComponent_testPairing u hc hct hμ hw hw0]
  simp_rw [← chartPairing_apply]
  rw [Distribution.ofFun_congr_ae heq, Distribution.singularSupport_ofFun_eq_empty]
  · simp
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hwc.mul
      (contDiffOn_inner_chartFrame hcs hct (hα.mono hcU) v))

/-! ### Global smooth representatives -/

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

/-- **An `L²` form is smooth exactly when it is smooth as a distribution.** On a manifold modelled
on `ℝⁿ` with a smooth Riemannian metric, the functional `β ↦ ⟪u, β⟫` on test forms has empty
singular support exactly when the `L²` form `u` agrees almost everywhere with a smooth `k`-form. -/
theorem singularSupport_testPairing_eq_empty_iff :
    BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) (testPairing u) = ∅ ↔
      ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  ⟨exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty u, fun ⟨α, hα⟩ ↦
    Set.eq_empty_of_forall_notMem fun _ ↦ notMem_singularSupport_testPairing_of_ae_eq u
      Filter.univ_mem α.contMDiff.contMDiffOn (by rwa [Measure.restrict_univ])⟩

end TauCeti.L2Form
