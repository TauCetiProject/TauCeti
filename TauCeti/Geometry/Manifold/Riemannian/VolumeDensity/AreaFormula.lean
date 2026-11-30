/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.FrozenChart
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import Mathlib.Analysis.Convex.Measure
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.Instances.ENNReal

/-!
# The Riemannian area formula

The Riemannian Jacobian, weighted by an almost everywhere measurable function on the source,
integrates to the
normalized Hausdorff integral of the weighted fiber sums. With weight one the fiber sums are the
extended fiber cardinalities. Locally one compares both the Riemannian distance and the Jacobian
to their Euclidean counterparts using the tangent norm at the chart center.

For a map injective on its carrier, every fiber has at most one point, so the area formula
identifies the pushforward of the Jacobian density on the carrier with normalized Hausdorff
measure, in the dimension of the source, restricted to the image. Lower integrals, integrability
and scalar or vector-valued Bochner integrals over the image are therefore computed on the
parameter domain, weighting the pulled-back integrand by the Riemannian Jacobian.

## Main results

* `OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum`: the weighted area
  formula for a locally Lipschitz map on a null-measurable subset of an open set.
* `OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard`: the area formula with
  multiplicity.
* `LocallyLipschitzOn.aemeasurable_tsum_fiber_of_isOpen`: the weighted fiber sums are almost
  everywhere measurable for normalized Hausdorff measure.
* `OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_ae_eq_interior`,
  `OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard_of_ae_eq_interior`,
  `LocallyLipschitzOn.aemeasurable_tsum_fiber_of_ae_eq_interior`: the same results on a carrier
  that agrees almost everywhere with its interior.
* `OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_convex`,
  `OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard_of_convex`,
  `LocallyLipschitzOn.aemeasurable_tsum_fiber_of_convex`: the same results on a convex carrier.
* `OrthonormalBasis.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict`:
  an injective locally Lipschitz map pushes the Jacobian density on a null-measurable carrier
  to normalized Hausdorff measure, in the dimension of the source, restricted to the image.
* `OrthonormalBasis.setLIntegral_euclideanHausdorffMeasure_image_eq`,
  `OrthonormalBasis.integrableOn_euclideanHausdorffMeasure_image_iff`,
  `OrthonormalBasis.setIntegral_euclideanHausdorffMeasure_image_eq`: the corresponding change of
  variables for lower integrals, integrability and Bochner integrals over the image.
* The `_of_ae_eq_interior` forms of these four results, on a carrier that agrees almost
  everywhere with its interior and where the map is locally Lipschitz.

## Implementation notes

The injective results specialize
`OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard`, counting fibers by
`Set.InjOn.encard_inter_preimage_singleton`. The image of a measurable carrier is measurable by
the charted Lusin–Souslin theorem `MeasurableSet.image_of_continuousOn_injOn_chartedSpace`, and
the map is a measurable embedding of the carrier by
`ContinuousOn.measurableEmbedding_chartedSpace`. Measures and integrals are transported by
`MeasureTheory.Measure.map_withDensity_eq_restrict_image` and
`MeasureTheory.setIntegral_image_eq_of_map_withDensity`, following the equal-dimensional
Riemannian volume results `Module.Basis.map_withDensity_riemannianJacobian_of_injOn`,
`Module.Basis.restrict_map_withDensity_riemannianJacobian_of_injOn` and
`Module.Basis.setIntegral_riemannianVolume_image_of_injOn`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §3.2 (the area formula, including
  maps into Riemannian manifolds, and its injective case).
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the area formula).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Bundle ENNReal Manifold NNReal Topology

namespace TauCeti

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
weighted fiber sum and the integral of the weighted Riemannian Jacobian compare with constants
arbitrarily close to one. -/
private theorem _root_.OrthonormalBasis.exists_open_riemannian_area_comparison {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) (p : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ (f : F → M) (O s : Set F) (K : ℝ≥0) (w : F → ℝ≥0∞),
      IsOpen O → NullMeasurableSet s volume → s ⊆ O → MapsTo f O U → LipschitzOnWith K f O →
      AEMeasurable w (volume.restrict s) →
      let d := Module.finrank ℝ F
      let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * w x
      let N := fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x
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
  have hrReal : (1 : ℝ) < r := hr
  obtain ⟨U₃, hU₃, hp₃, h₃⟩ :=
    b.exists_open_riemannianJacobian_le_mul_normDet_extChartAt_tangentSpace
      (I := I) p hrReal
  let U := U₁ ∩ U₂ ∩ U₃ ∩ (extChartAt I p).source
  have hU : IsOpen U := ((hU₁.inter hU₂).inter hU₃).inter (isOpen_extChartAt_source p)
  have hpU : p ∈ U := ⟨⟨⟨hp₁, hp₂⟩, hp₃⟩, by simp⟩
  have hU₁' : U ⊆ U₁ := fun _ h ↦ h.1.1.1
  have hj : LipschitzOnWith r j U := by
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₁.mono hU₁'
  have hij : LeftInvOn i j U := by
    intro y hy
    simp only [i, j, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I p).left_inv hy.2
  have hi : LipschitzOnWith r i (j '' U) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hij hy, hij hz]
    simpa only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, T, Function.comp_def] using
      h₂ y hy.1.1.2 z hz.1.1.2
  refine ⟨U, hU, hpU, fun f O s K w hO hs hsO hfU hf hw ↦ ?_⟩
  let _ : MeasurableSpace (TangentSpace I p) := borel _
  let _ : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  refine hf.lintegral_tsum_fiber_comparison_of_biLipschitz hO hs hsO
    hU.measurableSet.nullMeasurableSet hfU hj hi hij hw ((ae_restrict_mem₀ hs).mono fun x hx ↦ ?_)
  have hfc := (hf.continuousOn x (hsO hx)).continuousAt (hO.mem_nhds (hsO hx))
  obtain ⟨h₄, h₅⟩ := h₃ f x hfc (hfU (hsO hx)).1.2
  have hE : ENNReal.ofReal ((r : ℝ) ^ Module.finrank ℝ F) = (r : ℝ≥0∞) ^ Module.finrank ℝ F := by
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hdeq : fderiv ℝ (j ∘ f) x = fderiv ℝ (T.symmL ℝ p ∘ extChartAt I p ∘ f) x := by
    simp only [j, ← ContinuousLinearEquiv.coe_coe A, hAeq, Function.comp_def]
  rw [hdeq, ← hE, ← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _),
    ← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg r) _)]
  exact ⟨ENNReal.ofReal_le_ofReal h₄, ENNReal.ofReal_le_ofReal h₅⟩

/-- On a null-measurable subset of an open set where a map is locally Lipschitz, the weighted
fiber sums are almost everywhere measurable, and their Hausdorff integral compares with the
weighted Riemannian Jacobian integral with any constant larger than one. -/
private theorem _root_.OrthonormalBasis.riemannian_area_comparison {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} {w : F → ℝ≥0∞}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hw : AEMeasurable w (volume.restrict s)) {r : ℝ≥0} (hr : 1 < r) :
    let d := Module.finrank ℝ F
    let J := fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * w x
    let N := fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x
    AEMeasurable N μHE[d] ∧
    (∫⁻ y, N y ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ x in s, J x) ∧
    (∫⁻ x in s, J x) ≤ (r : ℝ≥0∞) ^ (d + d) * (∫⁻ y, N y ∂μHE[d]) := by
  refine MeasureTheory.tsum_fiber_comparison_of_forall_mem_exists_isOpen hs
    (HereditarilyLindelofSpace.isLindelof s) fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hchart⟩ := b.exists_open_riemannian_area_comparison (I := I) (f x) hr
  obtain ⟨K, W, hW, hK⟩ := hf (hsO hx)
  have hOmem : O ∈ 𝓝 x := hO.mem_nhds (hsO hx)
  rw [nhdsWithin_eq_nhds.mpr hOmem] at hW
  have hfc := (hf.continuousOn x (hsO hx)).continuousAt hOmem
  obtain ⟨P, hP, hPopen, hxP⟩ := mem_nhds_iff.1 (inter_mem hW (hfc (hU.mem_nhds hxU)))
  exact ⟨P, hPopen, hxP, fun t htP ht ↦ hchart f P t K w hPopen ht
    (htP.trans inter_subset_right) (fun _ h ↦ (hP h).2) (hK.mono fun _ h ↦ (hP h).1)
    (hw.mono_measure (Measure.restrict_mono (htP.trans inter_subset_left) le_rfl))⟩

include I in
/-- On a null-measurable subset of an open set where a map from a finite-dimensional inner
product space to a Riemannian manifold is locally Lipschitz, the weighted fiber sums of an almost
everywhere measurable weight are almost everywhere measurable for normalized Hausdorff measure in
the dimension of the source. -/
theorem _root_.LocallyLipschitzOn.aemeasurable_tsum_fiber_of_isOpen {f : F → M} {O s : Set F}
    {w : F → ℝ≥0∞} (hf : LocallyLipschitzOn O f) (hO : IsOpen O)
    (hs : NullMeasurableSet s volume) (hsO : s ⊆ O) (hw : AEMeasurable w (volume.restrict s)) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) μHE[Module.finrank ℝ F] :=
  ((stdOrthonormalBasis ℝ F).riemannian_area_comparison (I := I) hO hf hs hsO hw
    (r := 2) one_lt_two).1

/-- **Weighted Riemannian area formula.** A locally Lipschitz map on an open subset of a
finite-dimensional inner product space has a weighted Riemannian Jacobian integral on every
null-measurable subset of its domain. For an almost everywhere measurable weight, that integral
equals the normalized Hausdorff integral of the weighted fiber sums, in the dimension of the
source. -/
theorem _root_.OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    {w : F → ℝ≥0∞} (hO : IsOpen O) (hf : LocallyLipschitzOn O f)
    (hs : NullMeasurableSet s volume) (hsO : s ⊆ O) (hw : AEMeasurable w (volume.restrict s)) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * w x) =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[Module.finrank ℝ F] := by
  let d := Module.finrank ℝ F
  apply le_antisymm <;> refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul (d + d) fun r hr ↦ ?_
  all_goals
    have happrox := (b.riemannian_area_comparison (I := I) hO hf hs hsO hw
      (r := r.toNNReal) (Real.one_lt_toNNReal.2 hr)).2
    rw [ENNReal.ofReal]
  exacts [happrox.2, happrox.1]

/-- **Riemannian area formula with multiplicity.** A locally Lipschitz map on an open subset
of a finite-dimensional inner product space has a Riemannian Jacobian integral on every
null-measurable subset of its domain. That integral equals the normalized Hausdorff integral of
the extended cardinalities of the corresponding fibers, in the dimension of the source. -/
theorem _root_.OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume)
    (hsO : s ⊆ O) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  simpa only [mul_one, ENNReal.tsum_set_one] using
    b.lintegral_riemannianJacobian_mul_eq_lintegral_tsum (I := I) hO hf hs hsO (w := fun _ ↦ 1)
      aemeasurable_const

include I in
/-- On a carrier that agrees almost everywhere with its interior and where a map is locally
Lipschitz, the weighted fiber sums of an almost everywhere measurable weight are almost
everywhere measurable for normalized Hausdorff measure. -/
theorem _root_.LocallyLipschitzOn.aemeasurable_tsum_fiber_of_ae_eq_interior {f : F → M}
    {s : Set F} {w : F → ℝ≥0∞} (hf : LocallyLipschitzOn s f) (hs : s =ᵐ[volume] interior s)
    (hw : AEMeasurable w (volume.restrict s)) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) μHE[Module.finrank ℝ F] :=
  ((hf.mono interior_subset).aemeasurable_tsum_fiber_of_isOpen (I := I) isOpen_interior
    isOpen_interior.measurableSet.nullMeasurableSet subset_rfl
    (hw.mono_measure (Measure.restrict_mono interior_subset le_rfl))).congr
      (hf.tsum_fiber_interior_ae_eq hs w)

include I in
/-- On a convex carrier where a map is locally Lipschitz, the weighted fiber sums of an almost
everywhere measurable weight are almost everywhere measurable for normalized Hausdorff measure. -/
theorem _root_.LocallyLipschitzOn.aemeasurable_tsum_fiber_of_convex {f : F → M} {s : Set F}
    {w : F → ℝ≥0∞} (hf : LocallyLipschitzOn s f) (hs : Convex ℝ s)
    (hw : AEMeasurable w (volume.restrict s)) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) μHE[Module.finrank ℝ F] :=
  hf.aemeasurable_tsum_fiber_of_ae_eq_interior (I := I)
    (interior_ae_eq_of_null_frontier (hs.addHaar_frontier volume)).symm hw

/-- The weighted Riemannian area formula holds on a carrier that agrees almost everywhere with its
interior, since replacing the carrier by its interior changes neither side. -/
theorem
    _root_.OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_ae_eq_interior
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F}
    {w : F → ℝ≥0∞} (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f)
    (hw : AEMeasurable w (volume.restrict s)) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * w x) =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[Module.finrank ℝ F] := by
  rw [setLIntegral_congr hs, b.lintegral_riemannianJacobian_mul_eq_lintegral_tsum (I := I)
    isOpen_interior (hf.mono interior_subset) isOpen_interior.measurableSet.nullMeasurableSet
    subset_rfl (hw.mono_measure (Measure.restrict_mono interior_subset le_rfl))]
  exact lintegral_congr_ae (hf.tsum_fiber_interior_ae_eq hs w)

/-- The Riemannian area formula with multiplicity holds on a carrier that agrees almost
everywhere with its interior. -/
theorem
    _root_.OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard_of_ae_eq_interior
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F}
    (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  simpa only [mul_one, ENNReal.tsum_set_one] using
    b.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_ae_eq_interior (I := I) hs hf
      (w := fun _ ↦ 1) aemeasurable_const

/-- The weighted Riemannian area formula holds on a convex carrier, since its difference from
its interior is Haar-null. -/
theorem _root_.OrthonormalBasis.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_convex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F}
    {w : F → ℝ≥0∞} (hs : Convex ℝ s) (hf : LocallyLipschitzOn s f)
    (hw : AEMeasurable w (volume.restrict s)) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * w x) =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[Module.finrank ℝ F] :=
  b.lintegral_riemannianJacobian_mul_eq_lintegral_tsum_of_ae_eq_interior (I := I)
    (interior_ae_eq_of_null_frontier (hs.addHaar_frontier volume)).symm hf hw

/-- The Riemannian area formula with multiplicity holds on a convex carrier. -/
theorem _root_.OrthonormalBasis.lintegral_riemannianJacobian_eq_lintegral_encard_of_convex
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F}
    (hs : Convex ℝ s) (hf : LocallyLipschitzOn s f) :
    (∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x)) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] :=
  b.lintegral_riemannianJacobian_eq_lintegral_encard_of_ae_eq_interior (I := I)
    (interior_ae_eq_of_null_frontier (hs.addHaar_frontier volume)).symm hf

/-- Shrinking the carrier of a locally Lipschitz map by a null set changes its image only by a set
null for normalized Hausdorff measure in the dimension of the source. -/
private theorem image_ae_eq_image_of_subset {f : F → M} {s t : Set F}
    (hf : LocallyLipschitzOn s f) (hts : t ⊆ s) (hst : t =ᵐ[volume] s) :
    f '' t =ᵐ[μHE[Module.finrank ℝ F]] f '' s := by
  have hnull : μHE[Module.finrank ℝ F] (s \ t) = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact (ae_eq_set.1 hst).2
  refine ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 (image_mono hts)], measure_mono_null
    (subset_image_sdiff f s t)
    (hf.euclideanHausdorffMeasure_image_eq_zero_of_subset sdiff_subset _ hnull)⟩

/-- On a measurable set where a locally Lipschitz parametrization is injective, the Riemannian
Jacobian integral equals the normalized Hausdorff measure of the image, in the dimension of the
source. -/
private theorem euclideanHausdorffMeasure_image_eq_lintegral_riemannianJacobian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F}
    (hO : IsOpen O) (hf : LocallyLipschitzOn O f) (hs : MeasurableSet s) (hsO : s ⊆ O)
    (hi : InjOn f s) :
    μHE[Module.finrank ℝ F] (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) := by
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hfs := hs.image_of_continuousOn_injOn_chartedSpace F H (hf.continuousOn.mono hsO) hi
  calc μHE[Module.finrank ℝ F] (f '' s)
      = ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
        rw [← lintegral_indicator_one hfs]
        refine lintegral_congr fun y ↦ ?_
        rw [hi.encard_inter_preimage_singleton]
        by_cases hy : y ∈ f '' s <;> simp [hy]
    _ = _ := (b.lintegral_riemannianJacobian_eq_lintegral_encard (I := I) hO hf
        hs.nullMeasurableSet hsO).symm

omit [IsRiemannianManifold I M] in
/-- A null-measurable carrier `s` inside an open set where a map is locally Lipschitz, with the map
injective on `s`, contains a measurable carrier `t` equal to `s` almost everywhere, whose image
agrees almost everywhere with that of `s`. The map restricts to a measurable embedding of `t`, and
its Riemannian Jacobian is almost everywhere measurable on `t`. -/
private theorem exists_measurableSet_injective_patch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} (hO : IsOpen O)
    (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hi : InjOn f s) :
    ∃ t ⊆ s, MeasurableSet t ∧ t =ᵐ[volume] s ∧ f '' t =ᵐ[μHE[Module.finrank ℝ F]] f '' s ∧
      MeasurableEmbedding (t.domRestrict f) ∧
      AEMeasurable (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x))
        (volume.restrict t) := by
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have htO := hts.trans hsO
  exact ⟨t, hts, ht, hst, image_ae_eq_image_of_subset (hf.mono hsO) hts hst,
    (hf.continuousOn.mono htO).measurableEmbedding_chartedSpace F H ht (hi.mono hts),
    (b.toBasis.aemeasurable_riemannianJacobian ht fun x hx ↦
      (hf.continuousOn x (htO hx)).continuousAt (hO.mem_nhds (htO hx))).ennreal_ofReal⟩

end TauCeti

namespace OrthonormalBasis

open TauCeti

variable {E H M F ι G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An injective locally Lipschitz parametrization pushes the Riemannian Jacobian density on a
null-measurable carrier forward to normalized Hausdorff measure, in the dimension of the parameter
space, restricted to the image of the carrier. -/
theorem map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} (hO : IsOpen O)
    (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hi : InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x))) =
      μHE[Module.finrank ℝ F].restrict (f '' s) := by
  obtain ⟨t, hts, ht, hst, himg, -, -⟩ :=
    exists_measurableSet_injective_patch (I := I) b hO hf hs hsO hi
  rw [Measure.restrict_congr_set hst.symm, Measure.restrict_congr_set himg.symm]
  exact Measure.map_withDensity_eq_restrict_image _ _ ht
    (hf.continuousOn.mono (hts.trans hsO)).domRestrict.measurable fun u hu hut ↦
      euclideanHausdorffMeasure_image_eq_lintegral_riemannianJacobian b hO hf hu
        (hut.trans (hts.trans hsO)) (hi.mono (hut.trans hts))

/-- Change of variables for lower integrals against normalized Hausdorff measure, in the dimension
of the parameter space, over the image of a null-measurable carrier under an injective locally
Lipschitz parametrization. The integrand need not be measurable. -/
theorem setLIntegral_euclideanHausdorffMeasure_image_eq
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} (hO : IsOpen O)
    (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hi : InjOn f s) (g : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[Module.finrank ℝ F] =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * g (f x) := by
  obtain ⟨t, hts, ht, hst, himg, he, hJ⟩ :=
    exists_measurableSet_injective_patch (I := I) b hO hf hs hsO hi
  rw [setLIntegral_congr himg.symm, setLIntegral_congr hst.symm]
  exact setLIntegral_image_eq_of_map_withDensity ht he hJ
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    (b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict hO hf
      ht.nullMeasurableSet (hts.trans hsO) (hi.mono hts)) g

/-- A function is integrable against normalized Hausdorff measure, in the dimension of the
parameter space, on the image of a null-measurable carrier under an injective locally Lipschitz
parametrization if and only if its pullback weighted by the Riemannian Jacobian is integrable on
the carrier. -/
theorem integrableOn_euclideanHausdorffMeasure_image_iff
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} (hO : IsOpen O)
    (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hi : InjOn f s) (g : M → G) :
    IntegrableOn g (f '' s) μHE[Module.finrank ℝ F] ↔
      IntegrableOn (fun x ↦ riemannianJacobian (I := I) b.toBasis f x • g (f x)) s := by
  obtain ⟨t, hts, ht, hst, himg, he, hJ⟩ :=
    exists_measurableSet_injective_patch (I := I) b hO hf hs hsO hi
  rw [integrableOn_congr_set_ae himg.symm, integrableOn_congr_set_ae hst.symm]
  simpa only [ENNReal.toReal_ofReal (riemannianJacobian_nonneg b.toBasis f _)] using
    integrableOn_image_iff_of_map_withDensity ht he hJ
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict hO hf
        ht.nullMeasurableSet (hts.trans hsO) (hi.mono hts)) g

/-- Bochner change of variables against normalized Hausdorff measure, in the dimension of the
parameter space, over the image of a null-measurable carrier under an injective locally Lipschitz
parametrization: the scalar or vector-valued integrand is pulled back and weighted by the
Riemannian Jacobian. The integrand need not be measurable or integrable. -/
theorem setIntegral_euclideanHausdorffMeasure_image_eq
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {O s : Set F} (hO : IsOpen O)
    (hf : LocallyLipschitzOn O f) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    (hi : InjOn f s) (g : M → G) :
    ∫ y in f '' s, g y ∂μHE[Module.finrank ℝ F] =
      ∫ x in s, riemannianJacobian (I := I) b.toBasis f x • g (f x) := by
  obtain ⟨t, hts, ht, hst, himg, he, hJ⟩ :=
    exists_measurableSet_injective_patch (I := I) b hO hf hs hsO hi
  rw [setIntegral_congr_set himg.symm, setIntegral_congr_set hst.symm]
  simpa only [ENNReal.toReal_ofReal (riemannianJacobian_nonneg b.toBasis f _)] using
    setIntegral_image_eq_of_map_withDensity ht he hJ
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict hO hf
        ht.nullMeasurableSet (hts.trans hsO) (hi.mono hts)) g

/-- The pushforward identity of
`map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict` holds on a carrier that
agrees almost everywhere with its interior, for a parametrization locally Lipschitz and injective
on the carrier. -/
theorem map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict_of_ae_eq_interior
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) (hi : InjOn f s) :
    Measure.map f ((volume.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x))) =
      μHE[Module.finrank ℝ F].restrict (f '' s) := by
  rw [Measure.restrict_congr_set hs,
    Measure.restrict_congr_set (image_ae_eq_image_of_subset hf interior_subset hs.symm).symm]
  exact b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict
    isOpen_interior (hf.mono interior_subset) isOpen_interior.measurableSet.nullMeasurableSet
    subset_rfl (hi.mono interior_subset)

/-- The lower integral change of variables of `setLIntegral_euclideanHausdorffMeasure_image_eq`
holds on a carrier that agrees almost everywhere with its interior, for a parametrization locally
Lipschitz and injective on the carrier. -/
theorem setLIntegral_euclideanHausdorffMeasure_image_eq_of_ae_eq_interior
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) (hi : InjOn f s) (g : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μHE[Module.finrank ℝ F] =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b.toBasis f x) * g (f x) := by
  rw [setLIntegral_congr (image_ae_eq_image_of_subset hf interior_subset hs.symm).symm,
    setLIntegral_congr hs]
  exact b.setLIntegral_euclideanHausdorffMeasure_image_eq isOpen_interior
    (hf.mono interior_subset) isOpen_interior.measurableSet.nullMeasurableSet subset_rfl
    (hi.mono interior_subset) g

/-- The integrability criterion of `integrableOn_euclideanHausdorffMeasure_image_iff` holds on a
carrier that agrees almost everywhere with its interior, for a parametrization locally Lipschitz
and injective on the carrier. -/
theorem integrableOn_euclideanHausdorffMeasure_image_iff_of_ae_eq_interior
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) (hi : InjOn f s) (g : M → G) :
    IntegrableOn g (f '' s) μHE[Module.finrank ℝ F] ↔
      IntegrableOn (fun x ↦ riemannianJacobian (I := I) b.toBasis f x • g (f x)) s := by
  rw [integrableOn_congr_set_ae (image_ae_eq_image_of_subset hf interior_subset hs.symm).symm,
    integrableOn_congr_set_ae hs]
  exact b.integrableOn_euclideanHausdorffMeasure_image_iff isOpen_interior
    (hf.mono interior_subset) isOpen_interior.measurableSet.nullMeasurableSet subset_rfl
    (hi.mono interior_subset) g

/-- The Bochner change of variables of `setIntegral_euclideanHausdorffMeasure_image_eq` holds on a
carrier that agrees almost everywhere with its interior, for a parametrization locally Lipschitz
and injective on the carrier. -/
theorem setIntegral_euclideanHausdorffMeasure_image_eq_of_ae_eq_interior
    (b : OrthonormalBasis ι ℝ F) {f : F → M} {s : Set F} (hs : s =ᵐ[volume] interior s)
    (hf : LocallyLipschitzOn s f) (hi : InjOn f s) (g : M → G) :
    ∫ y in f '' s, g y ∂μHE[Module.finrank ℝ F] =
      ∫ x in s, riemannianJacobian (I := I) b.toBasis f x • g (f x) := by
  rw [setIntegral_congr_set (image_ae_eq_image_of_subset hf interior_subset hs.symm).symm,
    setIntegral_congr_set hs]
  exact b.setIntegral_euclideanHausdorffMeasure_image_eq isOpen_interior
    (hf.mono interior_subset) isOpen_interior.measurableSet.nullMeasurableSet subset_rfl
    (hi.mono interior_subset) g

end OrthonormalBasis
