/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.FrozenChart
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.Topology.Instances.ENNReal

/-!
# The Riemannian area formula

The Riemannian Jacobian, weighted by an almost everywhere measurable function on the source,
integrates to the
normalized Hausdorff integral of the weighted fiber sums. With weight one the fiber sums are the
extended fiber cardinalities. Locally one compares both the Riemannian distance and the Jacobian
to their Euclidean counterparts using the tangent norm at the chart center.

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

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §3.2 (the area formula, including
  maps into Riemannian manifolds).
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

end TauCeti
