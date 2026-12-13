/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure

/-!
# Growth of the surface measure of a Lipschitz boundary

Let `Ω ⊆ ℝ × E` be a Lipschitz domain with constant `L` whose frontier is compact, and let
`m = dim E` be the dimension of the boundary. There is a radius `R > 0` such that every closed
ball `B(x, r)` with `x ∈ ∂Ω` and `r ≤ R` meets the boundary in surface measure at most
`(L + 1)^m ω r^m`, where `ω` is the volume of the unit ball of `E`. This is the growth bound
under which the single-layer potential of a bounded density is continuous across the boundary.

By the Lebesgue number lemma, for small `r` the ball lies in the open cylinder of one boundary
chart. In the chart the tangential coordinate is `1`-Lipschitz, so it maps `∂Ω ∩ B(x, r)` into
a ball of radius `r` of `E`, and the surface measure of the chart patch is at most
`(L + 1)^m` times the volume of its tangential image
(`Set.IsLipschitzChartWith.map_snd_euclideanHausdorffMeasure_frontier_inter_le`).

## Main results

* `Set.IsLipschitzDomainWith.exists_euclideanHausdorffMeasure_frontier_inter_closedBall_le`:
  the growth bound `μHE[m] (∂Ω ∩ B(x, r)) ≤ (L + 1)^m ω r^m` for small balls centred on the
  boundary.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Growth of the surface measure of a Lipschitz boundary.** If `Ω` is a Lipschitz domain with
constant `L` and compact frontier, there is a radius `R > 0` such that every closed ball of radius
`r ≤ R` centred on the frontier carries surface measure at most `(L + 1) ^ m * ω * r ^ m`, where
`m = dim E` is the dimension of the boundary and `ω` the volume of the unit ball of `E`. -/
theorem IsLipschitzDomainWith.exists_euclideanHausdorffMeasure_frontier_inter_closedBall_le
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ R > 0, ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ R →
      μHE[finrank ℝ E] (frontier Ω ∩ closedBall x r) ≤
        ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E * volume (closedBall (0 : E) 1) *
          ENNReal.ofReal (r ^ finrank ℝ E) := by
  -- A chart centred at each boundary point; its cylinder is an open neighbourhood of the point.
  have hchart (x : frontier Ω) := (Ω.isLipschitzDomainAtWith_iff L x).1
    (((Ω.isLipschitzDomainWith_iff L).1 hΩ).2 x x.property)
  choose e φ a b hex hch using hchart
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric hc
    (c := fun x : frontier Ω ↦ e x ⁻¹' TauCeti.normalCylinder (a x) (b x))
    (fun x ↦ (TauCeti.isOpen_normalCylinder _ _).preimage (e x).continuous)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, by
      simpa [hex] using TauCeti.zero_mem_normalCylinder (E := E)
        (hch ⟨x, hx⟩).toIsLipschitzChart.height_pos (hch ⟨x, hx⟩).toIsLipschitzChart.radius_pos⟩
  refine ⟨δ / 2, by positivity, fun x hx r hr hrR ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcover x hx
  have hball : closedBall x r ⊆ e i ⁻¹' TauCeti.normalCylinder (a i) (b i) :=
    (closedBall_subset_ball (by linarith)).trans hi
  -- Reading off the tangential coordinate is `1`-Lipschitz.
  let p : WithLp 2 (ℝ × E) → E := fun z ↦ (e i z).snd
  have hp : Measurable p := (e i).measurable_snd_apply
  have hsub : frontier Ω ∩ closedBall x r ⊆ p ⁻¹' closedBall (p x) r ∩
      (frontier Ω ∩ e i ⁻¹' TauCeti.normalCylinder (a i) (b i)) := by
    rintro z ⟨hzf, hz⟩
    refine ⟨?_, hzf, hball hz⟩
    rw [mem_preimage, mem_closedBall]
    calc dist (p z) (p x) ≤ dist (e i z) (e i x) := WithLp.dist_snd_le _ _
      _ = dist z x := (e i).dist_map z x
      _ ≤ r := hz
  calc μHE[finrank ℝ E] (frontier Ω ∩ closedBall x r)
      ≤ ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier Ω ∩ e i ⁻¹' TauCeti.normalCylinder (a i) (b i))).map p
          (closedBall (p x) r) := by
        rw [Measure.map_apply hp measurableSet_closedBall,
          Measure.restrict_apply (hp measurableSet_closedBall)]
        exact measure_mono hsub
    _ ≤ (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E • volume) (closedBall (p x) r) :=
        (hch i).map_snd_euclideanHausdorffMeasure_frontier_inter_le _
    _ = _ := by
        rw [_root_.smul_apply, smul_eq_mul, Measure.addHaar_closedBall' _ _ hr.le]
        ring

end Set
