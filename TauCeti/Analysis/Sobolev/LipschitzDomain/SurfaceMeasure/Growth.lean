/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Growth of the surface measure of a Lipschitz boundary

Let `Ω ⊆ ℝ × E` be a Lipschitz domain with constant `L` whose frontier is compact, and let
`m = dim E` be the dimension of the boundary. There is a radius `R > 0` such that every closed
ball `B(x, r)` with `x ∈ ∂Ω` and `r ≤ R` meets the boundary in surface measure at most
`(L + 1)^m ω r^m`, where `ω` is the volume of the unit ball of `E`. In ambient dimensions two and
three (`m = 1` or `2`) this is the growth bound under which the single-layer potential of a bounded
measurable density is continuous across the boundary.

By the Lebesgue number lemma, for small `r` the ball lies in the open cylinder of one boundary
chart. In the chart the tangential coordinate is `1`-Lipschitz, so it maps `∂Ω ∩ B(x, r)` into
a ball of radius `r` of `E`, and the surface measure of the chart patch is at most
`(L + 1)^m` times the volume of its tangential image
(`Set.IsLipschitzChartWith.map_snd_euclideanHausdorffMeasure_frontier_inter_le`).

## Main results

* `Set.IsLipschitzDomainWith.exists_euclideanHausdorffMeasure_frontier_inter_closedBall_le`:
  the growth bound `μHE[m] (∂Ω ∩ B(x, r)) ≤ (L + 1)^m ω r^m` for small balls centred on the
  boundary.
* `Set.IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le` expresses this bound for
  `TauCeti.boundaryMeasure Ω` with a real exponent.
* `Set.IsLipschitzDomainWith.isFiniteMeasure_boundaryMeasure`: the surface measure is finite.
* `Set.IsLipschitzDomainWith.exists_forall_boundaryMeasure_closedBall_le`: the growth bound
  `σ (B(x, r)) ≤ C r^m` for the surface measure `σ`, every centre `x` and every radius `r > 0`.
* `Set.IsLipschitzDomainWith.exists_forall_surfaceMeasure_closedBall_le`: the same bound for
  `TauCeti.surfaceMeasure Ω` and the closed balls of the metric space `∂Ω`.
* `Set.IsLipschitzDomainWith.exists_lintegral_ball_rpow_le`: the surface estimate: for `α > 0`
  the integral of `|x - y|^(α - m)` over the boundary points `y` with `|x - y| < r` is at most
  `C r^α`, for every point `x` of the ambient space and every radius `r`.
* `Set.IsLipschitzDomainWith.exists_forall_mem_frontier_lintegral_rpow_sub_le`: for `α > 0` the
  integral of `|x - y|^(α - m)` over the whole boundary is bounded uniformly in `x ∈ ∂Ω`.
* `Set.IsLipschitzDomainWith.exists_lintegral_compl_closedBall_rpow_neg_le`: the companion away from
  `x`: for `α > 0` the integral of `|x - y|^(-(m + α))` over the boundary points `y` with
  `|x - y| > r` is at most `C r^(-α)`, for every point `x` and every radius `r > 0`.
* `Set.IsLipschitzDomainWith.exists_forall_lintegral_rpow_sub_le`: for `0 < α ≤ m` the integral of
  `|x - y|^(α - m)` over the whole boundary is bounded uniformly in `x`.
* `Set.IsLipschitzDomainWith.exists_forall_lintegral_infDist_mul_rpow_le`: the integral of
  `dist(x, ∂Ω) |x - y|^(-m - 1)` over the boundary is bounded uniformly in `x`.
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

open TauCeti

/-- **Growth of the surface measure** of a Lipschitz domain with compact frontier: balls of
radius `r ≤ R` centred on the frontier carry surface measure at most `C r^(d - 1)`, where `d` is
the dimension of the ambient space. -/
theorem IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∃ R > 0, ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ R →
      boundaryMeasure Ω (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  obtain ⟨R, hR, h⟩ := hΩ.exists_euclideanHausdorffMeasure_frontier_inter_closedBall_le hc
  have hvol : volume (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨((L + 1 : ℝ≥0) : ℝ≥0∞).toNNReal ^ finrank ℝ E *
    (volume (closedBall (0 : E) 1)).toNNReal, R, hR, fun x hx r hr hrR ↦ ?_⟩
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by
    simp [Nat.add_comm]
  rw [boundaryMeasure_def, Measure.restrict_apply measurableSet_closedBall, inter_comm, hdim,
    Real.rpow_natCast]
  refine (h x hx r hr hrR).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal ENNReal.coe_ne_top,
    ENNReal.coe_toNNReal hvol]

/-- The surface measure of a Lipschitz domain with compact frontier, as a measure on the ambient
space, is finite. The dimension of the domain need not be assumed finite: a nonempty compact
Lipschitz boundary forces it to be. -/
theorem IsLipschitzDomainWith.isFiniteMeasure_boundaryMeasure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Set (WithLp 2 (ℝ × F))}
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    IsFiniteMeasure (boundaryMeasure Ω) := by
  rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
  · rw [boundaryMeasure_def, hempty, Measure.restrict_empty]
    infer_instance
  have := hΩ.isLipschitzDomain.finiteDimensional_of_isCompact_frontier hc hne
  obtain ⟨C, R, hR, h⟩ := hΩ.exists_boundaryMeasure_closedBall_le hc
  exact hc.isFiniteMeasure_of_measure_closedBall_le (boundaryMeasure_compl_frontier Ω)
    ENNReal.coe_ne_top hR h

/-- The surface measure on the compact frontier of a Lipschitz domain is finite. -/
theorem IsLipschitzDomainWith.isFiniteMeasure_surfaceMeasure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Set (WithLp 2 (ℝ × F))}
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  have := hΩ.isFiniteMeasure_boundaryMeasure hc
  rw [surfaceMeasure_def]
  infer_instance

/-- **Growth of the surface measure at every scale.** If `Ω` is a Lipschitz domain with compact
frontier, there is a constant `C` such that every closed ball, wherever it is centred and whatever
its radius `r > 0`, carries surface measure at most `C r^m`, where `m = dim E` is the dimension of
the boundary. -/
theorem IsLipschitzDomainWith.exists_forall_boundaryMeasure_closedBall_le
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ (x : WithLp 2 (ℝ × E)) (r : ℝ), 0 < r →
      boundaryMeasure Ω (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  obtain ⟨C, R, hR, h⟩ := hΩ.exists_boundaryMeasure_closedBall_le hc
  have := hΩ.isFiniteMeasure_boundaryMeasure hc
  exact exists_measure_closedBall_le_of_forall_mem (boundaryMeasure_compl_frontier Ω)
    ENNReal.coe_ne_top (by positivity) hR h

/-- **The growth bound on the frontier itself.** If `Ω` is a Lipschitz domain with compact
frontier, there is a constant `C` such that every closed ball of radius `r > 0` of the metric space
`frontier Ω` carries surface measure at most `C r^m`, where `m = dim E` is the dimension of the
boundary. -/
theorem IsLipschitzDomainWith.exists_forall_surfaceMeasure_closedBall_le
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ (x : frontier Ω) (r : ℝ), 0 < r →
      surfaceMeasure Ω (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  obtain ⟨C, hC⟩ := hΩ.exists_forall_boundaryMeasure_closedBall_le hc
  refine ⟨C, fun x r hr ↦ ?_⟩
  -- A ball of the frontier is the trace of the ball of the ambient space.
  rw [surfaceMeasure_apply]
  refine (measure_mono ?_).trans (hC x r hr)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- **The surface estimate.** If `Ω` is a Lipschitz domain with compact frontier, `m = dim E` is
the dimension of the boundary and `α > 0`, there is a constant `C` such that for every point `x`
of the ambient space and every radius `r` the integral of `|x - y|^(α - m)` over the boundary
points `y` with `|x - y| < r` is at most `C r^α`. -/
theorem IsLipschitzDomainWith.exists_lintegral_ball_rpow_le (hΩ : Ω.IsLipschitzDomainWith L)
    (hc : IsCompact (frontier Ω)) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ (x : WithLp 2 (ℝ × E)) (r : ℝ),
      ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E)) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal (C * r ^ α) := by
  obtain ⟨C, hC⟩ := hΩ.exists_forall_boundaryMeasure_closedBall_le hc
  refine ⟨C * max 1 (2 ^ ((finrank ℝ E : ℝ) - α) / (1 - 2 ^ (-α))), fun x r ↦ ?_⟩
  have h := setLIntegral_ball_ofReal_dist_rpow_sub_le (ρ := r) (fun ρ hρ _ ↦ hC x ρ hρ) hα
  simp_rw [dist_comm _ x, dist_eq_norm] at h
  rwa [mul_assoc, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- If `Ω` is a Lipschitz domain with compact frontier, `m = dim E` is the dimension of the boundary
and `α > 0`, then the integral of `|x - y|^(α - m)` over the whole boundary is bounded uniformly in
the boundary point `x`. For `α ≤ m` the bound is uniform in all points `x` of the ambient space, see
`Set.IsLipschitzDomainWith.exists_forall_lintegral_rpow_sub_le`. -/
theorem IsLipschitzDomainWith.exists_forall_mem_frontier_lintegral_rpow_sub_le
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ x ∈ frontier Ω,
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E)) ∂boundaryMeasure Ω ≤ C := by
  obtain ⟨A, hA⟩ := hΩ.exists_lintegral_ball_rpow_le hc hα
  refine ⟨(A * (diam (frontier Ω) + 1) ^ α).toNNReal, fun x hx ↦ ?_⟩
  -- The boundary is contained in the ball of radius `diam ∂Ω + 1` about `x`.
  have h := hA x (diam (frontier Ω) + 1)
  rwa [Measure.restrict_eq_self_of_ae_mem ((ae_mem_frontier_boundaryMeasure Ω).mono fun y hy ↦
    mem_ball.2 ((dist_le_diam_of_mem hc.isBounded hy hx).trans_lt (lt_add_one _)))] at h

/-- **The surface estimate away from the pole.** If `Ω` is a Lipschitz domain with compact frontier,
`m = dim F` is the dimension of the boundary and `α > 0`, there is a constant `C` such that for
every point `x` of the ambient space and every radius `r > 0` the integral of `|x - y|^(-(m + α))`
over the boundary points `y` with `|x - y| > r` is at most `C r^(-α)`. -/
theorem IsLipschitzDomainWith.exists_lintegral_compl_closedBall_rpow_neg_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Set (WithLp 2 (ℝ × F))} (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω))
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ (x : WithLp 2 (ℝ × F)) (r : ℝ), 0 < r →
      ∫⁻ y in (closedBall x r)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(finrank ℝ F + α)))
        ∂boundaryMeasure Ω ≤ ENNReal.ofReal (C * r ^ (-α)) := by
  rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, by simp [boundaryMeasure_def, hempty]⟩
  have := hΩ.isLipschitzDomain.finiteDimensional_of_isCompact_frontier hc hne
  obtain ⟨C, hC⟩ := hΩ.exists_forall_boundaryMeasure_closedBall_le hc
  set d : ℝ := (finrank ℝ F : ℝ)
  set κ : ℝ := 2 ^ d / (1 - 2 ^ (-α))
  have hκ : 0 ≤ κ := div_nonneg (by positivity)
    (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  refine ⟨C * κ.toNNReal, fun x r hr ↦ ?_⟩
  have hset : (closedBall x r)ᶜ = {y | r < dist y x} := by
    ext y
    simp
  have h := setLIntegral_ofReal_dist_rpow_neg_le (μ := boundaryMeasure Ω) (y := x) (A := C)
    (fun ρ hρ ↦ (measure_mono ball_subset_closedBall).trans (hC x ρ (hr.trans hρ)))
    (lt_add_of_pos_right d hα) hr
  rw [← hset, sub_add_cancel_left] at h
  simp_rw [dist_comm _ x, dist_eq_norm] at h
  refine h.trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hκ, mul_assoc, ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

/-- **The surface estimate on the whole boundary.** If `Ω` is a Lipschitz domain with compact
frontier, `m = dim F` is the dimension of the boundary and `0 < α ≤ m`, the integral of
`|x - y|^(α - m)` over the boundary points `y` is bounded uniformly in the point `x` of the ambient
space. -/
theorem IsLipschitzDomainWith.exists_forall_lintegral_rpow_sub_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Set (WithLp 2 (ℝ × F))}
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) {α : ℝ} (hα : 0 < α)
    (hαm : α ≤ finrank ℝ F) :
    ∃ C : ℝ≥0, ∀ x : WithLp 2 (ℝ × F),
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ F)) ∂boundaryMeasure Ω ≤ C := by
  rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, by simp [boundaryMeasure_def, hempty]⟩
  have := hΩ.isLipschitzDomain.finiteDimensional_of_isCompact_frontier hc hne
  obtain ⟨A, hA⟩ := hΩ.exists_lintegral_ball_rpow_le hc hα
  have := hΩ.isFiniteMeasure_boundaryMeasure hc
  refine ⟨A.toNNReal + (boundaryMeasure Ω univ).toNNReal, fun x ↦ ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1)), ENNReal.coe_add,
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  refine add_le_add ((hA x 1).trans_eq (by simp [ENNReal.ofReal])) ?_
  -- Off the unit ball about `x` the integrand is at most `1`.
  calc _ ≤ ∫⁻ _ in (ball x 1)ᶜ, 1 ∂boundaryMeasure Ω :=
        setLIntegral_mono measurable_const fun y hy ↦ by
          rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
          exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
    _ ≤ _ := by simpa using measure_mono (subset_univ _)

/-- If `Ω` is a Lipschitz domain with compact frontier and `m = dim F` is the dimension of the
boundary, the integral of `dist(x, ∂Ω) |x - y|^(-m - 1)` over the boundary points `y` is bounded
uniformly in the point `x` of the ambient space: at distance at least `δ > 0` from `x` the integral
of `|x - y|^(-m - 1)` is `O(1 / δ)`. -/
theorem IsLipschitzDomainWith.exists_forall_lintegral_infDist_mul_rpow_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Set (WithLp 2 (ℝ × F))}
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∀ x : WithLp 2 (ℝ × F), ∫⁻ y, ENNReal.ofReal
      (infDist x (frontier Ω) * ‖x - y‖ ^ (-((finrank ℝ F : ℝ) + 1))) ∂boundaryMeasure Ω ≤ C := by
  obtain ⟨C, hC⟩ := hΩ.exists_lintegral_compl_closedBall_rpow_neg_le hc one_pos
  refine ⟨C * 2, fun x ↦ ?_⟩
  rcases (infDist_nonneg (x := x) (s := frontier Ω)).eq_or_lt with hδ | hδ
  · simp [← hδ]
  set δ := infDist x (frontier Ω)
  -- Every boundary point is at distance more than `δ / 2` from `x`.
  have hσ : (boundaryMeasure Ω).restrict (closedBall x (δ / 2))ᶜ = boundaryMeasure Ω := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [ae_mem_frontier_boundaryMeasure Ω] with y hy
    have := infDist_le_dist_of_mem (x := x) hy
    rw [mem_compl_iff, mem_closedBall, not_le, dist_comm]
    linarith
  have htail := hC x (δ / 2) (half_pos hδ)
  rw [hσ] at htail
  simp_rw [ENNReal.ofReal_mul hδ.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right htail _).trans_eq ?_
  have hδC : δ * (C * (δ / 2) ^ (-1 : ℝ)) = (C * 2 : ℝ≥0) := by
    rw [Real.rpow_neg_one, NNReal.coe_mul, NNReal.coe_ofNat]
    field_simp
  rw [← ENNReal.ofReal_mul hδ.le, hδC, ENNReal.ofReal_coe_nnreal]

end Set
