/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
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

The surface measure is also bounded from below: for a Lipschitz domain of a `d`-dimensional normed
space with compact frontier, the balls of radius `r ≤ R` centred on the boundary have surface
measure at least `c r^(d - 1)`, for every `R`. In a chart, the graph over the ball of radius
`r / (L + 1)` of `E` lies in the ball of radius `r`, and it projects onto the ball of `E`, so that
its surface measure is at least the measure of that ball. The two bounds say that the boundary is a
regular set of dimension `d - 1` in the sense of Ahlfors.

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
* `Set.IsLipschitzDomainWith.exists_forall_lintegral_rpow_sub_le`: for `0 < α ≤ m` the integral of
  `|x - y|^(α - m)` over the whole boundary is bounded uniformly in `x`.
* `Set.IsLipschitzDomainWith.exists_forall_lintegral_infDist_mul_rpow_le`: the integral of
  `dist(x, ∂Ω) |x - y|^(-m - 1)` over the boundary is bounded uniformly in `x`.
* `Set.IsLipschitzDomain.exists_forall_ofReal_mul_rpow_le_boundaryMeasure_closedBall`: the lower
  growth bound `c r^(d - 1) ≤ σ (B(x, r))` for `x ∈ ∂Ω` and `r ≤ R`.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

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
  rcases (frontier Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, by simp [boundaryMeasure_def, hempty]⟩
  have := hΩ.isLipschitzDomain.finiteDimensional_of_isCompact_frontier hc hne
  obtain ⟨A, hA⟩ := hΩ.exists_forall_boundaryMeasure_closedBall_le hc
  set n : ℝ := (finrank ℝ F : ℝ)
  set B : ℝ := 2 ^ n / (1 - 2 ^ (n - (n + 1)))
  refine ⟨A * (B * 2).toNNReal, fun x ↦ ?_⟩
  rcases (infDist_nonneg (x := x) (s := frontier Ω)).eq_or_lt with hδ | hδ
  · simp [← hδ]
  set δ := infDist x (frontier Ω)
  -- Every boundary point is at distance more than `δ / 2` from `x`.
  have hσ : boundaryMeasure Ω = (boundaryMeasure Ω).restrict {y | δ / 2 < dist y x} := by
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with y hy
    have := infDist_le_dist_of_mem (x := x) (notMem_compl_iff.1 hy)
    rw [dist_comm]
    linarith
  have htail := setLIntegral_ofReal_dist_rpow_neg_le (μ := boundaryMeasure Ω) (y := x)
    (R := δ / 2) (n := n) (s := n + 1) (A := A)
    (fun r hr ↦ (measure_mono ball_subset_closedBall).trans (hA x r (by linarith)))
    (lt_add_one n) (half_pos hδ)
  rw [← hσ] at htail
  simp_rw [ENNReal.ofReal_mul hδ.le, ← dist_eq_norm, dist_comm x]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right htail _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hδ.le, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
  have hpow : (δ / 2) ^ (n - (n + 1)) = 2 / δ := by
    rw [sub_add_cancel_left, Real.rpow_neg_one, inv_div]
  have hB : δ * (B * (2 / δ)) = B * 2 := by field_simp
  rw [hpow, hB]

section LowerGrowth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set F}

/-- Near a frontier point lying in a Lipschitz chart, balls centred on the frontier carry surface
measure bounded below by a power of the radius: the graph over the ball of radius `r / (L + 1)` of
the tangential space lies in the ball of radius `r`, and it projects onto that ball. -/
private theorem IsLipschitzChart.exists_forall_ofReal_mul_pow_le_frontier_inter_closedBall
    [FiniteDimensional ℝ E] {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChart e φ L a b) {x₀ : F} (hx₀ : e x₀ ∈ normalCylinder a b) :
    ∃ V ∈ 𝓝 x₀, ∃ c > 0, ∃ R > 0, ∀ x ∈ V ∩ frontier Ω, ∀ r, 0 ≤ r → r ≤ R →
      ENNReal.ofReal (c * r ^ finrank ℝ E) ≤ μHE[finrank ℝ E] (frontier Ω ∩ closedBall x r) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_normalCylinder a b).preimage e.continuous) x₀ hx₀
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let m : Measure E := μHE[finrank ℝ E]
  have hm : m (closedBall 0 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hm0 : 0 < (m (closedBall 0 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' hm
  have hL : (0 : ℝ) < L + 1 := by positivity
  refine ⟨ball x₀ (δ / 2), ball_mem_nhds _ (half_pos hδ),
    ((L + 1 : ℝ)⁻¹) ^ finrank ℝ E * (m (closedBall 0 1)).toReal, by positivity,
    δ / 4, by positivity, fun x hx r hr hrR ↦ ?_⟩
  -- The boundary point over the tangential parameter `y`.
  let q : E → F := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hxC : e x ∈ normalCylinder a b := hball (ball_subset_ball (by linarith) hx.1)
  have hqx : q (e x).snd = x := by
    refine e.symm_apply_eq.2 ((WithLp.ext_iff 2).2 (Prod.ext ?_ (by simp)))
    simpa using (hc.fst_apply_eq_of_mem_frontier hx.2 hxC).symm
  have hsub : closedBall (e x).snd (r / (L + 1)) ⊆
      (fun z ↦ (e z).snd) '' (frontier Ω ∩ closedBall x r) := by
    refine fun y hy ↦ ⟨q y, ?_, by simp [q]⟩
    have hdist : q y ∈ closedBall x r := by
      have h : dist (q y) (q (e x).snd) ≤ (L + 1) * dist y (e x).snd :=
        hc.lipschitzWith_boundaryParametrization.dist_le_mul y (e x).snd
      rw [hqx] at h
      exact h.trans ((le_div_iff₀' hL).1 (mem_closedBall.1 hy))
    have hqC : e (q y) ∈ normalCylinder a b := hball <|
      mem_ball.2 <| (dist_triangle _ x _).trans_lt <| by
        linarith [mem_closedBall.1 hdist, mem_ball.1 hx.1]
    have hmem : q y ∈ frontier Ω ∩ e ⁻¹' normalCylinder a b :=
      hc.image_boundaryParametrization ▸ ⟨y, by simpa [q] using hqC, rfl⟩
    exact ⟨hmem.1, hdist⟩
  have hsnd : LipschitzWith 1 fun z ↦ (e z).snd := .of_dist_le_mul fun z w ↦ by
    rw [NNReal.coe_one, one_mul, ← e.dist_map z w, dist_eq_norm, dist_eq_norm]
    exact WithLp.norm_snd_le _ (e z - e w)
  calc ENNReal.ofReal (((L + 1 : ℝ)⁻¹) ^ finrank ℝ E * (m (closedBall 0 1)).toReal *
        r ^ finrank ℝ E)
      = m (closedBall (e x).snd (r / (L + 1))) := by
        rw [Measure.addHaar_closedBall' m (e x).snd (by positivity), mul_right_comm,
          ← mul_pow, inv_mul_eq_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hm]
    _ ≤ m ((fun z ↦ (e z).snd) '' (frontier Ω ∩ closedBall x r)) := measure_mono hsub
    _ ≤ _ := by simpa using hsnd.lipschitzOnWith.euclideanHausdorffMeasure_image_le (finrank ℝ E)

/-- A frontier point of a Lipschitz domain has a neighbourhood in which small balls centred on the
frontier carry surface measure bounded below by a multiple of `r ^ (d - 1)`. -/
private theorem IsLipschitzDomain.exists_nhds_forall_ofReal_mul_pow_le_boundaryMeasure_closedBall
    [FiniteDimensional ℝ F] (hΩ : Ω.IsLipschitzDomain E) {x₀ : F} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ V ∈ 𝓝 x₀, ∃ c > 0, ∃ R > 0, ∀ x ∈ V ∩ frontier Ω, ∀ r, 0 ≤ r → r ≤ R →
      ENNReal.ofReal (c * r ^ (finrank ℝ F - 1)) ≤ boundaryMeasure Ω (closedBall x r) := by
  obtain ⟨e, φ, L, a, b, hc, hxC⟩ := isLipschitzDomain_iff_exists_mem_normalCylinder.1 hΩ x₀ hx₀
  have _ : FiniteDimensional ℝ E := e.linearIsometryEquiv.finiteDimensional_snd
  obtain ⟨V, hV, c, hc0, R, hR, h⟩ :=
    hc.exists_forall_ofReal_mul_pow_le_frontier_inter_closedBall hxC
  refine ⟨V, hV, c, hc0, R, hR, fun x hx r hr hrR ↦ ?_⟩
  rw [boundaryMeasure_def, Measure.restrict_apply measurableSet_closedBall, inter_comm,
    ← e.linearIsometryEquiv.finrank_snd]
  exact h x hx r hr hrR

/-- **Lower growth of the surface measure.** If `Ω` is a Lipschitz domain of a `d`-dimensional
normed space with compact frontier, then for every `R` there is a constant `c > 0` such that every
closed ball of radius `r ≤ R` centred on the frontier carries surface measure at least
`c r^(d - 1)`. -/
theorem IsLipschitzDomain.exists_forall_ofReal_mul_rpow_le_boundaryMeasure_closedBall
    (hΩ : Ω.IsLipschitzDomain E) (hc : IsCompact (frontier Ω)) (R : ℝ) :
    ∃ c > 0, ∀ x ∈ frontier Ω, ∀ r, 0 ≤ r → r ≤ R →
      ENNReal.ofReal (c * r ^ ((finrank ℝ F : ℝ) - 1)) ≤ boundaryMeasure Ω (closedBall x r) := by
  rcases (frontier Ω).eq_empty_or_nonempty with hfr | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, by simp [hfr]⟩
  obtain ⟨e, -⟩ := isLipschitzDomain_iff_exists_mem_normalCylinder.1 hΩ x₀ hx₀
  have := hΩ.finiteDimensional_of_isCompact_frontier hc ⟨x₀, hx₀⟩
  have : FiniteDimensional ℝ F := e.linearIsometryEquiv.symm.toLinearEquiv.finiteDimensional
  have : Nontrivial F := e.toEquiv.nontrivial
  obtain ⟨c, hc0, R₀, hR₀, h⟩ : ∃ c > 0, ∃ R₀ > 0, ∀ x ∈ frontier Ω ∩ frontier Ω, ∀ r, 0 ≤ r →
      r ≤ R₀ → ENNReal.ofReal (c * r ^ (finrank ℝ F - 1)) ≤
        boundaryMeasure Ω (closedBall x r) := by
    refine hc.induction_on (p := fun s ↦ ∃ c > 0, ∃ R₀ > 0, ∀ x ∈ s ∩ frontier Ω, ∀ r, 0 ≤ r →
      r ≤ R₀ → ENNReal.ofReal (c * r ^ (finrank ℝ F - 1)) ≤ boundaryMeasure Ω (closedBall x r))
      ⟨1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨c, hc0, R₀, hR₀, h⟩
      exact ⟨c, hc0, R₀, hR₀, fun x hx ↦ h x ⟨hst hx.1, hx.2⟩⟩
    · rintro s t ⟨c, hc0, R₀, hR₀, h⟩ ⟨c', hc0', R₀', hR₀', h'⟩
      refine ⟨min c c', lt_min hc0 hc0', min R₀ R₀', lt_min hR₀ hR₀', fun x hx r hr hrR ↦ ?_⟩
      rcases hx.1 with hxs | hxt
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h x ⟨hxs, hx.2⟩ r hr (le_min_iff.1 hrR).1)
        gcongr
        exact min_le_left _ _
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h' x ⟨hxt, hx.2⟩ r hr (le_min_iff.1 hrR).2)
        gcongr
        exact min_le_right _ _
    · intro x hx
      obtain ⟨V, hV, h⟩ := hΩ.exists_nhds_forall_ofReal_mul_pow_le_boundaryMeasure_closedBall hx
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  -- A ball of radius `r ≤ R` contains the ball of radius `θ r`, where `θ = R₀ / max R₀ R ≤ 1`.
  have hM : 0 < max R₀ R := lt_max_of_lt_left hR₀
  refine ⟨c * (R₀ / max R₀ R) ^ (finrank ℝ F - 1), by positivity, fun x hx r hr hrR ↦ ?_⟩
  have hdim : ((finrank ℝ F : ℝ) - 1) = ((finrank ℝ F - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub finrank_pos, Nat.cast_one]
  rw [hdim, Real.rpow_natCast, mul_assoc, ← mul_pow]
  have hθ : R₀ / max R₀ R * r ≤ R₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (hrR.trans (le_max_right _ _)) hR₀.le
  exact (h x ⟨hx, hx⟩ _ (by positivity) hθ).trans <| measure_mono <| closedBall_subset_closedBall <|
    mul_le_of_le_one_left hr ((div_le_one hM).2 (le_max_left _ _))

end LowerGrowth

end Set
