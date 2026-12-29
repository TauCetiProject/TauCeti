/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.Perturbation

/-!
# Gibbs measures of a potential

Let `T` be a map of a pseudometric space and `φ` a potential of finite topological pressure `P`; the
space need not be compact. The Bowen ball `B_n(x, ε)` consists of the points `y` with
`dist (T^k y) (T^k x) < ε` for all `k < n`. A measure `μ` is a *Gibbs measure* for `φ` if at every
small scale `ε` the mass of `B_n(x, ε)` is comparable with `exp (-n P + S_n φ x)`, up to a factor
that depends on `ε` but not on `x` and `n ≥ 1`. The definition is total: it normalizes by the real
number `P.toReal`, which is `0` for infinite pressure, so it is the classical notion only when the
pressure is finite.

These are the Gibbs measures of thermodynamic formalism for a single map. The Gibbs measures of a
specification of conditional probabilities are in `TauCeti/Probability/Gibbs`.

## Main definitions

* `TauCeti.IsGibbsMeasure T φ μ`: the measure `μ` is a Gibbs measure for the potential `φ`.

## Main results

* `TauCeti.IsGibbsMeasure.exists_pressureNetSum_le`: if there is a finite Gibbs measure, the
  pressure sums are at most `C exp (n P)`.
* `TauCeti.IsGibbsMeasure.topologicalPressure_ne_top`: if there is a finite Gibbs measure, the
  pressure is finite.
* `TauCeti.IsGibbsMeasure.isOpenPosMeasure`: a Gibbs measure gives positive mass to every nonempty
  open set.
* `TauCeti.IsGibbsMeasure.isFiniteMeasure`, `TauCeti.IsGibbsMeasure.isBounded_range`: on a compact
  space, a Gibbs measure is finite and its potential is bounded.
* `TauCeti.IsGibbsMeasure.hasBowenProperty`: a potential that has a Gibbs measure has the Bowen
  property.
* `TauCeti.IsGibbsMeasure.isGibbsMeasure_iff_exists_abs_sub_le`: a Gibbs measure for `φ` is one for
  `ψ` exactly when `S_n φ - n P(φ)` and `S_n ψ - n P(ψ)` differ by a bounded amount. So the Gibbs
  measures do not change when a constant (`TauCeti.isGibbsMeasure_add_const_iff`) or the
  coboundary of a bounded function (`TauCeti.isGibbsMeasure_add_coboundary_iff`) is added to the
  potential.
* `TauCeti.IsGibbsMeasure.exists_measureReal_dynEntourage_ball_le_mul`: two Gibbs measures for the
  same potential give comparable masses to Bowen balls.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics ExpGrowth Filter MeasureTheory Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {T : X → X} {φ ψ : X → ℝ}
  {μ ν : Measure X}

/-- A measure `μ` is a **Gibbs measure** for the potential `φ` and the map `T` if for every
sufficiently small `ε > 0` there is `K ≥ 1` with
`K⁻¹ ≤ μ (B_n(x, ε)) / exp (-n P + S_n φ x) ≤ K` for all `x` and `n ≥ 1`, where
`P = (topologicalPressure T φ).toReal` and `B_n(x, ε)` is the open Bowen ball. This is the classical
notion when the topological pressure of `φ` is finite; for infinite pressure `P` is `0`. -/
def IsGibbsMeasure (T : X → X) (φ : X → ℝ) (μ : Measure X) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K ≥ 1, ∀ x, ∀ n : ℕ, 1 ≤ n →
    μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) /
      Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ∈ Icc K⁻¹ K

/-- The defining property of a Gibbs measure. -/
theorem isGibbsMeasure_iff :
    IsGibbsMeasure T φ μ ↔ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K ≥ 1, ∀ x, ∀ n : ℕ, 1 ≤ n →
      μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) /
        Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ∈ Icc K⁻¹ K :=
  Iff.rfl

/-- The defining property of a Gibbs measure, as a lower and an upper bound for the mass of the
Bowen balls. -/
theorem isGibbsMeasure_iff_le :
    IsGibbsMeasure T φ μ ↔ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K ≥ 1, ∀ x, ∀ n : ℕ, 1 ≤ n →
      K⁻¹ * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
          μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ∧
        μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ≤
          K * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) := by
  simp only [isGibbsMeasure_iff, mem_Icc, le_div_iff₀ (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]

/-- Comparing a lower bound with constant `K₁⁻¹` and an upper bound with constant `K₂`. -/
private theorem sub_le_log_add_log {K₁ K₂ a b : ℝ} (h₁ : 1 ≤ K₁) (h₂ : 1 ≤ K₂)
    (h : K₁⁻¹ * Real.exp a ≤ K₂ * Real.exp b) : a - b ≤ Real.log K₁ + Real.log K₂ := by
  have : 0 < K₁ := one_pos.trans_le h₁
  have : 0 < K₂ := one_pos.trans_le h₂
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_exp, Real.log_exp] at hlog
  linarith

namespace IsGibbsMeasure

/-- For a finite measure, the lower bound for the mass of Bowen balls holds at every scale, not only
at small ones. The upper bound need not hold at large scales: above the diameter the Bowen balls
are the whole space. -/
theorem exists_inv_mul_exp_le_measureReal_dynEntourage_ball [IsFiniteMeasure μ]
    (h : IsGibbsMeasure T φ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 1, ∀ x, ∀ n : ℕ, 1 ≤ n →
      K⁻¹ * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) := by
  obtain ⟨ε₀, hε₀, h⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨K, hK, h⟩ := h (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)
  have hsub : {p : X × X | dist p.1 p.2 < min ε ε₀} ⊆ {p | dist p.1 p.2 < ε} := fun p hp ↦ by
    rw [mem_ofPred_eq] at hp ⊢
    exact hp.trans_le (min_le_left _ _)
  exact ⟨K, hK, fun x n hn ↦ (h x n hn).1.trans <|
    measureReal_mono <| SetRel.ball_mono (dynEntourage_monotone T n hsub) x⟩

/-- **Pressure sums of a potential with a Gibbs measure.** If a measurable map has a finite Gibbs
measure for `φ`, then at every scale `ε > 0` the pressure sums over the `(n, ε)`-nets are at most
`C exp (n P)`, where `P = (topologicalPressure T φ).toReal` and `C` does not depend on `n`. -/
theorem exists_pressureNetSum_le [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (h : IsGibbsMeasure T φ μ) (hT : Measurable T) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal)) := by
  obtain ⟨K, hK, h⟩ := h.exists_inv_mul_exp_le_measureReal_dynEntourage_ball hε
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨K * (μ.real univ + 1), by positivity, fun n hn ↦ pressureNetSum_le_iff.2 fun s hs ↦ ?_⟩
  let P := (topologicalPressure T φ).toReal
  let B (x : X) : Set X := (dynEntourage T {p | dist p.1 p.2 < ε} n).ball x
  have hB (x : X) : MeasurableSet (B x) :=
    have h : B x = ⋂ k < n, T^[k] ⁻¹' Metric.ball (T^[k] x) ε := by
      ext y
      simp [B, SetRel.mem_ball, mem_dynEntourage]
    h ▸ .iInter fun k ↦ .iInter fun _ ↦ hT.iterate k Metric.isOpen_ball.measurableSet
  -- The open Bowen balls lie in the closed ones, which are disjoint for the points of a net.
  have hsub (x : X) : B x ⊆ (dynEntourage T {p | dist p.1 p.2 ≤ ε} n).inv.ball x := fun y hy ↦ by
    simp only [B, SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] at hy ⊢
    exact fun k hk ↦ dist_comm (T^[k] y) _ ▸ (hy k hk).le
  have hdisj : (s : Set X).PairwiseDisjoint B := hs.2.mono hsub
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle (x : X) : Real.exp (birkhoffSum T φ n x) ≤ K * Real.exp (n * P) * μ.real (B x) := by
    have hx := h x n hn
    rw [Real.exp_add, Real.exp_neg, inv_mul_le_iff₀ hK₀, inv_mul_le_iff₀ (Real.exp_pos _)] at hx
    exact hx.trans_eq (by ring)
  calc ∑ x ∈ s, Real.exp (birkhoffSum T φ n x)
      ≤ ∑ x ∈ s, K * Real.exp (n * P) * μ.real (B x) := Finset.sum_le_sum fun x _ ↦ hle x
    _ = K * Real.exp (n * P) * μ.real (⋃ x ∈ s, B x) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj fun x _ ↦ hB x]
    _ ≤ K * Real.exp (n * P) * (μ.real univ + 1) := by
        gcongr
        exact (measureReal_mono (subset_univ _)).trans (by linarith)
    _ = K * (μ.real univ + 1) * Real.exp (n * P) := by ring

/-- **Finiteness of the pressure.** A potential with a finite Gibbs measure for a measurable map has
pressure `< ∞`. So for finite measures `TauCeti.IsGibbsMeasure` is never the degenerate condition in
which an infinite pressure is replaced by `0`. -/
theorem topologicalPressure_ne_top [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (h : IsGibbsMeasure T φ μ) (hT : Measurable T) : topologicalPressure T φ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (topologicalPressure T φ).toReal) ?_
  refine (topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le T φ).trans_le
    (iSup₂_le fun ε hε ↦ ?_)
  obtain ⟨C, hC, hle⟩ := h.exists_pressureNetSum_le hT hε
  rw [netPressureEntourage_def]
  calc expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε})
      ≤ expGrowthSup fun n : ℕ ↦ ENNReal.ofReal C *
          EReal.exp (((topologicalPressure T φ).toReal : EReal) * n) := by
        refine expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        refine (hle n hn).trans_eq ?_
        dsimp only
        rw [ENNReal.ofReal_mul hC.le, mul_comm (n : ℝ), ← EReal.coe_natCast, ← EReal.coe_mul,
          EReal.exp_coe]
    _ = _ := by
        rw [expGrowthSup_const_mul (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top,
          expGrowthSup_exp]

/-- A Gibbs measure gives positive mass to every nonempty open set. -/
theorem isOpenPosMeasure (h : IsGibbsMeasure T φ μ) : μ.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨ε₀, hε₀, h⟩ := isGibbsMeasure_iff_le.1 h
    obtain ⟨K, hK, h⟩ := h (min δ ε₀) (lt_min hδ hε₀) (min_le_right _ _)
    have hpos : 0 < μ.real ((dynEntourage T {p | dist p.1 p.2 < min δ ε₀} 1).ball x) :=
      (mul_pos (inv_pos.2 (one_pos.trans_le hK)) (Real.exp_pos _)).trans_le (h x 1 le_rfl).1
    rw [measureReal_def] at hpos
    refine ((ENNReal.toReal_pos_iff.1 hpos).1.trans_le (measure_mono fun y hy ↦ hball ?_)).ne'
    rw [dynEntourage_one, SetRel.mem_ball, mem_ofPred_eq] at hy
    exact hy.trans_le (min_le_left _ _)

/-- On a compact space, a Gibbs measure is finite. -/
theorem isFiniteMeasure [CompactSpace X] (h : IsGibbsMeasure T φ μ) : IsFiniteMeasure μ := by
  obtain ⟨ε, hε, h⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨K, hK, h⟩ := h ε hε le_rfl
  have : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨_, Metric.ball_mem_nhds x hε, by
    have hpos := (mul_pos (inv_pos.2 (one_pos.trans_le hK)) (Real.exp_pos _)).trans_le
      (h x 1 le_rfl).1
    rw [dynEntourage_one, Metric.ball_eq_ball', measureReal_def] at hpos
    exact (ENNReal.toReal_pos_iff.1 hpos).2⟩⟩
  infer_instance

/-- On a compact space, the bounds for the mass of the Bowen balls of a Gibbs measure hold for all
lengths `n`, including `n = 0`. -/
theorem exists_forall_inv_mul_exp_le_and_le_mul_exp [CompactSpace X] (h : IsGibbsMeasure T φ μ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K ≥ 1, ∀ x, ∀ n : ℕ,
      K⁻¹ * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) ≤
          μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ∧
        μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ≤
          K * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x) := by
  have := h.isFiniteMeasure
  obtain ⟨ε₀, hε₀, h⟩ := isGibbsMeasure_iff_le.1 h
  refine ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨K, hK, h⟩ := h ε hε hle
  have hK₀ : 0 < K := one_pos.trans_le hK
  set m := μ.real univ
  refine ⟨max K (max m m⁻¹), hK.trans (le_max_left _ _), fun x n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : 0 < m := (mul_pos (inv_pos.2 hK₀) (Real.exp_pos _)).trans_le
      ((h x 1 le_rfl).1.trans (measureReal_mono (subset_univ _)))
    have huniv : (dynEntourage T {p | dist p.1 p.2 < ε} 0).ball x = univ := by
      simp [SetRel.ball]
    simp only [huniv, Nat.cast_zero, zero_mul, neg_zero, birkhoffSum_zero, Pi.zero_apply, add_zero,
      Real.exp_zero, mul_one]
    exact ⟨inv_le_of_inv_le₀ hm ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans (le_max_right _ _)⟩
  · refine ⟨le_trans ?_ (h x n hn).1, (h x n hn).2.trans ?_⟩ <;> gcongr <;> exact le_max_left _ _

/-- **A potential with a Gibbs measure is bounded**, on a compact space. By the bounds for `n = 1`,
`exp (φ x)` is comparable with the mass of the ball of radius `ε` about `x`, which contains one of
finitely many balls of radius `ε / 2`. -/
theorem isBounded_range [CompactSpace X] (h : IsGibbsMeasure T φ μ) :
    Bornology.IsBounded (range φ) := by
  have := h.isFiniteMeasure
  obtain ⟨ε, hε, h⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨K₁, hK₁, h₁⟩ := h (ε / 2) (half_pos hε) (half_le_self hε.le)
  obtain ⟨K₂, hK₂, h₂⟩ := h ε hε le_rfl
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  let P := (topologicalPressure T φ).toReal
  have hlow (x : X) : K₁⁻¹ * Real.exp (φ x - P) ≤ μ.real (Metric.ball x (ε / 2)) := by
    simpa [Metric.ball_eq_ball', P, neg_add_eq_sub] using (h₁ x 1 le_rfl).1
  have hup (x : X) : μ.real (Metric.ball x ε) ≤ K₂ * Real.exp (φ x - P) := by
    simpa [Metric.ball_eq_ball', P, neg_add_eq_sub] using (h₂ x 1 le_rfl).2
  refine isBounded_iff_bddBelow_bddAbove.2 ⟨?_, ?_⟩
  · obtain ⟨t, -, ht, hcov⟩ :=
      finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
    refine (ht.bddBelow_biUnion (S := fun y ↦ φ '' Metric.ball y (ε / 2))).2 (fun y _ ↦ ?_)
      |>.mono ?_
    · have hpos : 0 < μ.real (Metric.ball y (ε / 2)) :=
        (mul_pos (inv_pos.2 hK₁') (Real.exp_pos _)).trans_le (hlow y)
      refine ⟨Real.log (μ.real (Metric.ball y (ε / 2)) / K₂) + P, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity), div_le_iff₀' hK₂']
      refine (measureReal_mono (Metric.ball_subset_ball' ?_)).trans (hup x)
      linarith [Metric.mem_ball'.1 hx]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
      exact mem_biUnion hy (mem_image_of_mem φ hxy)
  · refine ⟨Real.log (K₁ * (μ.real univ + 1)) + P, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← sub_le_iff_le_add, Real.le_log_iff_exp_le (by positivity), ← inv_mul_le_iff₀ hK₁']
    exact (hlow x).trans ((measureReal_mono (subset_univ _)).trans (by linarith))

/-- **A potential with a Gibbs measure has the Bowen property**: its Birkhoff sums along orbit
segments that stay close differ by a uniformly bounded amount. -/
theorem hasBowenProperty (h : IsGibbsMeasure T φ μ) : HasBowenProperty T φ := by
  -- If the orbits of `x` and `y` are `ε / 2`-close up to time `n`, then
  -- `B_n(x, ε / 2) ⊆ B_n(y, ε)`, so the bounds for the masses compare the Birkhoff sums.
  obtain ⟨ε, hε, h⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨K₁, hK₁, h₁⟩ := h (ε / 2) (half_pos hε) (half_le_self hε.le)
  obtain ⟨K₂, hK₂, h₂⟩ := h ε hε le_rfl
  have hC : 0 ≤ Real.log K₁ + Real.log K₂ := add_nonneg (Real.log_nonneg hK₁) (Real.log_nonneg hK₂)
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  have key (n : ℕ) (x y : X) (hxy : ∀ j < n, dist (T^[j] x) (T^[j] y) ≤ ε / 2) :
      birkhoffSum T φ n x - birkhoffSum T φ n y ≤ Real.log K₁ + Real.log K₂ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC
    have hx := (h₁ x n hn).1
    have hy := h₂ y n hn
    have hfin : μ ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball y) ≠ ⊤ := by
      have hpos := (mul_pos (inv_pos.2 hK₂') (Real.exp_pos _)).trans_le hy.1
      rw [measureReal_def] at hpos
      exact (ENNReal.toReal_pos_iff.1 hpos).2.ne
    have hsub : (dynEntourage T {p | dist p.1 p.2 < ε / 2} n).ball x ⊆
        (dynEntourage T {p | dist p.1 p.2 < ε} n).ball y := fun z hz ↦ by
      simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq] at hz ⊢
      exact fun k hk ↦ by
        linarith [dist_triangle (T^[k] z) (T^[k] x) (T^[k] y), hz k hk, hxy k hk]
    have hle := sub_le_log_add_log hK₁ hK₂ ((hx.trans (measureReal_mono hsub hfin)).trans hy.2)
    linarith
  exact hasBowenProperty_iff.2 ⟨ε / 2, half_pos hε, _, hC, fun n x y hxy ↦
    abs_sub_le_iff.2 ⟨key n x y hxy, key n y x fun j hj ↦ dist_comm (T^[j] x) _ ▸ hxy j hj⟩⟩

/-- Two Gibbs measures for the same potential give comparable masses to Bowen balls. -/
theorem exists_measureReal_dynEntourage_ball_le_mul (hμ : IsGibbsMeasure T φ μ)
    (hν : IsGibbsMeasure T φ ν) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ K ≥ 1, ∀ x, ∀ n : ℕ, 1 ≤ n →
      μ.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ≤
        K * ν.real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) := by
  obtain ⟨ε₁, hε₁, hμ⟩ := isGibbsMeasure_iff_le.1 hμ
  obtain ⟨ε₂, hε₂, hν⟩ := isGibbsMeasure_iff_le.1 hν
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle ↦ ?_⟩
  obtain ⟨K₁, hK₁, h₁⟩ := hμ ε hε (hle.trans (min_le_left _ _))
  obtain ⟨K₂, hK₂, h₂⟩ := hν ε hε (hle.trans (min_le_right _ _))
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le hK₁ hK₂, fun x n hn ↦ ?_⟩
  refine (h₁ x n hn).2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hK₂').1 (h₂ x n hn).1) hK₁'.le

/-- If the normalized Birkhoff sums `S_n φ - n P(φ)` and `S_n ψ - n P(ψ)` differ by a bounded
amount, then every Gibbs measure for `φ` is one for `ψ`. -/
theorem of_abs_sub_le (h : IsGibbsMeasure T φ μ) {C : ℝ}
    (hC : ∀ x, ∀ n : ℕ, 1 ≤ n →
      |(birkhoffSum T φ n x - n * (topologicalPressure T φ).toReal) -
        (birkhoffSum T ψ n x - n * (topologicalPressure T ψ).toReal)| ≤ C) :
    IsGibbsMeasure T ψ μ := by
  obtain ⟨ε₀, hε₀, h⟩ := isGibbsMeasure_iff_le.1 h
  refine isGibbsMeasure_iff_le.2 ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨K, hK, h⟩ := h ε hε hle
  have hK' : 0 < K := one_pos.trans_le hK
  refine ⟨K * Real.exp |C|, one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (abs_nonneg C)),
    fun x n hn ↦ ?_⟩
  have hb := h x n hn
  have hd := abs_le.1 ((hC x n hn).trans (le_abs_self C))
  constructor
  · refine le_trans ?_ hb.1
    rw [mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (inv_pos.2 hK').le
  · refine hb.2.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK'.le

/-- **Potentials with a common Gibbs measure.** A Gibbs measure for `φ` is one for `ψ` if and only
if the normalized Birkhoff sums `S_n φ - n P(φ)` and `S_n ψ - n P(ψ)` differ by a bounded amount. -/
theorem isGibbsMeasure_iff_exists_abs_sub_le (h : IsGibbsMeasure T φ μ) :
    IsGibbsMeasure T ψ μ ↔ ∃ C, ∀ x, ∀ n : ℕ, 1 ≤ n →
      |(birkhoffSum T φ n x - n * (topologicalPressure T φ).toReal) -
        (birkhoffSum T ψ n x - n * (topologicalPressure T ψ).toReal)| ≤ C := by
  refine ⟨fun h' ↦ ?_, fun ⟨_, hC⟩ ↦ h.of_abs_sub_le hC⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨ε₂, hε₂, h₂⟩ := isGibbsMeasure_iff_le.1 h'
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ _ (lt_min hε₁ hε₂) (min_le_left _ _)
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ _ (lt_min hε₁ hε₂) (min_le_right _ _)
  refine ⟨Real.log K₁ + Real.log K₂, fun x n hn ↦ ?_⟩
  have hb₁ := h₁ x n hn
  have hb₂ := h₂ x n hn
  have hle₁ := sub_le_log_add_log hK₁ hK₂ (hb₁.1.trans hb₂.2)
  have hle₂ := sub_le_log_add_log hK₂ hK₁ (hb₂.1.trans hb₁.2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IsGibbsMeasure

/-- Adding a constant to a potential of finite pressure does not change its Gibbs measures. -/
theorem isGibbsMeasure_add_const_iff (hP : topologicalPressure T φ ≠ ⊤)
    (hP' : topologicalPressure T φ ≠ ⊥) (c : ℝ) :
    IsGibbsMeasure T (fun x ↦ φ x + c) μ ↔ IsGibbsMeasure T φ μ := by
  have hnorm (x : X) (n : ℕ) : birkhoffSum T (fun x ↦ φ x + c) n x -
      n * (topologicalPressure T fun x ↦ φ x + c).toReal =
        birkhoffSum T φ n x - n * (topologicalPressure T φ).toReal := by
    rw [topologicalPressure_add_const, EReal.toReal_add hP hP' (EReal.coe_ne_top c)
      (EReal.coe_ne_bot c), EReal.toReal_coe]
    simp only [birkhoffSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  exact ⟨fun h ↦ h.of_abs_sub_le (C := 0) fun x n _ ↦ by simp [hnorm],
    fun h ↦ h.of_abs_sub_le (C := 0) fun x n _ ↦ by simp [hnorm]⟩

/-- Adding the coboundary `ψ ∘ T - ψ` of a bounded function `ψ` to a potential does not change its
Gibbs measures. -/
theorem isGibbsMeasure_add_coboundary_iff {c : ℝ} (hψ : ∀ x, |ψ x| ≤ c) :
    IsGibbsMeasure T (φ + (ψ ∘ T - ψ)) μ ↔ IsGibbsMeasure T φ μ := by
  have hsum (x : X) (n : ℕ) : birkhoffSum T (φ + (ψ ∘ T - ψ)) n x =
      birkhoffSum T φ n x + (ψ (T^[n] x) - ψ x) := by
    rw [birkhoffSum_add_apply, birkhoffSum_comp_sub_self_apply]
  constructor
  all_goals
    refine fun h ↦ h.of_abs_sub_le (C := 2 * c) fun x n _ ↦ ?_
    rw [topologicalPressure_add_coboundary hψ, hsum]
    have h₁ := abs_le.1 (hψ (T^[n] x))
    have h₂ := abs_le.1 (hψ x)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end TauCeti
