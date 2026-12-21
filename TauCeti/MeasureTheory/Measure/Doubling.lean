/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Doubling measures

A measure `μ` on a pseudometric space is **doubling** with constant `D` (`TauCeti.IsDoubling`) if
`μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open ball. Together with local finiteness and positivity on
open sets, this is the defining property of a space of homogeneous type.

## Main results

* `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`.
* `TauCeti.IsDoubling.measure_ball_ne_top`: a locally finite doubling measure is finite on balls.
* `TauCeti.isUnifLocDoublingMeasure_of_isDoubling`: a doubling measure is uniformly locally
  doubling in Mathlib's sense (`IsUnifLocDoublingMeasure`).
* `TauCeti.secondCountableTopology_of_isDoubling`: a space of homogeneous type is second
  countable, by `TauCeti.secondCountableTopology_of_measure_ball_ne_top`.
* `TauCeti.measure_univ_lt_top_iff_isBounded`: on a space of homogeneous type, `μ(X) < ∞` exactly
  when `X` is bounded. If `X` is unbounded, a point `y` far from `x` has a ball `B(y, d(x, y)/2)`
  outside `B(x, R)` whose measure is at least `D⁻² μ(B(x, 1))`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- A measure `μ` is **doubling** with constant `D` if `μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open
ball `B(x, r)`. -/
def IsDoubling (μ : Measure X) (D : ℝ≥0) : Prop :=
  ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- The defining property of `TauCeti.IsDoubling`. -/
theorem isDoubling_iff :
    IsDoubling μ D ↔ ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  Iff.rfl

namespace IsDoubling

/-- The doubling inequality `μ(B(x, 2r)) ≤ D μ(B(x, r))`. -/
theorem measure_ball_two_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  hD x r

/-- A doubling measure is doubling with every larger constant. -/
theorem mono (hD : IsDoubling μ D) {D' : ℝ≥0} (h : D ≤ D') : IsDoubling μ D' := fun x r ↦
  (hD x r).trans (by gcongr)

/-- Iterated doubling: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`. -/
theorem measure_ball_two_pow_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) (k : ℕ) :
    μ (ball x (2 ^ k * r)) ≤ D ^ k * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x (2 ^ (k + 1) * r)) = μ (ball x (2 * (2 ^ k * r))) := by rw [pow_succ']; ring_nf
      _ ≤ D * μ (ball x (2 ^ k * r)) := hD x _
      _ ≤ D * (D ^ k * μ (ball x r)) := by gcongr
      _ = D ^ (k + 1) * μ (ball x r) := by rw [pow_succ']; ring

/-- A locally finite doubling measure is finite on every ball. -/
theorem measure_ball_ne_top [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x r) ≠ ∞ := by
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  have hr : r ≤ 2 ^ k * ε := by rw [div_lt_iff₀ hε] at hk; exact hk.le
  refine ne_top_of_le_ne_top ?_ ((measure_mono (ball_subset_ball hr)).trans
    (hD.measure_ball_two_pow_mul_le x ε k))
  exact ENNReal.mul_ne_top (by simp) (measure_mono hεs |>.trans_lt hμs).ne

/-- If a doubling measure assigns nonzero finite measure to some ball, its doubling constant is at
least `1`. -/
theorem one_le_of_measure_ball_ne_zero (hD : IsDoubling μ D) {x : X} {r : ℝ}
    (h0 : μ (ball x r) ≠ 0) (htop : μ (ball x r) ≠ ∞) : 1 ≤ D := by
  have hr : 0 < r := by
    by_contra! hle
    exact h0 (by simp [ball_eq_empty.2 hle])
  have hle : (1 : ℝ≥0∞) * μ (ball x r) ≤ (D : ℝ≥0∞) * μ (ball x r) := by
    rw [one_mul]
    exact (measure_mono (ball_subset_ball (by linarith))).trans (hD.measure_ball_two_mul_le x r)
  exact_mod_cast (ENNReal.mul_le_mul_iff_left h0 htop).1 hle

/-- A nonzero locally finite doubling measure has doubling constant at least `1`. -/
theorem one_le [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (hμ : μ ≠ 0) : 1 ≤ D := by
  have hμ0 : μ univ ≠ 0 := Measure.measure_univ_eq_zero.not.2 hμ
  obtain ⟨x⟩ : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hμ0 (by simp [univ_eq_empty_iff.2 h])
  obtain ⟨n, hn0⟩ : ∃ n : ℕ, μ (ball x n) ≠ 0 := by
    by_contra! h0
    exact hμ0 (by rw [← iUnion_ball_nat x]; exact measure_iUnion_null h0)
  exact hD.one_le_of_measure_ball_ne_zero hn0 (hD.measure_ball_ne_top x n)

end IsDoubling

/-- **Local doubling.** A doubling measure is uniformly locally doubling
(`IsUnifLocDoublingMeasure`). -/
theorem isUnifLocDoublingMeasure_of_isDoubling (hD : IsDoubling μ D) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨D ^ 2, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) x ↦ ?_⟩⟩
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 ^ 2 * ε)) :=
        measure_mono (closedBall_subset_ball (by nlinarith))
    _ ≤ D ^ 2 * μ (ball x ε) := by
        simpa using hD.measure_ball_two_pow_mul_le x ε 2
    _ ≤ D ^ 2 * μ (closedBall x ε) := by gcongr; exact ball_subset_closedBall

/-- **Separability.** A space of homogeneous type is second countable. -/
theorem secondCountableTopology_of_isDoubling [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : SecondCountableTopology X :=
  secondCountableTopology_of_measure_ball_ne_top (μ := μ) hD.measure_ball_ne_top

/-- **Bounded and unbounded spaces.** On a space of homogeneous type, `μ(X) < ∞` exactly when `X`
is bounded. -/
theorem measure_univ_lt_top_iff_isBounded [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    μ univ < ⊤ ↔ Bornology.IsBounded (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · simp [univ_eq_empty_iff.2 hX]
  constructor
  · intro hfin
    by_contra hunb
    -- every complement of a ball carries at least `D⁻² μ(B(x, 1))`
    have key (R : ℝ) : μ (ball x 1) ≤ D ^ 2 * μ (ball x R)ᶜ := by
      obtain ⟨y, hy⟩ : ∃ y, max (2 * R) 1 < dist y x := by
        by_contra! hle
        exact hunb ((isBounded_iff_subset_closedBall x).2 ⟨_, fun y _ ↦ hle y⟩)
      set ρ := dist y x
      have h1 : 1 < ρ := (le_max_right _ _).trans_lt hy
      have h2 : 2 * R < ρ := (le_max_left _ _).trans_lt hy
      calc μ (ball x 1) ≤ μ (ball y (2 ^ 2 * (ρ / 2))) := measure_mono fun z hz ↦ by
            rw [mem_ball] at hz ⊢
            linarith [dist_triangle z x y, dist_comm x y]
        _ ≤ D ^ 2 * μ (ball y (ρ / 2)) := by simpa using hD.measure_ball_two_pow_mul_le y _ 2
        _ ≤ D ^ 2 * μ (ball x R)ᶜ := by
            gcongr
            intro z hz hzx
            rw [mem_ball] at hz hzx
            linarith [dist_triangle y z x, dist_comm y z]
    have hlim : Tendsto (fun n : ℕ ↦ μ (ball x n)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ (ball x n)ᶜ)
        (fun _ ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun m n hmn ↦ compl_subset_compl.2 (ball_subset_ball (by exact_mod_cast hmn)))
        ⟨0, ne_top_of_le_ne_top hfin.ne (measure_mono (subset_univ _))⟩
      rwa [← compl_iUnion, iUnion_ball_nat, compl_univ, measure_empty] at h
    have hlim' := ENNReal.Tendsto.const_mul (a := (D : ℝ≥0∞) ^ 2) hlim
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    rw [mul_zero] at hlim'
    exact (measure_ball_pos μ x one_pos).ne'
      (le_antisymm (ge_of_tendsto' hlim' fun n ↦ key n) zero_le)
  · intro hb
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball x).1 hb
    exact (measure_mono hR).trans_lt (hD.measure_ball_ne_top x R).lt_top

end TauCeti
