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
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Doubling measures

A measure `μ` on a pseudometric space is **doubling** with constant `D` (`TauCeti.IsDoubling`) if
`μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open ball. Together with local finiteness and positivity on
open sets, this is the defining property of a space of homogeneous type.

## Main results

* `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`.
* `TauCeti.IsDoubling.measure_ball_ne_top`: a locally finite doubling measure is finite on balls.
* `TauCeti.isUnifLocDoublingMeasure_of_isDoubling`: a doubling measure is uniformly locally
  doubling in Mathlib's sense (`IsUnifLocDoublingMeasure`), with constant `D²`, since
  `μ(closedBall x (2r)) ≤ μ(B(x, 4r)) ≤ D² μ(closedBall x r)`.
* `TauCeti.secondCountableTopology_of_measure_ball_ne_top`: a pseudometric space carrying a
  measure that is positive on nonempty open sets and finite on balls is second countable, since a
  maximal family of disjoint balls of radius `ε / 2` is countable; in particular
  (`TauCeti.secondCountableTopology_of_isDoubling`) a space of homogeneous type is separable.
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

end IsDoubling

/-- **Local doubling.** A doubling measure with constant `D` is uniformly locally doubling in the
sense of Mathlib's `IsUnifLocDoublingMeasure`, with constant `D²` for closed balls of every
radius. -/
theorem isUnifLocDoublingMeasure_of_isDoubling (hD : IsDoubling μ D) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨D ^ 2, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) x ↦ ?_⟩⟩
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 ^ 2 * ε)) :=
        measure_mono (closedBall_subset_ball (by nlinarith))
    _ ≤ D ^ 2 * μ (ball x ε) := by
        simpa using hD.measure_ball_two_pow_mul_le x ε 2
    _ ≤ D ^ 2 * μ (closedBall x ε) := by gcongr; exact ball_subset_closedBall

/-- **Separability from a measure.** A pseudometric space with a measure that is positive on
nonempty open sets and finite on every ball is second countable. For `ε > 0`, Vitali's lemma
gives a family of disjoint balls of radius `ε / 2` whose centres are `ε`-dense; the centres in
each ball `B(x₀, n)` are countable, since their balls have positive measure and lie in a ball of
finite measure. -/
theorem secondCountableTopology_of_measure_ball_ne_top [OpensMeasurableSpace X]
    [μ.IsOpenPosMeasure] (h : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) :
    SecondCountableTopology X := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨∅, countable_empty, fun x ↦ isEmptyElim x⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨u, -, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun y : X ↦ ball y (ε / 2)) univ (fun _ ↦ ε / 2) 2 one_lt_two (fun _ _ ↦ hε2.le) (ε / 2)
    (fun _ _ ↦ le_rfl) (fun y _ ↦ nonempty_ball.2 hε2)
  refine ⟨u, ?_, fun y ↦ ?_⟩
  · have hu : u = ⋃ n : ℕ, u ∩ ball x₀ n := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_ball, exists_and_left, iff_self_and]
      exact fun _ ↦ exists_nat_gt _
    rw [hu]
    refine countable_iUnion fun n ↦ ?_
    have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (As := fun i : ↥(u ∩ ball x₀ n) ↦ ball (i : X) (ε / 2)) (fun _ ↦ measurableSet_ball)
      (fun i j hij ↦ hdisj i.property.1 j.property.1 (Subtype.coe_injective.ne hij))
      (ne_top_of_le_ne_top (h x₀ (n + ε / 2)) (measure_mono (iUnion_subset fun i z hz ↦
        mem_ball.2 ((dist_triangle z i x₀).trans_lt
          (add_comm (n : ℝ) _ ▸ add_lt_add hz (mem_ball.1 i.property.2))))))
    simp only [measure_ball_pos μ _ hε2, ofPred_true] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  · obtain ⟨z, hz, ⟨w, hw₁, hw₂⟩, -⟩ := hcov y (mem_univ y)
    refine ⟨z, hz, (dist_triangle y w z).trans ?_⟩
    rw [mem_ball] at hw₁ hw₂
    linarith [dist_comm y w]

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
