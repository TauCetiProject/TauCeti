/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeanCurvatureFlow.SphereAvoidance
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity

/-!
# Arrival time of a spacetime track

Following the last-contact convention of Lee–Zhu (§2.1), we take initial time zero.
Shrinking sphere tests bound arrival times even after closing the track. Passing the
inequality to the limit before varying the centre avoids any compactness requirement
on the initial set. The explicit shrinking solid ball realizes the quadratic profile.
-/

public noncomputable section

open Set Topology

open scoped ENNReal

namespace Set

variable {E : Type*} {W : Set (E × ℝ)} {x : E}

/-- Supremum of nonnegative times at which the track contains a point, extended by
zero at points never visited. Negative times contribute zero. -/
def arrivalTime (W : Set (E × ℝ)) (x : E) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : (x, t) ∈ W, ENNReal.ofReal t

/-- The defining supremum over all contacts at a point. -/
theorem arrivalTime_def (W : Set (E × ℝ)) (x : E) :
    W.arrivalTime x = ⨆ t : ℝ, ⨆ _ : (x, t) ∈ W, ENNReal.ofReal t := (rfl)

/-- Every contact gives a lower bound for the arrival time. -/
theorem ofReal_le_arrivalTime_of_mem {t : ℝ} (h : (x, t) ∈ W) :
    ENNReal.ofReal t ≤ W.arrivalTime x := by
  rw [arrivalTime_def]
  exact le_iSup₂_of_le t h le_rfl

/-- An upper bound on arrival time is equivalent to a bound at every positive contact. -/
theorem arrivalTime_le_iff {a : ℝ≥0∞} :
    W.arrivalTime x ≤ a ↔ ∀ t : ℝ, (x, t) ∈ W → 0 < t → ENNReal.ofReal t ≤ a := by
  simp only [arrivalTime_def, iSup_le_iff]
  refine ⟨fun h t ht _ => h t ht, fun h t ht => ?_⟩
  rcases le_or_gt t 0 with h' | h'
  · simp [ENNReal.ofReal_of_nonpos h']
  exact h t ht h'

/-- The shrinking solid ball has the quadratic arrival profile truncated at zero.
In a metric space its value at the centre is the extinction time. -/
theorem arrivalTime_shrinkingBall [Dist E] (c x : E) (R : ℝ) {n : ℕ} (hn : 0 < n) :
    arrivalTime {p : E × ℝ | 0 ≤ p.2 ∧ dist p.1 c ^ 2 + 2 * n * p.2 ≤ R ^ 2} x =
      ENNReal.ofReal ((R ^ 2 - dist x c ^ 2) / (2 * n)) := by
  have hp : 0 < (2 : ℝ) * n := by positivity
  have contact (t : ℝ) :
      t ≤ (R ^ 2 - dist x c ^ 2) / (2 * n) ↔ dist x c ^ 2 + 2 * n * t ≤ R ^ 2 := by
    rw [le_div_iff₀ hp, mul_comm t, le_sub_iff_add_le', add_comm (dist x c ^ 2)]
  refine le_antisymm (arrivalTime_le_iff.mpr fun t ht _ =>
    ENNReal.ofReal_le_ofReal ((contact t).mpr ht.2)) ?_
  rcases le_total ((R ^ 2 - dist x c ^ 2) / (2 * n)) 0 with h | h
  · simp [ENNReal.ofReal_of_nonpos h]
  exact ofReal_le_arrivalTime_of_mem ⟨h, (contact _).mp le_rfl⟩

end Set

namespace Set.AvoidsShrinkingSpheres

variable {E : Type*} [PseudoMetricSpace E] {W : Set (E × ℝ)} {K : Set E} {n : ℕ}

/-- If the initial set lies in a closed ball, the closed track arrives no later than
the corresponding shrinking ball at each non-isolated point.

This adapts the two-stage limit and the treatment of inseparable centres from
`Set.AvoidsShrinkingSpheres.closure` and `Set.AvoidsShrinkingSpheres.exists_dist_sq`.
Passing inequalities to the limit removes the need for compactness to extract witnesses. -/
theorem arrivalTime_closure_le (h : W.AvoidsShrinkingSpheres K n) (hn : 0 < n)
    {c : E} {R : ℝ} (hK : K ⊆ Metric.closedBall c R) (x : E) [Filter.NeBot (𝓝[≠] x)] :
    (_root_.closure W).arrivalTime x ≤ ENNReal.ofReal ((R ^ 2 - dist x c ^ 2) / (2 * n)) := by
  refine arrivalTime_le_iff.mpr fun t hx ht => ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) * n), mul_comm t, le_sub_iff_add_le']
  let B (d : E) := {p : E × ℝ | dist p.1 d ^ 2 + 2 * n * p.2 ≤ (R + dist c d) ^ 2}
  have closed (d : E) : IsClosed (B d) := isClosed_le (by fun_prop) continuous_const
  have test (d : E) (hd : x ≠ d) : (x, t) ∈ B d := by
    -- At d use x as a second test centre. The second alternative is closed and
    -- survives at the limit only if both centres give identical distances.
    have hu : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hz : IsClosed {p : E × ℝ | dist p.1 d = 0} :=
      isClosed_eq (continuous_fst.dist continuous_const) continuous_const
    suffices (x, t) ∈ B d ∪ ({p : E × ℝ | dist p.1 d = 0} ∩ B x) by
      rcases this with h' | ⟨he, h'⟩
      · exact h'
      have eq (y : E) : dist y x = dist y d := dist_congr_left he
      simpa only [B, mem_ofPred_eq, eq] using h'
    refine closure_minimal ?_ ((closed d).union (hz.inter (closed x)))
      (hu.inter_closure (t := W) ⟨ht, hx⟩)
    rintro ⟨z, s⟩ ⟨hs, hw⟩
    have bound (a : E) (ha : z ≠ a) : (z, s) ∈ B a := by
      obtain ⟨y, hy, he⟩ := avoidsShrinkingSpheres_iff.mp h hw hs a ha
      simp only [B, mem_ofPred_eq]
      rw [← he]
      exact pow_le_pow_left₀ dist_nonneg
        ((dist_triangle y c a).trans (add_le_add_left (Metric.mem_closedBall.mp (hK hy)) _)) 2
    by_cases hzd : z = d
    · subst z
      exact Or.inr ⟨dist_self d, bound x hd.symm⟩
    exact Or.inl (bound d hzd)
  have hc := closure_minimal (s := {x}ᶜ)
    (t := {d : E | dist x d ^ 2 + 2 * n * t ≤ (R + dist c d) ^ 2})
    (fun d hd => test d (Ne.symm hd)) (isClosed_le (by fun_prop) (by fun_prop))
    (dense_compl_singleton x c)
  simpa using hc

end Set.AvoidsShrinkingSpheres
