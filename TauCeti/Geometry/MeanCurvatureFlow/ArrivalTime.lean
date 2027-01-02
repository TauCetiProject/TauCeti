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

The arrival time of a spacetime track at a point is the supremum of the nonnegative times at
which the track contains the point, with initial time zero. Suppose a track passes the
shrinking sphere tests of dimension `n > 0` from an initial set in a closed ball. Then at each
non-isolated point the arrival time of the closed track is bounded by that of the shrinking
ball, without any compactness or closedness of the initial set. The explicit shrinking solid
ball realizes the quadratic profile.

## References

The last-contact convention is that of T.-K. Lee, J. Zhu, *Arnold–Thom conjecture for the
arrival time of surfaces*, Duke Math. J. 175 (2026), arXiv:2405.19064v2, §2.1.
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

/-- Arrival time strictly exceeds a bound exactly when some contact does. -/
theorem lt_arrivalTime_iff {a : ℝ≥0∞} :
    a < W.arrivalTime x ↔ ∃ t : ℝ, (x, t) ∈ W ∧ a < ENNReal.ofReal t := by
  simp only [arrivalTime_def, lt_iSup_iff, exists_prop]

/-- Enlarging the track can only delay arrival. -/
@[gcongr]
theorem arrivalTime_mono {W' : Set (E × ℝ)} (h : W ⊆ W') (x : E) :
    W.arrivalTime x ≤ W'.arrivalTime x :=
  arrivalTime_le_iff.mpr fun _ ht _ => ofReal_le_arrivalTime_of_mem (h ht)

/-- The empty track has arrival time zero. -/
@[simp]
theorem arrivalTime_empty (x : E) : (∅ : Set (E × ℝ)).arrivalTime x = 0 := by
  simp [arrivalTime_def]

/-- The arrival time of a union of tracks is the supremum of their arrival times. -/
@[simp]
theorem arrivalTime_sUnion (S : Set (Set (E × ℝ))) (x : E) :
    (⋃₀ S).arrivalTime x = ⨆ W ∈ S, W.arrivalTime x := by
  refine eq_of_forall_lt_iff fun a => ?_
  simp only [lt_arrivalTime_iff, lt_iSup_iff, mem_sUnion]
  tauto

/-- The arrival time of a union of two tracks is the later of their arrival times. -/
@[simp]
theorem arrivalTime_union (W W' : Set (E × ℝ)) (x : E) :
    (W ∪ W').arrivalTime x = max (W.arrivalTime x) (W'.arrivalTime x) := by
  rw [← sUnion_pair, arrivalTime_sUnion, iSup_pair]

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

/-- Let `W` pass the shrinking sphere tests of dimension `n > 0` against an initial set `K`
contained in the closed ball of radius `R` about `c`. At each non-isolated point `x`, the
arrival time of the closure of `W` is at most `(R ^ 2 - dist x c ^ 2) / (2 * n)`, truncated at
zero. No compactness or closedness of `K` is assumed. -/
theorem arrivalTime_closure_le (h : W.AvoidsShrinkingSpheres K n) (hn : 0 < n)
    {c : E} {R : ℝ} (hK : K ⊆ Metric.closedBall c R) (x : E) [Filter.NeBot (𝓝[≠] x)] :
    (_root_.closure W).arrivalTime x ≤ ENNReal.ofReal ((R ^ 2 - dist x c ^ 2) / (2 * n)) := by
  refine arrivalTime_le_iff.mpr fun t hx ht => ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) * n), mul_comm t, le_sub_iff_add_le']
  -- As in `Set.AvoidsShrinkingSpheres.closure` and `Set.AvoidsShrinkingSpheres.exists_dist_sq`,
  -- pass a closed condition to the limit in the track point and the centre. Here the condition is
  -- an inequality, so no compactness is needed to extract a limiting initial contact.
  have hc := closure_minimal
    (t := {q : (E × ℝ) × E | dist q.1.1 q.2 ^ 2 + 2 * n * q.1.2 ≤ (R + dist c q.2) ^ 2})
    (fun ⟨⟨z, s⟩, d⟩ ⟨hw, hs, hne⟩ => by
      obtain ⟨y, hy, he⟩ := avoidsShrinkingSpheres_iff.mp h hw hs d hne
      rw [mem_ofPred_eq, ← he]
      gcongr
      exact (dist_triangle y c d).trans (by gcongr; exact hK hy))
    (isClosed_le (by fun_prop) (by fun_prop))
    (mem_closure_pos_ne_of_mem_closure hx ht (dense_compl_singleton x c))
  simpa using hc

end Set.AvoidsShrinkingSpheres
