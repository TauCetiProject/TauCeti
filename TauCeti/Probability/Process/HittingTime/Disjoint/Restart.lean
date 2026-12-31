/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime.Disjoint
public import TauCeti.Probability.Process.PathLaw.Shift
public import TauCeti.Probability.Process.StoppedValue.Iterate
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Disjoint hits and iterated restarts of a path

For a path starting in a set `A`, restart the path at each successive disjoint hit of `A`. If all
disjoint hits are finite, the skeleton and the durations of the path on `A` are the starting points
and the stopping times of these iterated restarts. This connects the successive disjoint hits with
the strong Markov iteration
`MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`.

## Main results

* `TauCeti.Probability.disjointHits_one_of_mem`: for a path starting in `A`, the second disjoint
  hit is the first visit to a point of `A` other than the starting point.
* `TauCeti.Probability.skeleton_eq_disjointRestart` and
  `TauCeti.Probability.durations_eq_disjointRestart`: the skeleton and the durations in terms of
  iterated restarts.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace TauCeti.Probability

variable {S : Type*} {A : Set S} {ω : ℕ → S}

/-- For a path starting in `A`, the second disjoint hit of `A` is the first visit to a point of
`A` other than the starting point. -/
theorem disjointHits_one_of_mem (h0 : ω 0 ∈ A) :
    disjointHits A ω 1 = hittingAfter ω (A \ {ω 0}) 0 := by
  have hz : disjointHits A ω 0 = ((0 : ℕ) : WithTop ℕ) := by
    rw [disjointHits_zero, Nat.cast_zero]
    exact hittingAfter_eq_start h0
  rw [disjointHits_succ_of_eq hz, Nat.zero_add]
  exact hittingAfter_succ_of_notMem (u := fun k (η : ℕ → S) ↦ η k) (by simp)

/-- If a path is in `A` at time `t`, the second disjoint hit of the path restarted at time `t`,
plus `t`, is the first later visit to a point of `A` other than `ω t`. -/
theorem disjointHits_one_shift_iterate_add {t : ℕ} (ht : ω t ∈ A) :
    disjointHits A ((shift S)^[t] ω) 1 + t = hittingAfter ω (A \ {ω t}) (t + 1) := by
  have hθ0 : (shift S)^[t] ω 0 = ω t := by simp [shift_iterate_apply]
  have hz : disjointHits A ((shift S)^[t] ω) 0 = ((0 : ℕ) : WithTop ℕ) := by
    rw [disjointHits_zero, Nat.cast_zero]
    exact hittingAfter_eq_start (hθ0 ▸ ht)
  rw [disjointHits_succ_of_eq hz, Nat.zero_add, hθ0]
  simpa [add_comm t 1] using (hittingAfter_coord_add (α := S) (A \ {ω t}) 1 t ω).symm

/-- The path remaining after `k` successive restarts, where each restart occurs at the second
disjoint hit of `A` by the current path. -/
def disjointRestart (A : Set S) (ω : ℕ → S) (k : ℕ) : ℕ → S :=
  (stoppedValue (fun m ↦ (shift S)^[m]) (fun η ↦ disjointHits A η 1))^[k] ω

/-- The restarted path is the iterate of the shift stopped at the second disjoint hit of `A`. -/
theorem disjointRestart_def (A : Set S) (ω : ℕ → S) (k : ℕ) :
    disjointRestart A ω k =
      (stoppedValue (fun m ↦ (shift S)^[m]) (fun η ↦ disjointHits A η 1))^[k] ω :=
  (rfl)

/-- If the first `k` restart times are finite, the path after `k` restarts is the original path
shifted by the sum of those times. -/
theorem disjointRestart_sum {k : ℕ}
    (h : ∀ i < k, disjointHits A (disjointRestart A ω i) 1 ≠ ⊤) :
    disjointRestart A ω k =
      (shift S)^[∑ i ∈ Finset.range k, (disjointHits A (disjointRestart A ω i) 1).untopD 0] ω := by
  simp only [disjointRestart_def] at h ⊢
  exact iterate_stoppedValue_iterate h

/-- If the path starts in `A` and every disjoint hit of `A` is finite, then the first `k` restart
times are finite and the `k`-th disjoint hit is their sum. -/
theorem iterate_disjointHits_one_eq (h0 : ω 0 ∈ A) (hfin : ∀ k, disjointHits A ω k ≠ ⊤)
    (k : ℕ) :
    (∀ i < k, disjointHits A (disjointRestart A ω i) 1 ≠ ⊤) ∧
      disjointHits A ω k =
        (∑ i ∈ Finset.range k, (disjointHits A (disjointRestart A ω i) 1).untopD 0 : ℕ) := by
  induction k with
  | zero =>
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, disjointHits_zero]
    exact hittingAfter_eq_start h0
  | succ k ih =>
    obtain ⟨hf, hs⟩ := ih
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hfin k)
    have hθ : disjointRestart A ω k = (shift S)^[t] ω := by
      rw [disjointRestart_sum hf, Nat.cast_inj.1 (hs.symm.trans ht)]
    have hmem : ω t ∈ A := by
      rw [← skeleton_of_eq ht]
      exact skeleton_mem (hfin k)
    have hsucc : disjointHits A ω (k + 1) = disjointHits A (disjointRestart A ω k) 1 + t := by
      rw [disjointHits_succ_of_eq ht, hθ, disjointHits_one_shift_iterate_add hmem]
    have hnext : disjointHits A (disjointRestart A ω k) 1 ≠ ⊤ := by
      intro htop
      have := hfin (k + 1)
      rw [hsucc, htop, WithTop.top_add] at this
      exact this rfl
    obtain ⟨d, hd⟩ := WithTop.exists_eq_natCast hnext
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain hi' | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi)
      · exact hf i hi'
      · exact hnext
    · rw [hsucc, Finset.sum_range_succ, Nat.cast_add, hd, Nat.cast_withTop,
        WithTop.untopD_coe, ← hs, ht, add_comm]
      simp only [Nat.cast_withTop]

/-- If the path starts in `A` and every disjoint hit of `A` is finite, the `k`-th skeleton point
is the starting point of the path after `k` restarts at successive disjoint hits. -/
theorem skeleton_eq_disjointRestart (h0 : ω 0 ∈ A) (hfin : ∀ k, disjointHits A ω k ≠ ⊤)
    (k : ℕ) : skeleton A ω k = disjointRestart A ω k 0 := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hfin k)
  have h := iterate_disjointHits_one_eq h0 hfin k
  rw [skeleton_of_eq ht, disjointRestart_sum h.1, Nat.cast_inj.1 (h.2.symm.trans ht),
    shift_iterate_apply, zero_add]

/-- If the path starts in `A` and every disjoint hit of `A` is finite, the `k`-th duration is the
time of the second disjoint hit of the path after `k` restarts. -/
theorem durations_eq_disjointRestart (h0 : ω 0 ∈ A) (hfin : ∀ k, disjointHits A ω k ≠ ⊤)
    (k : ℕ) : durations A ω k = (disjointHits A (disjointRestart A ω k) 1).untopD 0 := by
  have h := iterate_disjointHits_one_eq h0 hfin k
  have h' := iterate_disjointHits_one_eq h0 hfin (k + 1)
  rw [durations_of_eq h.2 h'.2, Finset.sum_range_succ, Nat.add_sub_cancel_left]

end TauCeti.Probability
