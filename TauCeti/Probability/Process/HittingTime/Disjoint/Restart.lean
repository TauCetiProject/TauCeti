/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime.Disjoint
public import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppedValue.Iterate

/-!
# Disjoint hits and iterated restarts of a path

For a path starting in a set `A`, restart the path at each successive disjoint hit of `A`. As long
as the disjoint hits are finite, the skeleton of the path on `A` consists of the starting points
of these iterated restarts, and the durations are always their successive restart times.
This connects the successive disjoint hits with the strong Markov iteration
`MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`.

## Main definitions

* `TauCeti.Probability.disjointRestart A ω k`: the path after `k` restarts, each at the second
  disjoint hit of `A` by the current path.

## Main results

* `TauCeti.Probability.disjointRestart_eq_shift_iterate`: for a path starting in `A`, the path
  after `k` restarts is the path shifted by the `k`-th disjoint hit, when that hit is finite.
* `TauCeti.Probability.skeleton_eq_disjointRestart` and
  `TauCeti.Probability.durations_eq_disjointRestart`: the skeleton and the durations in terms of
  iterated restarts.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace TauCeti.Probability

variable {S : Type*} {A : Set S} {ω : ℕ → S} {k t : ℕ}

/-- If a path is in `A` at time `t`, the second disjoint hit of the path restarted at time `t`,
plus `t`, is the first later visit to a point of `A` other than `ω t`. -/
theorem disjointHits_one_shift_iterate_add (ht : ω t ∈ A) :
    disjointHits A ((shift S)^[t] ω) 1 + t = hittingAfter ω (A \ {ω t}) (t + 1) := by
  have hθ0 : (shift S)^[t] ω 0 = ω t := by simp [shift_iterate_apply]
  have hz : disjointHits A ((shift S)^[t] ω) 0 = ((0 : ℕ) : WithTop ℕ) := by
    rw [disjointHits_zero, Nat.cast_zero]
    exact hittingAfter_eq_start (hθ0 ▸ ht)
  rw [disjointHits_succ_of_eq hz, Nat.zero_add, hθ0]
  simpa [add_comm t 1] using (hittingAfter_coord_add (α := S) (A \ {ω t}) 1 t ω).symm

/-- The path remaining after `k` successive restarts, where each restart occurs at the second
disjoint hit of `A` by the current path. If a restart time is `⊤`, the shift is by the arbitrary
value that `WithTop.untopA` gives, so the definition is meaningful only while the restart times
are finite. -/
def disjointRestart (A : Set S) (ω : ℕ → S) (k : ℕ) : ℕ → S :=
  (stoppedValue (fun m ↦ (shift S)^[m]) (fun η ↦ disjointHits A η 1))^[k] ω

/-- The restarted path is the iterate of the shift stopped at the second disjoint hit of `A`. -/
theorem disjointRestart_def (A : Set S) (ω : ℕ → S) (k : ℕ) :
    disjointRestart A ω k =
      (stoppedValue (fun m ↦ (shift S)^[m]) (fun η ↦ disjointHits A η 1))^[k] ω :=
  (rfl)

/-- Before any restart, the path is unchanged. -/
@[simp]
theorem disjointRestart_zero (A : Set S) (ω : ℕ → S) : disjointRestart A ω 0 = ω := by
  rw [disjointRestart_def, iterate_zero_apply]

/-- If the second disjoint hit of the path after `k` restarts is at the finite time `t`, the next
restart shifts that path by `t`. -/
theorem disjointRestart_succ_of_eq (h : disjointHits A (disjointRestart A ω k) 1 = t) :
    disjointRestart A ω (k + 1) = (shift S)^[t] (disjointRestart A ω k) := by
  rw [disjointRestart_def, iterate_succ_apply', ← disjointRestart_def A ω k]
  exact stoppedValue_of_eq_natCast (u := fun m ↦ (shift S)^[m])
    (τ := fun η ↦ disjointHits A η 1) h

/-- If the first `k` restart times are finite, the path after `k` restarts is the original path
shifted by the sum of those times. -/
theorem disjointRestart_sum (h : ∀ i < k, disjointHits A (disjointRestart A ω i) 1 ≠ ⊤) :
    disjointRestart A ω k =
      (shift S)^[∑ i ∈ Finset.range k, (disjointHits A (disjointRestart A ω i) 1).untopD 0] ω := by
  simp only [disjointRestart_def] at h ⊢
  exact iterate_stoppedValue_iterate h

/-- If the disjoint hit of `A` with index `k + 1` is at the finite time `t`, then the path after
`k + 1` restarts is the path shifted by `t`, wherever the path starts. -/
theorem disjointRestart_succ_eq_shift_iterate (h : disjointHits A ω (k + 1) = t) :
    disjointRestart A ω (k + 1) = (shift S)^[t] ω := by
  induction k generalizing t with
  | zero =>
    rw [disjointRestart_succ_of_eq (k := 0) (t := t) (by rwa [disjointRestart_zero]),
      disjointRestart_zero]
  | succ k ih =>
    have hk : disjointHits A ω (k + 1) ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [h]; exact WithTop.natCast_ne_top t) (monotone_disjointHits A ω (k + 1).le_succ)
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast hk
    have hmem : ω s ∈ A := by
      rw [← skeleton_of_eq hs]
      exact skeleton_mem hk
    have hθ : disjointRestart A ω (k + 1) = (shift S)^[s] ω := ih hs
    have hd : disjointHits A (disjointRestart A ω (k + 1)) 1 + s = t := by
      rw [hθ, disjointHits_one_shift_iterate_add hmem, ← disjointHits_succ_of_eq hs, h]
    have hne : disjointHits A (disjointRestart A ω (k + 1)) 1 ≠ ⊤ := fun htop ↦ by
      rw [htop, WithTop.top_add] at hd
      exact WithTop.natCast_ne_top t hd.symm
    obtain ⟨d, hd'⟩ := WithTop.exists_eq_natCast hne
    have hdt : d + s = t := by
      rw [hd', ← Nat.cast_add] at hd
      exact Nat.cast_inj.1 hd
    rw [disjointRestart_succ_of_eq hd', hθ, ← iterate_add_apply, hdt]

/-- For a path starting in `A`, if the `k`-th disjoint hit of `A` is at the finite time `t`, then
the path after `k` restarts is the path shifted by `t`. -/
theorem disjointRestart_eq_shift_iterate (h0 : ω 0 ∈ A) (h : disjointHits A ω k = t) :
    disjointRestart A ω k = (shift S)^[t] ω := by
  induction k generalizing t with
  | zero =>
    have h' : ((0 : ℕ) : WithTop ℕ) = t := by
      rw [← h, disjointHits_zero, Nat.cast_zero]
      exact (hittingAfter_eq_start h0).symm
    obtain rfl := Nat.cast_inj.1 h'
    rw [disjointRestart_zero, iterate_zero_apply]
  | succ k _ => exact disjointRestart_succ_eq_shift_iterate h

/-- For a path starting in `A`, if the `k`-th disjoint hit of `A` is at the finite time `t`, the
next one is the second disjoint hit of the path after `k` restarts, plus `t`. -/
theorem disjointHits_succ_eq_disjointHits_one_disjointRestart_add (h0 : ω 0 ∈ A)
    (h : disjointHits A ω k = t) :
    disjointHits A ω (k + 1) = disjointHits A (disjointRestart A ω k) 1 + t := by
  have hmem : ω t ∈ A := by
    rw [← skeleton_of_eq h]
    exact skeleton_mem (by rw [h]; exact WithTop.natCast_ne_top t)
  rw [disjointHits_succ_of_eq h, disjointRestart_eq_shift_iterate h0 h,
    disjointHits_one_shift_iterate_add hmem]

/-- If a path never makes a second disjoint hit of `A`, neither does the path after any forward
shift. -/
theorem disjointHits_one_shift_iterate_eq_top (h : disjointHits A ω 1 = ⊤) (t : ℕ) :
    disjointHits A ((shift S)^[t] ω) 1 = ⊤ := by
  by_contra hne
  obtain ⟨u, hu⟩ := WithTop.exists_eq_natCast hne
  have hu' : disjointHits A ((shift S)^[t] ω) (0 + 1) = u := hu
  obtain ⟨s, -, hs, huA, hune, -⟩ := disjointHits_succ_eq_natCast_iff.1 hu'
  have hsA : ω (s + t) ∈ A := by
    have hm := skeleton_mem (A := A) (ω := (shift S)^[t] ω) (k := 0)
      (by rw [hs]; exact WithTop.natCast_ne_top s)
    rwa [skeleton_of_eq hs, shift_iterate_apply] at hm
  have h0 : disjointHits A ω 0 ≠ ⊤ := by
    rw [disjointHits_zero]
    exact fun htop ↦ (hittingAfter_eq_top_iff.1 htop) (s + t) (Nat.zero_le _) hsA
  obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast h0
  have hafter : ∀ j, r + 1 ≤ j → ω j ∉ A \ {ω r} := by
    rw [disjointHits_succ_of_eq hr, Function.hittingAfter_eq_top_iff] at h
    exact h
  have hsame : ∀ j, ω j ∈ A → ω j = ω r := by
    intro j hj
    rcases lt_trichotomy j r with hlt | rfl | hgt
    · have hle : disjointHits A ω 0 ≤ j := by
        rw [disjointHits_zero]
        exact hittingAfter_le_of_mem (Nat.zero_le j) hj
      rw [hr] at hle
      have : r ≤ j := by exact_mod_cast hle
      exact (hlt.not_ge this).elim
    · rfl
    · by_contra hjr
      exact hafter j hgt ⟨hj, hjr⟩
  rw [shift_iterate_apply] at huA hune
  rw [shift_iterate_apply] at hune
  exact hune ((hsame _ huA).trans (hsame _ hsA).symm)

/-- If the `k`-th disjoint hit of `A` by a path starting in `A` is missing, then the path after
`k` restarts has no second disjoint hit of `A`. -/
theorem disjointHits_one_disjointRestart_eq_top (h0 : ω 0 ∈ A)
    (h : disjointHits A ω k = ⊤) :
    disjointHits A (disjointRestart A ω k) 1 = ⊤ := by
  induction k with
  | zero =>
    rw [disjointHits_zero, hittingAfter_eq_start h0] at h
    exact (WithTop.coe_ne_top h).elim
  | succ k ih =>
    have hprev : disjointHits A (disjointRestart A ω k) 1 = ⊤ := by
      rcases eq_or_ne (disjointHits A ω k) ⊤ with hk | hk
      · exact ih hk
      · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hk
        have hsucc := disjointHits_succ_eq_disjointHits_one_disjointRestart_add h0 ht
        rw [h] at hsucc
        by_contra hne
        obtain ⟨d, hd⟩ := WithTop.exists_eq_natCast hne
        rw [hd, ← Nat.cast_add] at hsucc
        exact WithTop.natCast_ne_top _ hsucc.symm
    rw [disjointRestart_def, iterate_succ_apply', ← disjointRestart_def A ω k]
    exact disjointHits_one_shift_iterate_eq_top hprev _

/-- If the path starts in `A` and its `k`-th disjoint hit of `A` is finite, the `k`-th skeleton
point is the starting point of the path after `k` restarts at successive disjoint hits. -/
theorem skeleton_eq_disjointRestart (h0 : ω 0 ∈ A) (h : disjointHits A ω k ≠ ⊤) :
    skeleton A ω k = disjointRestart A ω k 0 := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  rw [skeleton_of_eq ht, disjointRestart_eq_shift_iterate h0 ht, shift_iterate_apply, zero_add]

/-- If the path starts in `A`, the `k`-th duration is the time of the second disjoint hit of the
path after `k` restarts, read as `0` when it is `⊤`. -/
theorem durations_eq_disjointRestart (h0 : ω 0 ∈ A) :
    durations A ω k = (disjointHits A (disjointRestart A ω k) 1).untopD 0 := by
  rcases eq_or_ne (disjointHits A ω k) ⊤ with hk | h
  · rw [durations_of_eq_top (disjointHits_succ_of_eq_top hk),
      disjointHits_one_disjointRestart_eq_top h0 hk, WithTop.untopD_top]
  · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
    have hsucc := disjointHits_succ_eq_disjointHits_one_disjointRestart_add h0 ht
    rcases eq_or_ne (disjointHits A (disjointRestart A ω k) 1) ⊤ with htop | hne
    · rw [htop, WithTop.top_add] at hsucc
      rw [durations_of_eq_top hsucc, htop, WithTop.untopD_top]
    · obtain ⟨d, hd⟩ := WithTop.exists_eq_natCast hne
      rw [hd, ← Nat.cast_add] at hsucc
      rw [durations_of_eq ht hsucc, Nat.add_sub_cancel, hd, Nat.cast_withTop,
        WithTop.untopD_coe]

/-- If the disjoint hit of `A` with index `k` is finite, then each of the first `k` restart times
is finite, wherever the path starts. -/
theorem disjointHits_one_disjointRestart_ne_top {i : ℕ}
    (h : disjointHits A ω k ≠ ⊤) (hi : i < k) :
    disjointHits A (disjointRestart A ω i) 1 ≠ ⊤ := by
  have hi1 : disjointHits A ω (i + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top h (monotone_disjointHits A ω hi)
  rcases i with _ | j
  · rwa [disjointRestart_zero]
  · have hj : disjointHits A ω (j + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top hi1 (monotone_disjointHits A ω (Nat.le_succ _))
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast hj
    have hmem : ω s ∈ A := by
      rw [← skeleton_of_eq hs]
      exact skeleton_mem hj
    intro htop
    have hd := disjointHits_one_shift_iterate_add (A := A) hmem
    rw [← disjointRestart_succ_eq_shift_iterate hs, htop, WithTop.top_add,
      ← disjointHits_succ_of_eq hs] at hd
    exact hi1 hd.symm

/-- If the path starts in `A` and its `k`-th disjoint hit of `A` is finite, then the `k`-th
disjoint hit is the sum of the first `k` restart times. -/
theorem disjointHits_eq_sum_disjointHits_one_disjointRestart (h0 : ω 0 ∈ A)
    (h : disjointHits A ω k ≠ ⊤) :
    disjointHits A ω k =
      (∑ i ∈ Finset.range k, (disjointHits A (disjointRestart A ω i) 1).untopD 0 : ℕ) := by
  rw [disjointHits_eq_add_sum_durations h, hittingAfter_eq_start h0]
  simp only [durations_eq_disjointRestart h0, WithTop.coe_zero, zero_add]

end TauCeti.Probability
