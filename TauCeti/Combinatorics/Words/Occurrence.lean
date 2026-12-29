/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.Enumerative.SuccessorArray

/-!
# Occurrences and frequencies of a finite word in an infinite word

An infinite word over an alphabet `β` is a function `u : ℕ → β`, and its factor of length `n` at the
position `i` is the list `[u i, …, u (i + n - 1)]`. A finite word `w` occurs in `u` at the position
`i` if the factor of length `w.length` at `i` is `w`.

`Function.occurrenceCount u w N` is the number of positions `i ≤ N` at which `w` occurs in `u`, and
`Function.frequency u w` is the limit of the proportion `occurrenceCount u w N / (N + 1)` of these
positions. The limit need not exist, and then `frequency u w` is the junk value of `limUnder`. So a
statement on a frequency comes with the convergence, which `Function.frequency_eq_of_tendsto` turns
into the value.

## Main statements

* `Function.occurrenceCount_map_range`: the occurrences of the word of the first `n` letters of a
  sequence `v` are the positions `i` with `u (i + k) = v k` for all `k < n`.
* `Function.occurrenceCount_eq_visitCount`: the count is the number of visits of the sequence of
  factors of length `w.length` to `w`, `TauCeti.visitCount`.
* `Function.occurrenceCount_pos_iff`: the count is positive once `w` has occurred.
* `Function.tendsto_occurrenceCount_div_nhds_frequency`: if the proportions converge, they
  converge to the frequency.
* `Function.frequency_nil`: the empty word has frequency `1`.
* `Function.frequency_eq_zero_of_notMem_range`: a word that is not a factor of `u` has frequency
  `0`.
-/

public section

open Filter Finset
open scoped Topology

namespace Function

variable {β : Type*} [DecidableEq β] {u : ℕ → β} {w : List β} {N : ℕ}

/-- The number of positions `i ≤ N` at which the finite word `w` occurs in the infinite word `u`,
that is `[u i, …, u (i + w.length - 1)] = w`. -/
def occurrenceCount (u : ℕ → β) (w : List β) (N : ℕ) : ℕ :=
  #{i ∈ range (N + 1) | (List.range w.length).map (fun k ↦ u (i + k)) = w}

theorem occurrenceCount_def (u : ℕ → β) (w : List β) (N : ℕ) :
    occurrenceCount u w N =
      #{i ∈ range (N + 1) | (List.range w.length).map (fun k ↦ u (i + k)) = w} :=
  (rfl)

/-- The occurrences of `w` in `u` are the visits to `w` of the sequence of the factors of `u` of
length `w.length`. -/
theorem occurrenceCount_eq_visitCount (u : ℕ → β) (w : List β) (N : ℕ) :
    occurrenceCount u w N =
      TauCeti.visitCount (fun i ↦ (List.range w.length).map fun k ↦ u (i + k)) w (N + 1) := by
  rw [occurrenceCount_def, TauCeti.visitCount_eq_count, Nat.count_eq_card_filter_range]

theorem occurrenceCount_zero (u : ℕ → β) (w : List β) :
    occurrenceCount u w 0 = if (List.range w.length).map u = w then 1 else 0 := by
  simp [occurrenceCount_eq_visitCount, TauCeti.visitCount_succ]

theorem occurrenceCount_succ (u : ℕ → β) (w : List β) (N : ℕ) :
    occurrenceCount u w (N + 1) = occurrenceCount u w N +
      if (List.range w.length).map (fun k ↦ u (N + 1 + k)) = w then 1 else 0 := by
  rw [occurrenceCount_eq_visitCount, occurrenceCount_eq_visitCount, TauCeti.visitCount_succ]
  split_ifs <;> rfl

theorem occurrenceCount_le (u : ℕ → β) (w : List β) (N : ℕ) : occurrenceCount u w N ≤ N + 1 :=
  (occurrenceCount_eq_visitCount u w N).trans_le (TauCeti.visitCount_le _ _ _)

/-- The empty word occurs at every position. -/
@[simp]
theorem occurrenceCount_nil (u : ℕ → β) (N : ℕ) : occurrenceCount u [] N = N + 1 := by
  simp [occurrenceCount_def]

/-- The first `n` letters of a sequence `v` occur in `u` at the positions `i` with
`u (i + k) = v k` for all `k < n`. -/
theorem occurrenceCount_map_range (u v : ℕ → β) (n N : ℕ) :
    occurrenceCount u ((List.range n).map v) N =
      #{i ∈ range (N + 1) | ∀ k < n, u (i + k) = v k} := by
  simp [occurrenceCount_def]

theorem occurrenceCount_monotone (u : ℕ → β) (w : List β) : Monotone (occurrenceCount u w) := by
  intro M N h
  rw [occurrenceCount_eq_visitCount, occurrenceCount_eq_visitCount]
  exact TauCeti.visitCount_monotone _ _ (by gcongr)

/-- The number of occurrences is positive once `w` has occurred. -/
theorem occurrenceCount_pos_iff :
    0 < occurrenceCount u w N ↔
      ∃ i ≤ N, (List.range w.length).map (fun k ↦ u (i + k)) = w := by
  simp only [occurrenceCount_eq_visitCount, TauCeti.visitCount_pos_iff, Nat.lt_succ_iff]

/-- A finite word that is not a factor of `u` has no occurrences. -/
theorem occurrenceCount_eq_zero_of_notMem_range
    (h : w ∉ Set.range fun i : ℕ ↦ (List.range w.length).map fun k ↦ u (i + k)) (N : ℕ) :
    occurrenceCount u w N = 0 :=
  (occurrenceCount_eq_visitCount u w N).trans
    (TauCeti.visitCount_eq_zero_of_forall_ne fun i _ hi ↦ h ⟨i, hi⟩)

/-- The frequency of the finite word `w` in the infinite word `u`: the limit of the proportion
`occurrenceCount u w N / (N + 1)` of the positions `i ≤ N` at which `w` occurs. If there is no limit
this is the junk value of `limUnder`. -/
noncomputable def frequency (u : ℕ → β) (w : List β) : ℝ :=
  limUnder atTop fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)

theorem frequency_def (u : ℕ → β) (w : List β) :
    frequency u w = limUnder atTop fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1) :=
  (rfl)

/-- If the proportion of the positions at which `w` occurs converges, its limit is the frequency of
`w`. -/
theorem frequency_eq_of_tendsto {x : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop (𝓝 x)) :
    frequency u w = x :=
  h.limUnder_eq

/-- If the proportion of the positions at which `w` occurs converges, it converges to the frequency
of `w`. -/
theorem tendsto_occurrenceCount_div_nhds_frequency
    (h : ∃ x, Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop (𝓝 (frequency u w)) :=
  tendsto_nhds_limUnder h

/-- A frequency that exists is nonnegative. -/
theorem frequency_nonneg
    (h : ∃ x, Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop (𝓝 x)) :
    0 ≤ frequency u w :=
  ge_of_tendsto' (tendsto_occurrenceCount_div_nhds_frequency h) fun _ ↦ by positivity

/-- A frequency that exists is at most `1`. -/
theorem frequency_le_one
    (h : ∃ x, Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop (𝓝 x)) :
    frequency u w ≤ 1 :=
  le_of_tendsto' (tendsto_occurrenceCount_div_nhds_frequency h) fun N ↦
    div_le_one_of_le₀ (by exact_mod_cast occurrenceCount_le u w N) (by positivity)

/-- The empty word has frequency `1`. -/
@[simp]
theorem frequency_nil (u : ℕ → β) : frequency u [] = 1 := by
  refine frequency_eq_of_tendsto (tendsto_const_nhds.congr fun N ↦ ?_)
  rw [occurrenceCount_nil, Nat.cast_succ, div_self (by positivity)]

/-- A finite word that is not a factor of `u` has frequency `0`. -/
theorem frequency_eq_zero_of_notMem_range
    (h : w ∉ Set.range fun i : ℕ ↦ (List.range w.length).map fun k ↦ u (i + k)) :
    frequency u w = 0 := by
  refine frequency_eq_of_tendsto (tendsto_const_nhds.congr fun N ↦ ?_)
  simp [occurrenceCount_eq_zero_of_notMem_range h]

end Function
