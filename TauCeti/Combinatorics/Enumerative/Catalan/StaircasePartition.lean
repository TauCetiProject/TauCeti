/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Catalan.PatternAvoidance
public import TauCeti.Combinatorics.Enumerative.RotheDiagram

/-!
# `132`-avoiding permutations and partitions inside a staircase

A permutation `σ` of `Fin n` avoids the pattern `132`, the transposition `Equiv.swap 1 2` of
`Fin 3`, exactly when its Rothe diagram is the diagram of a partition, that is, the set
`TauCeti.CellDiagram.ofRowLens l n` of the cells `(i, c)` with `c < l i` for a weakly decreasing
sequence `l`. The sequence `l` is then the Lehmer code of `σ`. Since the entry of a Lehmer code at
`i` is at most `n - 1 - i`, the partition lies inside the staircase `(n - 1, …, 1, 0)`, and every
partition inside the staircase arises from exactly one `132`-avoiding permutation.

It follows that there are `catalan n` partitions inside the staircase, and that the number of
inversions of `132`-avoiding permutations is distributed as the size of these partitions.

For instance the `132`-avoiding permutations `0 1 2`, `1 0 2`, `1 2 0`, `2 0 1`, `2 1 0` of `Fin 3`
have Lehmer codes `000`, `100`, `110`, `200`, `210`. The Rothe diagram of `0 2 1` is `{(1, 1)}`,
which is not the diagram of a partition.

## Main definitions

* `TauCeti.staircasePartitions n`: the weakly decreasing sequences `l : Fin n → ℕ` with
  `l i ≤ n - 1 - i`.

## Main results

* `Equiv.Perm.not_containsPattern_swap_one_two_iff_exists_rotheDiagram_eq`: a permutation avoids
  `132` exactly when its Rothe diagram is the diagram of a partition.
* `Equiv.Perm.lehmerCode_eq_of_rotheDiagram_eq_ofRowLens`: that partition is the Lehmer code.
* `Equiv.Perm.not_containsPattern_swap_one_two_iff_antitone_lehmerCode`: a permutation avoids `132`
  exactly when its Lehmer code is weakly decreasing.
* `TauCeti.bijOn_lehmerCode_staircasePartitions`: the Lehmer code is a bijection from the
  `132`-avoiding permutations of `Fin n` onto the partitions inside the staircase.
* `TauCeti.card_staircasePartitions`: there are `catalan n` partitions inside the staircase.
* `TauCeti.sum_avoids_132_pow_card_inversions`: the sum of `q ^ inv σ` over the
  `132`-avoiding permutations is the sum of `q ^ |l|` over the partitions inside the staircase.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, pp. 50–51, and
  Proposition 1.5.1.
* The statements follow the file `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the
  Lean library <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa), in particular `avoids_132_iff_rotheDiagram`,
  `avoids_132_of_antitone_code`, `bijOn_rotheDiagram_rows`, `card_staircaseSeqs` and
  `sum_avoids_132_X_pow_numInversions`. The set of partitions inside the staircase is
  `staircaseSeqs` in the file `EnumerativeCombinatorics/Definitions.lean` there.
-/

public section

open Finset TauCeti

namespace Equiv.Perm

variable {n : ℕ} {σ : Perm (Fin n)}

/-- A permutation whose Rothe diagram has left-justified rows avoids `132`. -/
theorem not_containsPattern_swap_one_two_of_rotheDiagram_eq {l : Fin n → ℕ}
    (h : σ.rotheDiagram = CellDiagram.ofRowLens l n) :
    ¬σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2) := by
  rw [containsPattern_swap_one_two_iff]
  rintro ⟨i, j, k, hij, hjk, hik, hkj⟩
  have hmem (c : Fin n) := Finset.ext_iff.1 h (j, c)
  simp only [mem_rotheDiagram, CellDiagram.mem_ofRowLens_iff] at hmem
  -- Row `j` contains the column `σ k`, hence also the smaller column `σ i`, although `i < j`.
  have hk : (σ k : ℕ) < l j := (hmem _).1 ⟨hkj, by simpa⟩
  have hi := ((hmem (σ i)).2 ((Fin.lt_def.1 hik).trans hk)).2
  exact hij.asymm (by simpa using hi)

/-- **A permutation avoids `132` exactly when its Lehmer code is weakly decreasing.** -/
theorem not_containsPattern_swap_one_two_iff_antitone_lehmerCode :
    ¬σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2) ↔ Antitone (lehmerCode σ) := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ not_containsPattern_swap_one_two_of_rotheDiagram_eq
    (rotheDiagram_eq_ofRowLens_of_antitone_lehmerCode h)⟩
  rw [containsPattern_swap_one_two_iff] at h
  push Not at h
  rw [lehmerCode_apply, lehmerCode_apply]
  refine card_le_card (monotone_filter_right _ fun k _ hk ↦ ⟨hij.trans_lt hk.1, ?_⟩)
  obtain rfl | hij := hij.eq_or_lt
  · exact hk.2
  · exact lt_of_le_of_ne (not_lt.1 fun hik ↦ (h i j k hij hk.1 hik).not_gt hk.2)
      (σ.injective.ne (hij.trans hk.1).ne')

/-- **A permutation avoids `132` exactly when its Rothe diagram is the diagram of a partition**, the
set of cells `(i, c)` with `c < l i` for a weakly decreasing sequence `l`. The sequence `l` is the
Lehmer code, by `Equiv.Perm.lehmerCode_eq_of_rotheDiagram_eq_ofRowLens`. -/
theorem not_containsPattern_swap_one_two_iff_exists_rotheDiagram_eq :
    ¬σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2) ↔
      ∃ l : Fin n → ℕ, Antitone l ∧ σ.rotheDiagram = CellDiagram.ofRowLens l n := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ not_containsPattern_swap_one_two_of_rotheDiagram_eq h⟩
  rw [not_containsPattern_swap_one_two_iff_antitone_lehmerCode] at h
  exact ⟨_, h, rotheDiagram_eq_ofRowLens_of_antitone_lehmerCode h⟩

end Equiv.Perm

namespace TauCeti

open Equiv.Perm

/-- The **partitions inside the staircase** `(n - 1, …, 1, 0)`: the weakly decreasing sequences
`l : Fin n → ℕ` with `l i ≤ n - 1 - i` for every `i`. -/
def staircasePartitions (n : ℕ) : Finset (Fin n → ℕ) :=
  {l ∈ Fintype.piFinset fun i : Fin n ↦ range (n - i) | Antitone l}

/-- A sequence is a partition inside the staircase exactly when it is weakly decreasing and its
entry at `i` is at most `n - 1 - i`. -/
@[simp]
theorem mem_staircasePartitions {n : ℕ} {l : Fin n → ℕ} :
    l ∈ staircasePartitions n ↔ Antitone l ∧ ∀ i, l i ≤ n - 1 - i := by
  rw [staircasePartitions, mem_filter, Fintype.mem_piFinset, and_comm]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by rw [mem_range]; omega

/-- **The Lehmer code is a bijection** from the `132`-avoiding permutations of `Fin n` onto the
partitions inside the staircase. -/
theorem bijOn_lehmerCode_staircasePartitions (n : ℕ) :
    Set.BijOn (fun σ : Equiv.Perm (Fin n) ↦ lehmerCode σ)
      {σ | ¬σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2)} (staircasePartitions n) := by
  refine ⟨fun σ hσ ↦ ?_, lehmerCode_injective.injOn, fun l hl ↦ ?_⟩
  · exact mem_staircasePartitions.2
      ⟨not_containsPattern_swap_one_two_iff_antitone_lehmerCode.1 hσ, lehmerCode_le σ⟩
  · obtain ⟨hanti, hle⟩ := mem_staircasePartitions.1 hl
    obtain ⟨σ, rfl, -⟩ := existsUnique_lehmerCode_eq hle
    exact ⟨σ, not_containsPattern_swap_one_two_iff_antitone_lehmerCode.2 hanti, rfl⟩

/-- **There are `catalan n` partitions inside the staircase** `(n - 1, …, 1, 0)`. -/
@[simp]
theorem card_staircasePartitions (n : ℕ) : #(staircasePartitions n) = catalan n := by
  rw [← card_avoids_132, ← Set.ncard_coe_finset,
    ← (bijOn_lehmerCode_staircasePartitions n).ncard_eq, Set.ncard_ofPred]

/-- **The number of inversions of `132`-avoiding permutations is distributed as the size of the
partitions inside the staircase**: the sum of `q ^ inv σ` over the `132`-avoiding permutations `σ`
of `Fin n` is the sum of `q ^ |l|` over the partitions `l` inside the staircase. -/
theorem sum_avoids_132_pow_card_inversions {R : Type*} [Semiring R] (q : R) (n : ℕ)
    [DecidablePred fun σ : Equiv.Perm (Fin n) ↦ σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2)] :
    ∑ σ : Equiv.Perm (Fin n) with ¬σ.ContainsPattern (Equiv.swap (1 : Fin 3) 2),
        q ^ #(univ.inversions σ) =
      ∑ l ∈ staircasePartitions n, q ^ ∑ i, l i := by
  have h := bijOn_lehmerCode_staircasePartitions n
  refine sum_nbij (fun σ ↦ lehmerCode σ) (fun σ hσ ↦ h.mapsTo (by simpa using hσ))
    lehmerCode_injective.injOn (by simpa using h.surjOn) fun σ _ ↦ ?_
  rw [card_univ_inversions_eq_sum_lehmerCode]

end TauCeti
