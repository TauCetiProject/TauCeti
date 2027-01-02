/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Bumping
public import TauCeti.Combinatorics.Young.Schensted.Symmetry
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Descent

/-!
# Descents and the Robinson--Schensted correspondence

The Robinson--Schensted correspondence sends a permutation `σ` of `Fin n` to its insertion tableau
`P(σ)` and its recording tableau `Q(σ)`. The recording tableau has the descents of `σ`, and the
insertion tableau has the descents of `σ⁻¹`:

`Des(Q(σ)) = Des(σ)` and `Des(P(σ)) = Des(σ⁻¹)`.

The first equality is the row bumping lemma: after a letter has been inserted, a strictly smaller
one adds its cell strictly below, and any other one weakly above. The second one follows by the
symmetry of the correspondence.

Since `σ ↦ (P(σ), Q(σ))` is a bijection onto the pairs of standard tableaux of the same shape, the
joint distribution of `Des(σ⁻¹)` and `Des(σ)` over the permutations is that of the descent sets of
such pairs. This turns counts of permutations by the descents of a permutation and of its inverse
into sums over shapes, and gives the product formula for the joint distribution of the major indices
of a permutation and of its inverse, the double Eulerian identity.

For example, `σ = 1 2 0` has the single descent `1` and its inverse `2 0 1` the single descent `0`.
The rows of `Q(σ)` are `0 1 / 2`, with the single descent `1`, and those of `P(σ)` are `0 2 / 1`,
with the single descent `0`.

## Main results

* `TauCeti.getElem_robinsonSchensted_snd_lt_getElem_succ_iff`: the descents of a word, over any
  linear order and with repeated letters allowed, are the steps at which its recording word
  increases.
* `Equiv.Perm.descents_snd_snd_rsk_apply`, `Equiv.Perm.descents_snd_fst_rsk_apply`: the descents of
  the recording and of the insertion tableau of a permutation.
* `TauCeti.sum_perm_descentSet_inv_descentSet`: a sum over permutations of a function of the shape
  and of the two descent sets, as a sum over pairs of standard tableaux of the same shape, with its
  version for a single shape (`Nat.Partition.sum_perm_rsk_fst_eq_descentSet_inv_descentSet`).
* `TauCeti.card_perm_descentSet_pair`: the number of permutations with `Des(σ⁻¹) = S` and
  `Des(σ) = T`, with its version for a single shape
  (`TauCeti.card_perm_rsk_fst_eq_descentSet_pair`) and for the shapes with a given property
  (`Nat.card_perm_wordShape_descentSet_pair`), its transposed form
  (`TauCeti.card_perm_descentSet_pair_sdiff`) and the count by one descent set
  (`TauCeti.card_perm_descentSet_eq`).
* `TauCeti.sum_perm_pow_maj_inv_mul_pow_maj`: the double Eulerian identity.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23: Lemma 7.23.1, Theorem 7.23.2 and
  Corollary 7.23.9.
* R. M. Adin and Y. Roichman, *Standard Young tableaux*, in *Handbook of Enumerative Combinatorics*,
  Proposition 10.6.
* A. M. Garsia and I. Gessel, *Permutation statistics and partitions*, Advances in Mathematics 31
  (1979), for the joint distribution of the major indices.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. In
  `EnumerativeCombinatorics/YoungTableau/Schensted.lean`,
  `EnumerativeCombinatorics.sum_filter_rskShape_eq_sum_partition`, for a sum of any function of the
  two descent sets, is the model for `Nat.card_perm_wordShape_descentSet_pair`.
-/

public section

open Finset

namespace TauCeti

/-! ### Descents of the recording word and of the two tableaux -/

/-- **The descents of a word are the ascents of its recording word**: the cell added by the letter
at position `i + 1` lies in a row strictly below the cell added by the letter at position `i`
exactly when the later letter is strictly smaller. -/
theorem getElem_robinsonSchensted_snd_lt_getElem_succ_iff {α : Type*} [LinearOrder α] (w : List α)
    {i : ℕ} (hi : i + 1 < w.length) :
    (robinsonSchensted w).2[i]'(by simp; omega) < (robinsonSchensted w).2[i + 1]'(by simpa) ↔
      w[i + 1] < w[i] := by
  rw [getElem_robinsonSchensted_snd, getElem_robinsonSchensted_snd, List.take_add_one,
    List.getElem?_eq_getElem (by omega), Option.toList_some, robinsonSchensted_append_singleton,
    ← not_le, rowInsertIndex_le_iff (isTableauRows_robinsonSchensted_fst _).sortedLE, not_le]

end TauCeti

namespace Equiv.Perm

open TauCeti

variable {n : ℕ}

/-- **The recording tableau of a permutation has the descents of the permutation.** -/
@[simp]
theorem descents_snd_snd_rsk_apply (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.2.descents = descentSet σ := by
  have hcard : (YoungDiagram.ofPartition (rsk n σ).1).card = n := YoungDiagram.card_ofPartition _
  ext i
  rw [StandardYoungTableau.mem_descents, mem_descentSet]
  by_cases h : i + 1 < n
  · rw [exists_prop_of_true (hcard.symm ▸ h), exists_prop_of_true h,
      ← StandardYoungTableau.getElem_rowWord _ i (by simp; omega),
      ← StandardYoungTableau.getElem_rowWord _ (i + 1) (by simp; omega)]
    simp only [rowWord_rsk_apply]
    rw [getElem_robinsonSchensted_snd_lt_getElem_succ_iff _ (by simpa using h)]
    simp only [List.getElem_ofFn]
  · simp [h]

/-- **The insertion tableau of a permutation has the descents of the inverse permutation.** -/
@[simp]
theorem descents_snd_fst_rsk_apply (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.1.descents = descentSet ⇑σ⁻¹ := by
  rw [← descents_snd_snd_rsk_apply, rsk_inv]

end Equiv.Perm

namespace TauCeti

/-! ### Counting permutations by the descents of the permutation and of its inverse -/

/-- **Sums over permutations as sums over pairs of tableaux.** The sum over the permutations `σ` of
`Fin n` of a function of the shape of `σ` under the Robinson--Schensted correspondence, of
`Des(σ⁻¹)` and of `Des(σ)` is the sum of that function over the pairs `(P, Q)` of standard Young
tableaux of the same shape `μ`, evaluated at `μ`, `Des(P)` and `Des(Q)`. -/
theorem sum_perm_descentSet_inv_descentSet {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : n.Partition → Finset ℕ → Finset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin n), F (rsk n σ).1 (descentSet ⇑σ⁻¹) (descentSet σ) =
      ∑ μ : n.Partition, ∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ),
        ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ), F μ P.descents Q.descents := by
  simp only [← Fintype.sum_prod_type', ← Fintype.sum_sigma']
  exact Fintype.sum_equiv (rsk n) _ _ fun σ => by simp

/-- **Sums over permutations of one shape as sums over pairs of tableaux.** The sum of a function of
`Des(σ⁻¹)` and of `Des(σ)` over the permutations `σ` of `Fin n` whose tableaux have shape `μ` is the
sum of that function over the pairs `(P, Q)` of standard Young tableaux of shape `μ`, evaluated at
`Des(P)` and `Des(Q)`. -/
theorem _root_.Nat.Partition.sum_perm_rsk_fst_eq_descentSet_inv_descentSet {M : Type*}
    [AddCommMonoid M] {n : ℕ} (μ : n.Partition) (F : Finset ℕ → Finset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin n) with (rsk n σ).1 = μ, F (descentSet ⇑σ⁻¹) (descentSet σ) =
      ∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ),
        ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ), F P.descents Q.descents := by
  rw [sum_filter, sum_perm_descentSet_inv_descentSet n fun ν S T => if ν = μ then F S T else 0,
    sum_eq_single μ (by simp +contextual) (by simp)]
  simp only [ite_true]

/-- **Pairs of descent sets, for one shape**: the permutations of `Fin n` whose tableaux have shape
`μ` and for which `Des(σ⁻¹) = S` and `Des(σ) = T` are as many as the pairs of standard Young
tableaux of shape `μ` with descent sets `S` and `T`. -/
theorem card_perm_rsk_fst_eq_descentSet_pair {n : ℕ} (μ : n.Partition) (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        (rsk n σ).1 = μ ∧ descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T} =
      standardDescentCount (YoungDiagram.ofPartition μ) S *
        standardDescentCount (YoungDiagram.ofPartition μ) T := by
  rw [← filter_filter, card_filter, μ.sum_perm_rsk_fst_eq_descentSet_inv_descentSet fun A B =>
    if A = S ∧ B = T then 1 else 0]
  simp only [standardDescentCount_def, card_filter, sum_mul_sum, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, sum_const_zero]

/-- **Pairs of descent sets, for the shapes with a given property**: the permutations of `Fin n`
whose insertion tableau has a shape with the property `p` and for which `Des(σ⁻¹) = S` and
`Des(σ) = T` number `∑ d_μ(S) d_μ(T)`, summed over the partitions `μ` of `n` whose diagram has the
property `p`, where `d_μ(S)` is the number of standard Young tableaux of shape `μ` with descent
set `S`. -/
theorem _root_.Nat.card_perm_wordShape_descentSet_pair (n : ℕ) (p : YoungDiagram → Prop)
    [DecidablePred p] (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        p (List.ofFn σ).wordShape ∧ descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T} =
      ∑ μ : n.Partition with p (YoungDiagram.ofPartition μ),
        standardDescentCount (YoungDiagram.ofPartition μ) S *
          standardDescentCount (YoungDiagram.ofPartition μ) T := by
  have h := sum_card_fiberwise_eq_card_filter
    {σ : Equiv.Perm (Fin n) | descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T}
    {μ | p (YoungDiagram.ofPartition μ)} fun σ => (rsk n σ).1
  simpa [filter_filter, and_comm (a := p _), and_comm (a := (rsk n _).1 = _),
    ← card_perm_rsk_fst_eq_descentSet_pair] using h.symm

/-- **Pairs of descent sets**: the number of permutations `σ` of `Fin n` with `Des(σ⁻¹) = S` and
`Des(σ) = T` is the sum over the partitions `μ` of `n` of the number of standard Young tableaux of
shape `μ` with descent set `S` times the number with descent set `T`. -/
theorem card_perm_descentSet_pair (n : ℕ) (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) | descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T} =
      ∑ μ : n.Partition, standardDescentCount (YoungDiagram.ofPartition μ) S *
        standardDescentCount (YoungDiagram.ofPartition μ) T := by
  simpa using Nat.card_perm_wordShape_descentSet_pair n (fun _ => True) S T

/-- **The transposed form of the count of pairs of descent sets**: for `T ⊆ {0, …, n - 2}`, the
number of permutations `σ` of `Fin n` with `Des(σ⁻¹) = S` whose descent set is the complement of `T`
in `{0, …, n - 2}` is the sum over the partitions `μ` of `n` of the number of standard Young
tableaux of shape `μ` with descent set `S` times the number of those of the transposed shape with
descent set `T`. -/
theorem card_perm_descentSet_pair_sdiff (n : ℕ) (S : Finset ℕ) {T : Finset ℕ}
    (hT : T ⊆ range (n - 1)) :
    #{σ : Equiv.Perm (Fin n) | descentSet ⇑σ⁻¹ = S ∧ descentSet σ = range (n - 1) \ T} =
      ∑ μ : n.Partition, standardDescentCount (YoungDiagram.ofPartition μ) S *
        standardDescentCount (YoungDiagram.ofPartition μ).transpose T := by
  rw [card_perm_descentSet_pair]
  refine sum_congr rfl fun μ _ => ?_
  rw [standardDescentCount_transpose _ (by rwa [YoungDiagram.card_ofPartition]),
    YoungDiagram.card_ofPartition]

/-- **Permutations with a given descent set**: the number of permutations of `Fin n` with descent
set `T` is the sum over the partitions `μ` of `n` of the number of standard Young tableaux of shape
`μ` times the number of those with descent set `T`. -/
theorem card_perm_descentSet_eq (n : ℕ) (T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) | descentSet σ = T} =
      ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) *
        standardDescentCount (YoungDiagram.ofPartition μ) T := by
  rw [card_filter, sum_perm_descentSet_inv_descentSet n fun _ _ B => if B = T then 1 else 0]
  simp only [← card_filter, ← standardDescentCount_def, sum_const, card_univ, ← standardCount_def,
    smul_eq_mul]

/-- **The double Eulerian identity**: the joint distribution of the major indices of `σ⁻¹` and `σ`
over the permutations `σ` of `Fin n` is the sum over the partitions `μ` of `n` of the products of
the distributions of the major index over the standard Young tableaux of shape `μ`, once in `q` and
once in `t`. The elements `q` and `t` need not commute; for the identity of polynomials take the two
variables of `ℤ[q][t]`. -/
theorem sum_perm_pow_maj_inv_mul_pow_maj {R : Type*} [Semiring R] (n : ℕ) (q t : R) :
    ∑ σ : Equiv.Perm (Fin n), q ^ maj (descentSet ⇑σ⁻¹) * t ^ maj (descentSet σ) =
      ∑ μ : n.Partition,
        (∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ), q ^ P.majorIndex) *
          ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ), t ^ Q.majorIndex := by
  rw [sum_perm_descentSet_inv_descentSet n fun _ A B => q ^ maj A * t ^ maj B]
  simp only [StandardYoungTableau.majorIndex_eq_maj, sum_mul_sum]

end TauCeti
