/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Data.List.Finite

/-!
# The weighted cycle lemma

Among the words `v` of natural numbers of length `n` with `v.sum + r = n`, the forest codes for `r`
are the words of numbers of children of the plane forests of `r` trees with `n` vertices. The
weighted cycle lemma compares sums over these two sets of words: if a function `F` of words does not
change when a word is rotated, then `n` times the sum of `F` over the forest codes is `r` times the
sum of `F` over all the words.

The proof counts the pairs `(v, i)` with `i < n` for which `v.rotate i` is a forest code, each
weighted by `F v`. For a fixed word `v` there are `r` such indices, by the cycle lemma
`List.card_filter_isForestCode_rotate`. For a fixed index `i` the pairs contribute the sum of `F`
over all forest codes, since rotation by `i` permutes the words.

The main example is a product weight `F v = ∏ i, w (v i)`, for which the sum over the forest codes
is the total weight of the plane forests of `r` trees with `n` vertices when each vertex with `d`
children has weight `w d`.

## Main results

* `TauCeti.nsmul_finsum_isForestCode_of_forall_rotate`: the weighted cycle lemma for a
  rotation-invariant function.
* `TauCeti.nsmul_finsum_prod_map_isForestCode`: the weighted cycle lemma for product weights.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), §4.5, pp. 243–244:
  Lemma 4.5.1 for the codes, and Lemma 4.5.2 with its application to weighted sequences.
* B. Braams, *lean-COMB* (<https://github.com/bjbraams/lean-COMB>, Apache 2.0), commit
  `fcb7c575fc4c3e1db7d1c084842192aa65fff46b`, module `COMB.LagrangeInversion.CycleLemmaWeighted`,
  theorem `COMB.nsmul_sum_filter_partialSumsPos_eq`: the same double count for finite sequences
  with positive partial sums, whose structure the proof here follows.
* C. Defant, *EnumerativeCombinatorics*
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Tree/CycleLemma.lean`, theorem `PlaneTree.ncard_forestTypeCount_eq`,
  and I. Kortchemski, *random-trees-lean* (<https://github.com/igor-kortchemski/random-trees-lean>),
  v1.0.1, module `BGW.Tree.ForestCycle`, theorem `BGW.natCast_mul_forestWeight`: earlier Lean
  formalizations of this double count for forests of a given type and for weighted forests; the
  proofs here are not adapted from them.
-/

public section

namespace TauCeti

/-- **The weighted cycle lemma** for a function `F` of words with values in a commutative additive
monoid. If `F` is invariant under rotation on the words `v` of length `n` with `v.sum + r = n`, then
`n` times the sum of `F` over the forest codes for `r` of length `n` is `r` times the sum of `F`
over all these words. For `n < r` both sums are empty, and for `n = 0` or `r = 0` both sides are
`0`. -/
theorem nsmul_finsum_isForestCode_of_forall_rotate {M : Type*} [AddCommMonoid M] {F : List ℕ → M}
    {r n : ℕ} (hF : ∀ v, v.length = n → v.sum + r = n → ∀ i, F (v.rotate i) = F v) :
    n • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.IsForestCode r}, F v =
      r • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + r = n}, F v := by
  classical
  have hfin : {v : List ℕ | v.length = n ∧ v.sum + r = n}.Finite :=
    (finite_setOf_length_eq_and_sum_le n n).subset fun v hv ↦
      ⟨hv.1, (Nat.le_add_right _ _).trans hv.2.le⟩
  set A := hfin.toFinset
  have hA (v : List ℕ) : v ∈ A ↔ v.length = n ∧ v.sum + r = n := by simp [A]
  have hcodes : {v : List ℕ | v.length = n ∧ v.IsForestCode r} = {v ∈ A | v.IsForestCode r} := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hA]
    exact ⟨fun ⟨hl, hc⟩ ↦ ⟨⟨hl, hc.sum_add_eq_length.trans hl⟩, hc⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  -- Rotation by `i` permutes the words of `A` and preserves `F`.
  have hrot (i : ℕ) :
      ∑ v ∈ A with (v.rotate i).IsForestCode r, F v = ∑ v ∈ A with v.IsForestCode r, F v := by
    refine Finset.sum_bijective (·.rotate i)
      ⟨List.rotate_injective i, fun v ↦ ⟨_, List.rotate_eq_iff.2 rfl⟩⟩
      (by simp [hA, List.sum_rotate]) fun v hv ↦ ?_
    obtain ⟨hl, hs⟩ := (hA v).1 (Finset.mem_filter.1 hv).1
    exact (hF v hl hs i).symm
  rw [hcodes, finsum_mem_coe_finset, finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc
    n • ∑ v ∈ A with v.IsForestCode r, F v
        = ∑ i ∈ Finset.range n, ∑ v ∈ A with (v.rotate i).IsForestCode r, F v := by
      rw [Finset.sum_congr rfl fun i _ ↦ hrot i, Finset.sum_const, Finset.card_range]
    _ = ∑ v ∈ A, ∑ i ∈ Finset.range n with (v.rotate i).IsForestCode r, F v :=
      Finset.sum_comm' fun i v ↦ by simp only [Finset.mem_filter]; tauto
    _ = ∑ v ∈ A, r • F v := Finset.sum_congr rfl fun v hv ↦ by
      obtain ⟨hl, hs⟩ := (hA v).1 hv
      rw [Finset.sum_const, ← hl, List.card_filter_isForestCode_rotate (hs.trans hl.symm)]
    _ = r • ∑ v ∈ A, F v := Finset.sum_nsmul _ _ _

/-- **The weighted cycle lemma for product weights** (Gessel): for weights `w : ℕ → S` in a
commutative semiring, `n` times the total weight `∏ i, w (v i)` of the words `v` of length `n` with
`v.sum + k = n` that are forest codes for `k` is `k` times the total weight of all words `v` of
length `n` with `v.sum + k = n`. For `k > n` both sums are empty. Distributivity is not needed, so
`S` is only assumed to have a commutative addition and a commutative multiplication, each with a
unit. -/
theorem nsmul_finsum_prod_map_isForestCode {S : Type*} [AddCommMonoid S] [CommMonoid S]
    (w : ℕ → S) (k n : ℕ) :
    n • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n ∧ v.IsForestCode k}, (v.map w).prod =
      k • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n}, (v.map w).prod := by
  have hcodes : {v : List ℕ | v.length = n ∧ v.sum + k = n ∧ v.IsForestCode k} =
      {v | v.length = n ∧ v.IsForestCode k} :=
    Set.ext fun v ↦ and_congr_right fun hl ↦
      and_iff_right_of_imp fun hc ↦ hc.sum_add_eq_length.trans hl
  rw [hcodes]
  exact nsmul_finsum_isForestCode_of_forall_rotate fun v _ _ i ↦
    ((v.rotate_perm i).map w).prod_eq

end TauCeti
