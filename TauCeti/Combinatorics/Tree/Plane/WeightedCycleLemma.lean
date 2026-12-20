/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Set.Finite.List

/-!
# The weighted cycle lemma

Let `F` be a function on words of natural numbers that does not change when a word is rotated. The
weighted cycle lemma compares two sums of `F` over words `v` of length `n`: `n` times the sum over
the forest codes for `r` is `r` times the sum over all `v` with `v.sum + r = n`. It is a double
count of the pairs `(v, i)` with `i < n` for which `v.rotate i` is a forest code for `r`: each `v`
with `v.sum + r = n` has `r` such indices by the cycle lemma
(`List.card_filter_isForestCode_rotate`), and each `i` contributes the sum over all codes, since
rotation by `i` permutes the words.

The main instance is the product weight `F v = ∏ i, w (v i)` for `w : ℕ → S` with values in a
commutative semiring. By the coding of plane forests by words, the sum over the codes is then the
total weight of the plane forests of `r` trees with `n` vertices, where a vertex with `d` children
has weight `w d`.

## Main results

* `List.nsmul_finsum_isForestCode`: the weighted cycle lemma for a rotation-invariant function.
* `List.nsmul_finsum_prod_map_isForestCode`: the weighted cycle lemma for product weights.

## References

* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), §4.5, pp. 243–244:
  Lemma 4.5.1 for the codes, and Lemma 4.5.2 with its application to weighted sequences.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), module
  `COMB.LagrangeInversion.CycleLemmaWeighted`, theorem `COMB.nsmul_sum_filter_partialSumsPos_eq`:
  the same double count for finite sequences with positive partial sums, whose structure the proof
  here follows.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1,
  module `BGW.Tree.ForestCycle`, theorem `BGW.natCast_mul_forestWeight`: an earlier Lean
  formalization, in a different encoding of plane trees, of the weighted count for plane forests;
  the proofs here are not adapted from it.
-/

public section

namespace List

/-- **The weighted cycle lemma**, for a function `F` on words that is invariant under rotation, with
values in a commutative additive monoid: `n` times the sum of `F` over the forest codes for `r` of
length `n` is `r` times the sum of `F` over the words `v` of length `n` with `v.sum + r = n`. Both
index sets are finite. For `n < r` both are empty, and for `n = 0` or `r = 0` both sides are
`0`. -/
theorem nsmul_finsum_isForestCode {M : Type*} [AddCommMonoid M] {F : List ℕ → M}
    (hF : ∀ v i, F (v.rotate i) = F v) (r n : ℕ) :
    n • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.IsForestCode r}, F v =
      r • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + r = n}, F v := by
  classical
  have hfin : {v : List ℕ | v.length = n ∧ v.sum + r = n}.Finite := by
    refine ((List.finite_length_eq (Fin (n + 1)) n).image (map Fin.val)).subset ?_
    rintro v ⟨hl, hs⟩
    have hv (a : ℕ) (ha : a ∈ v) : a < n + 1 := by have := le_sum_of_mem ha; omega
    exact ⟨v.pmap Fin.mk hv, by simpa using hl, by simp [map_pmap]⟩
  set A := hfin.toFinset
  have hA (v : List ℕ) : v ∈ A ↔ v.length = n ∧ v.sum + r = n := by simp [A]
  have hcodes : {v : List ℕ | v.length = n ∧ v.IsForestCode r} = {v ∈ A | v.IsForestCode r} := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hA]
    exact ⟨fun ⟨hl, hc⟩ => ⟨⟨hl, hc.sum_add_eq_length.trans hl⟩, hc⟩, fun h => ⟨h.1.1, h.2⟩⟩
  -- Rotation by `i` permutes the words of `A` and preserves `F`.
  have hrot (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ v ∈ A with (v.rotate i).IsForestCode r, F v = ∑ v ∈ A with v.IsForestCode r, F v := by
    have hi' : i ≤ n := (Finset.mem_range.mp hi).le
    have hback {v : List ℕ} {j k : ℕ} (hv : v ∈ A) (hjk : j + k = n) :
        (v.rotate j).rotate k = v := by
      rw [rotate_rotate, hjk, ← ((hA v).mp hv).1, rotate_length]
    have hmem {v : List ℕ} (j : ℕ) (hv : v ∈ A) : v.rotate j ∈ A := by
      simpa only [hA, length_rotate, sum_rotate] using hv
    refine Finset.sum_nbij' (fun v => v.rotate i) (fun v => v.rotate (n - i)) ?_ ?_ ?_ ?_
      fun v _ => (hF v i).symm
    all_goals simp only [Finset.mem_filter, and_imp]
    · exact fun v hv hc => ⟨hmem i hv, hc⟩
    · exact fun v hv hc => ⟨hmem _ hv, by rwa [hback hv (Nat.sub_add_cancel hi')]⟩
    · exact fun v hv _ => hback hv (Nat.add_sub_of_le hi')
    · exact fun v hv _ => hback hv (Nat.sub_add_cancel hi')
  rw [hcodes, finsum_mem_coe_finset, finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc
    n • ∑ v ∈ A with v.IsForestCode r, F v
        = ∑ i ∈ Finset.range n, ∑ v ∈ A with (v.rotate i).IsForestCode r, F v := by
      rw [Finset.sum_congr rfl hrot, Finset.sum_const, Finset.card_range]
    _ = ∑ v ∈ A, ∑ i ∈ Finset.range n with (v.rotate i).IsForestCode r, F v :=
      Finset.sum_comm' fun i v => by simp only [Finset.mem_filter]; tauto
    _ = ∑ v ∈ A, r • F v := Finset.sum_congr rfl fun v hv => by
      obtain ⟨hl, hs⟩ := (hA v).mp hv
      rw [Finset.sum_const, ← hl, card_filter_isForestCode_rotate (hs.trans hl.symm)]
    _ = r • ∑ v ∈ A, F v := Finset.sum_nsmul _ _ _

/-- **The weighted cycle lemma for product weights** (Gessel): for weights `w : ℕ → S` in a
commutative semiring, `n` times the total weight `∏ i, w (v i)` of the words `v` of length `n` with
`v.sum + k = n` that are forest codes for `k` is `k` times the total weight of all words `v` of
length `n` with `v.sum + k = n`. For `k > n` both index sets are empty. -/
theorem nsmul_finsum_prod_map_isForestCode {S : Type*} [CommSemiring S] (w : ℕ → S) (k n : ℕ) :
    n • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n ∧ v.IsForestCode k}, (v.map w).prod =
      k • ∑ᶠ v ∈ {v : List ℕ | v.length = n ∧ v.sum + k = n}, (v.map w).prod := by
  have hcodes : {v : List ℕ | v.length = n ∧ v.sum + k = n ∧ v.IsForestCode k} =
      {v | v.length = n ∧ v.IsForestCode k} :=
    Set.ext fun v => and_congr_right fun hl =>
      and_iff_right_of_imp fun hc => hc.sum_add_eq_length.trans hl
  rw [hcodes, nsmul_finsum_isForestCode (F := fun v => (v.map w).prod)
    fun v i => ((rotate_perm v i).map w).prod_eq]

end List
