/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Groups whose automorphisms are transitive on the nonidentity elements

If the automorphisms of a finite group act transitively on its nonidentity elements, then all
nonidentity elements have the same order, which is a prime `p`; the centre of a nontrivial finite
`p`-group is nontrivial and characteristic, so the group is commutative. Hence the group is
elementary abelian: `TauCeti.exists_prime_pow_eq_one_of_forall_exists_mulAut`.

If a group of automorphisms is doubly transitive on the nonidentity elements of a group with at
least four elements, then every element has square one, since an automorphism fixing `n` fixes
`n ^ 2`: `TauCeti.sq_eq_one_of_two_pretransitive_mulAut`.

These are the facts about a regular normal subgroup `N` of a multiply transitive permutation group
that do not mention the permutation group: a point stabilizer acts on `N` by conjugation, as
transitively on the nonidentity elements of `N` as on the remaining points.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press (1999), Theorem 1.6.
* J. D. Dixon, B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer
  (1996), Exercise 7.2.3 and Theorem 7.2A.
-/

public section

namespace TauCeti

open MulAction Subgroup

/-- A finite group whose automorphisms are transitive on its nonidentity elements is
elementary abelian. -/
theorem exists_prime_pow_eq_one_of_forall_exists_mulAut {N : Type*} [Group N] [Finite N]
    (hconj : ∀ m n : N, m ≠ 1 → n ≠ 1 → ∃ f : MulAut N, f m = n) :
    IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ ∀ n : N, n ^ p = 1 := by
  cases subsingleton_or_nontrivial N with
  | inl h =>
    exact ⟨⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩, 2, Nat.prime_two, fun _ ↦ Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := N)).ne'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
    have hpN (n : N) : n ^ p = 1 := by
      by_cases hn : n = 1
      · simp [hn]
      · obtain ⟨g, rfl⟩ := hconj x n (orderOf_eq_prime_iff.mp hx).2 hn
        exact (orderOf_eq_prime_iff.mp ((g.orderOf_eq x).trans hx)).1
    have hP : IsPGroup p N := fun n ↦ ⟨1, by simpa using hpN n⟩
    obtain ⟨z, hz, hzp⟩ := hP.exists_mem_center_orderOf_eq_prime
    have hcenter (n : N) : n ∈ center N := by
      by_cases hn : n = 1
      · exact hn ▸ one_mem _
      · obtain ⟨g, rfl⟩ := hconj z n (orderOf_eq_prime_iff.mp hzp).2 hn
        exact characteristic_iff_le_comap.mp centerCharacteristic g hz
    exact ⟨center_eq_top_iff.mp ((Subgroup.eq_top_iff' _).mpr hcenter), p, hp, hpN⟩

/-- A group of order at least four with a doubly transitive automorphism action on the
nonidentity elements has exponent dividing two. -/
theorem sq_eq_one_of_two_pretransitive_mulAut {N : Type*} [Group N]
    {H : Subgroup (MulAut N)}
    (h2 : IsMultiplyPretransitive H (SubMulAction.complFixedPoint H (1 : N) smul_one) 2)
    (hN : 4 ≤ ENat.card N) (n : N) : n ^ 2 = 1 := by
  classical
  by_contra hn
  have hn1 : n ≠ 1 := by rintro rfl; simp at hn
  have hnn : n ^ 2 ≠ n := by rw [pow_two]; exact mul_ne_left.mpr hn1
  have hc : (({1, n, n ^ 2} : Finset N).card : ℕ∞) < ENat.card N :=
    (lt_of_le_of_lt (by exact_mod_cast Finset.card_le_three)
      (by norm_num : (3 : ℕ∞) < 4)).trans_le hN
  obtain ⟨y, hy⟩ := Finset.exists_notMem_of_card_lt_enatCard hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  -- The three nonidentity elements `n`, `n ^ 2` and `y` as points of the subaction.
  let u : SubMulAction.complFixedPoint H (1 : N) smul_one :=
    ⟨n, SubMulAction.mem_complFixedPoint.2 hn1⟩
  let v : SubMulAction.complFixedPoint H (1 : N) smul_one :=
    ⟨n ^ 2, SubMulAction.mem_complFixedPoint.2 hn⟩
  let w : SubMulAction.complFixedPoint H (1 : N) smul_one :=
    ⟨y, SubMulAction.mem_complFixedPoint.2 hy.1⟩
  have huv : u ≠ v := Subtype.coe_ne_coe.mp hnn.symm
  have huw : u ≠ w := Subtype.coe_ne_coe.mp (Ne.symm hy.2.1)
  obtain ⟨g, hgn, hgy⟩ := is_two_pretransitive_iff.mp h2 huv huw
  have hg : (g : MulAut N) n = n := congrArg Subtype.val hgn
  have hgy' : (g : MulAut N) (n ^ 2) = y := congrArg Subtype.val hgy
  exact hy.2.2 (by rw [← hgy', map_pow, hg])

end TauCeti
