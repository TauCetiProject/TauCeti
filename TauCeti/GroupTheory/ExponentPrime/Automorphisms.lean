/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Groups whose automorphisms are transitive on the nonidentity elements

If the automorphisms of a finite group act transitively on its nonidentity elements, then all
nonidentity elements have the same order, which is a prime `p`; the centre of a nontrivial finite
`p`-group is nontrivial and characteristic, so the group is commutative. Hence the group is
elementary abelian: `TauCeti.exists_prime_pow_eq_one_of_forall_exists_mulAut`.

Now let `H` be a group of automorphisms of a group `N` with at least four elements, acting on the
nonidentity elements of `N`, which form `SubMulAction.complFixedPoint H (1 : N) smul_one`. No
finiteness is assumed.

* If `H` is primitive, then every element of `N` has square one, since `{n, n⁻¹}` is a block
  (`MulAction.isBlock_pair_inv`): `TauCeti.sq_eq_one_of_isPreprimitive_mulAut`. This holds in
  particular if `H` is doubly transitive: `TauCeti.sq_eq_one_of_two_pretransitive_mulAut`.
* If `H` is triply transitive, then `N` has exactly four elements, since an automorphism fixing
  `x` and `y` fixes `x * y`: `TauCeti.natCard_eq_four_of_three_pretransitive_mulAut`.

Transitivity and primitivity are Mathlib's `MulAction.IsMultiplyPretransitive` and
`MulAction.IsPreprimitive`, which ask for no minimum number of points.

These are the facts about a regular normal subgroup `N` of a multiply transitive permutation group
that do not mention the permutation group: a point stabilizer acts on `N` by conjugation, as
transitively and as primitively on the nonidentity elements of `N` as on the remaining points.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press (1999), Theorem 1.6.
* J. D. Dixon, B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer
  (1996), Exercise 7.2.3 and Theorem 7.2A.
-/

public section

open MulAction Subgroup

namespace TauCeti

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

/-- Let `H` be a group of automorphisms of a group `N` with at least four elements. If `H` is
primitive on the nonidentity elements of `N`, then every element of `N` has square one. -/
theorem sq_eq_one_of_isPreprimitive_mulAut {N : Type*} [Group N] {H : Subgroup (MulAut N)}
    (hH : IsPreprimitive H (SubMulAction.complFixedPoint H (1 : N) smul_one))
    (hN : 4 ≤ ENat.card N) (n : N) : n ^ 2 = 1 := by
  classical
  obtain rfl | hn := eq_or_ne n 1
  · exact one_pow 2
  rcases hH.isTrivialBlock_of_isBlock (isBlock_pair_inv (M := H) n).subtypeVal_preimage with h | h
  · -- The block has one element, so `n = n⁻¹`.
    have hinv : n = n⁻¹ := congrArg Subtype.val
      (h (x := ⟨n, SubMulAction.mem_complFixedPoint.2 hn⟩) (by simp)
        (y := ⟨n⁻¹, SubMulAction.mem_complFixedPoint.2 (inv_ne_one.2 hn)⟩) (by simp))
    rwa [pow_two, mul_eq_one_iff_eq_inv]
  · -- The block is everything, but some element is none of `1`, `n` and `n⁻¹`.
    obtain ⟨z, hz⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := {1, n, n⁻¹})
      (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le Finset.card_le_three) hN)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases Set.eq_univ_iff_forall.mp h ⟨z, SubMulAction.mem_complFixedPoint.2 hz.1⟩ with hzn | hzn
    · exact (hz.2.1 hzn).elim
    · exact (hz.2.2 hzn).elim

/-- Let `H` be a group of automorphisms of a group `N` with at least four elements. If `H` is
doubly transitive on the nonidentity elements of `N`, then every element of `N` has square
one. -/
theorem sq_eq_one_of_two_pretransitive_mulAut {N : Type*} [Group N]
    {H : Subgroup (MulAut N)}
    (h2 : IsMultiplyPretransitive H (SubMulAction.complFixedPoint H (1 : N) smul_one) 2)
    (hN : 4 ≤ ENat.card N) (n : N) : n ^ 2 = 1 :=
  sq_eq_one_of_isPreprimitive_mulAut (isPreprimitive_of_is_two_pretransitive h2) hN n

/-- Let `H` be a group of automorphisms of a group `N` with at least four elements. If `H` is
triply transitive on the nonidentity elements of `N`, then `N` has exactly four elements. -/
theorem natCard_eq_four_of_three_pretransitive_mulAut {N : Type*} [Group N]
    {H : Subgroup (MulAut N)}
    (h3 : IsMultiplyPretransitive H (SubMulAction.complFixedPoint H (1 : N) smul_one) 3)
    (hN : 4 ≤ ENat.card N) : Nat.card N = 4 := by
  classical
  have key (s : Finset N) (hs : s.card ≤ 3) : ∃ z, z ∉ s :=
    Finset.exists_notMem_of_card_lt_enatCard
      (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hs) hN)
  obtain ⟨x, hx⟩ := key {1} (by simp)
  obtain ⟨y, hy⟩ := key {1, x, x⁻¹} Finset.card_le_three
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  -- Every element other than `1`, `x` and `y` is `x * y`: an automorphism fixing `x` and `y`
  -- sends `x * y` to it.
  have hxy (z : N) (hz1 : z ≠ 1) (hzx : z ≠ x) (hzy : z ≠ y) : z = x * y := by
    let mk (w : N) (hw : w ≠ 1) : SubMulAction.complFixedPoint H (1 : N) smul_one :=
      ⟨w, SubMulAction.mem_complFixedPoint.2 hw⟩
    have hne {w w' : N} (hw : w ≠ 1) (hw' : w' ≠ 1) (h : w ≠ w') : mk w hw ≠ mk w' hw' :=
      Subtype.coe_ne_coe.mp h
    have hxy1 : x * y ≠ 1 := fun h ↦ hy.2.2 (eq_inv_of_mul_eq_one_right h)
    obtain ⟨g, hgx, hgy, hgz⟩ := is_three_pretransitive_iff.mp h3
      (hne hx hy.1 (Ne.symm hy.2.1)) (hne hx hxy1 (by simpa using hy.1))
      (hne hy.1 hxy1 (by simpa using hx)) (hne hx hy.1 (Ne.symm hy.2.1))
      (hne hx hz1 (Ne.symm hzx)) (hne hy.1 hz1 (Ne.symm hzy))
    have hgx' : (g : MulAut N) x = x := congrArg Subtype.val hgx
    have hgy' : (g : MulAut N) y = y := congrArg Subtype.val hgy
    have hgz' : (g : MulAut N) (x * y) = z := congrArg Subtype.val hgz
    rw [← hgz', map_mul, hgx', hgy']
  -- So `N` has at most the four elements `1`, `x`, `y` and `x * y`.
  have hle : ENat.card N ≤ 4 := by
    by_contra! hlt
    obtain ⟨z, hz⟩ := Finset.exists_notMem_of_card_lt_enatCard (s := {1, x, y, x * y})
      (lt_of_le_of_lt (by exact_mod_cast Finset.card_le_four) hlt)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hz.2.2.2 (hxy z hz.1 hz.2.1 hz.2.2.1)
  rw [← ENat.toNat_card, le_antisymm hle hN, ENat.toNat_ofNat]

end TauCeti
