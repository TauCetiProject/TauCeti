/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Regular.Stabilizer
import Mathlib.GroupTheory.PGroup
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Multiply transitive groups with a regular normal subgroup

Let a group `G` act on `Ω`, and let `N` be a normal subgroup of `G` that acts regularly on `Ω`
(`MulAction.IsPretransitive N Ω` and `IsCancelSMul N Ω`). The stabilizer of a point acts on `N` by
conjugation, as transitively and as primitively on the elements of `N` other than `1` as on the
remaining points (`Subgroup.isMultiplyPretransitive_succ_iff_of_regular_normal`,
`Subgroup.isMultiplyPreprimitive_succ_iff_of_regular_normal`). So the more transitive `G` is, the
more automorphisms `N` has, and this restricts `N` and the degree:

* if `Ω` is finite and nonempty and `G` is 2-transitive, then `N` is elementary abelian and the
  degree is a power of a prime; the same holds for a nontrivial finite normal subgroup `N` that
  acts freely on a nonempty `Ω`, which is then regular; and a finite normal subgroup that acts
  faithfully acts freely if and only if it is commutative;
* if `G` is 2-primitive, or 3-transitive, on at least four points, then every element of `N` has
  square `1`;
* if `G` is 4-transitive on at least four points, then there are exactly four points.

The statements about a group and a group of its automorphisms that these rest on are in
`TauCeti.GroupTheory.ExponentPrime.Automorphisms`.

Transitivity and primitivity are Mathlib's `MulAction.IsMultiplyPretransitive` and
`MulAction.IsMultiplyPreprimitive`, which ask for no minimum number of points; this is why the
last three statements assume at least four points. The two statements on squares need `N` only to
act freely: a normal subgroup of a primitive group that acts freely is trivial or regular.

## Main results

* `Subgroup.exists_prime_pow_eq_one_of_regular_normal`: a regular normal subgroup of a 2-transitive
  group of finite degree is elementary abelian, and the degree is a power of the same prime.
* `Subgroup.exists_prime_pow_eq_one_of_normal_of_ne_bot`: a nontrivial finite normal subgroup of
  a 2-transitive group that acts freely on a nonempty type is regular and elementary abelian, and
  the degree is a power of the same prime.
* `Subgroup.isCancelSMul_iff_isMulCommutative_of_normal`: a finite normal subgroup of a
  2-transitive group that acts faithfully acts freely if and only if it is commutative.
* `Subgroup.sq_eq_one_of_regular_normal_of_two_preprimitive`,
  `Subgroup.sq_eq_one_of_regular_normal_of_three_pretransitive`: in a 2-primitive or 3-transitive
  group of degree at least four, the elements of a normal subgroup acting freely have square `1`.
* `Subgroup.natCard_eq_four_of_regular_normal_of_four_pretransitive`: a 4-transitive group of
  degree at least four with a regular normal subgroup has degree four.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, Theorem 1.6.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 7.2.3 and Theorem 7.2A.
-/

public section

open MulAction

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G) [N.Normal] [IsCancelSMul N Ω]

/-- Let `G` act 2-transitively on a finite nonempty type `Ω`, and let `N` be a normal subgroup of
`G` acting regularly on `Ω`. Then `N` is elementary abelian: it is commutative and there is a prime
`p` with `n ^ p = 1` for all `n : N`. Moreover the number of points is a power of `p`; when there
is one point, `N` is trivial, every prime `p` qualifies, and the power is `p ^ 0`. -/
theorem exists_prime_pow_eq_one_of_regular_normal [IsPretransitive N Ω] [Finite Ω] [Nonempty Ω]
    [IsMultiplyPretransitive G Ω 2] :
    IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ (∀ n : N, n ^ p = 1) ∧ ∃ d : ℕ, Nat.card Ω = p ^ d := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have : Finite N := .of_equiv Ω (regularEquiv N a).symm
  obtain ⟨hc, p, hp, hpN⟩ :=
    TauCeti.exists_prime_pow_eq_one_of_forall_exists_mulAut fun m n hm hn ↦
      let ⟨g, _, hg⟩ :=
        (N.isMultiplyPretransitive_two_iff_of_regular_normal a).mp inferInstance m n hm hn
      ⟨MulAut.conjNormal g, hg⟩
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p N := fun n ↦ ⟨1, by rw [pow_one, hpN n]⟩
  exact ⟨hc, p, hp, hpN,
    (IsPGroup.iff_card.mp hP).imp fun d hd ↦ (natCard_eq_of_regular N a).symm.trans hd⟩

/-- Let `G` act 2-transitively on a nonempty type `Ω`, and let `N` be a nontrivial finite normal
subgroup of `G` acting freely on `Ω`. Then `N` acts transitively, and so regularly, on `Ω`, and
`N` is elementary abelian: it is commutative and there is a prime `p` with `n ^ p = 1` for all
`n : N`. Moreover the number of points is a power of `p`. -/
theorem exists_prime_pow_eq_one_of_normal_of_ne_bot [Finite N] [Nonempty Ω]
    [IsMultiplyPretransitive G Ω 2] (hN : N ≠ ⊥) :
    IsPretransitive N Ω ∧ IsMulCommutative N ∧
      ∃ p : ℕ, p.Prime ∧ (∀ n : N, n ^ p = 1) ∧ ∃ d : ℕ, Nat.card Ω = p ^ d := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have := (nontrivial_iff_ne_bot N).mpr hN
  obtain ⟨n, hn⟩ := exists_ne (1 : N)
  -- The group `G` is primitive and `n` moves `a`, so `N` is transitive, and `Ω` is finite.
  have : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive inferInstance
  have htrans : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦
    hn <| IsCancelSMul.eq_one_of_smul (mem_fixedPoints.mp (Set.eq_univ_iff_forall.mp hfix a) n)
  have : Finite Ω := .of_equiv N (regularEquiv N a)
  exact ⟨htrans, N.exists_prime_pow_eq_one_of_regular_normal⟩

omit [IsCancelSMul N Ω] in
/-- Let `G` act 2-transitively on `Ω`, and let `N` be a finite normal subgroup of `G` that acts
faithfully on `Ω`. Then `N` acts freely on `Ω` if and only if it is commutative. -/
theorem isCancelSMul_iff_isMulCommutative_of_normal [Finite N] [FaithfulSMul N Ω]
    [IsMultiplyPretransitive G Ω 2] : IsCancelSMul N Ω ↔ IsMulCommutative N := by
  have : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive inferInstance
  refine ⟨fun _ ↦ ?_, fun _ ↦ isCancelSMul_of_normal_of_isMulCommutative N⟩
  obtain rfl | hN := eq_or_ne N ⊥
  · infer_instance
  · -- A nontrivial `N` acting faithfully acts on a nonempty type.
    have := (nontrivial_iff_ne_bot N).mpr hN
    have := FaithfulSMul.nonempty N Ω
    exact (N.exists_prime_pow_eq_one_of_normal_of_ne_bot (Ω := Ω) hN).2.1

/-- Let `G` act 2-primitively (Mathlib's `MulAction.IsMultiplyPreprimitive G Ω 2`) on a type `Ω`
with at least four points, and let `N` be a normal subgroup of `G` acting freely on `Ω`, for
instance a regular normal subgroup. Then every element of `N` has square `1`. -/
theorem sq_eq_one_of_regular_normal_of_two_preprimitive [IsMultiplyPreprimitive G Ω 2]
    (hΩ : 4 ≤ ENat.card Ω) (n : N) : n ^ 2 = 1 := by
  obtain ⟨a⟩ := (ENat.one_le_card_iff_nonempty Ω).mp (le_trans (by norm_num) hΩ)
  obtain rfl | hn := eq_or_ne n 1
  · exact one_pow 2
  -- The group `G` is primitive and `n` moves `a`, so `N` is transitive, and hence regular.
  have : IsPreprimitive G Ω := isPreprimitive_of_is_two_pretransitive inferInstance
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦ hn <|
    IsCancelSMul.eq_one_of_smul (mem_fixedPoints.mp (Set.eq_univ_iff_forall.mp hfix a) n)
  exact TauCeti.sq_eq_one_of_isPreprimitive_mulAut
    ((is_one_preprimitive_iff _ _).mp
      ((N.isMultiplyPreprimitive_succ_iff_of_regular_normal a le_rfl).mp inferInstance))
    (hΩ.trans_eq (enatCard_eq_of_regular N a).symm) n

/-- Let `G` act 3-transitively on a type `Ω` with at least four points, and let `N` be a normal
subgroup of `G` acting freely on `Ω`, for instance a regular normal subgroup. Then every element
of `N` has square `1`. -/
theorem sq_eq_one_of_regular_normal_of_three_pretransitive [IsMultiplyPretransitive G Ω 3]
    (hΩ : 4 ≤ ENat.card Ω) (n : N) : n ^ 2 = 1 :=
  have : IsMultiplyPreprimitive G Ω 2 :=
    isMultiplyPreprimitive_of_isMultiplyPretransitive_succ G Ω (le_trans (by norm_num) hΩ)
  N.sq_eq_one_of_regular_normal_of_two_preprimitive hΩ n

/-- Let `G` act 4-transitively on a type `Ω` with at least four points. If `G` has a normal
subgroup `N` acting regularly on `Ω`, then `Ω` has exactly four points. -/
theorem natCard_eq_four_of_regular_normal_of_four_pretransitive [IsPretransitive N Ω]
    [IsMultiplyPretransitive G Ω 4] (hΩ : 4 ≤ ENat.card Ω) : Nat.card Ω = 4 := by
  obtain ⟨a⟩ := (ENat.one_le_card_iff_nonempty Ω).mp (le_trans (by norm_num) hΩ)
  rw [← natCard_eq_of_regular N a]
  exact TauCeti.natCard_eq_four_of_three_pretransitive_mulAut
    ((N.isMultiplyPretransitive_succ_iff_of_regular_normal a 3).mp inferInstance)
    (hΩ.trans_eq (enatCard_eq_of_regular N a).symm)

end Subgroup
