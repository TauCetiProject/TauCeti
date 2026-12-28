/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Data.Nat.GCD

/-!
# Representatives modulo a primary component

In a torsion abelian group, the index of the `n`-primary component counts the elements of
order prime to `n`. Indeed, every coset has a unique such representative, even when neither
the primary component nor its quotient is finite.

In a commutative group the elements of order prime to `n` already form a subgroup: the subgroup
they generate contains no other element. So the `n`-primary component and the elements of order
prime to `n` are complementary subgroups of a torsion abelian group, as for the decomposition of a
finite abelian group into its Sylow `p`-subgroup and its `p'`-part.

## Main results

* `IsMulTorsion.mk_primaryComponent_restrict_coprime_bijective`: the quotient map modulo the
  `n`-primary component is bijective on the elements of order prime to `n`.
* `Subgroup.mem_closure_setOf_orderOf_coprime_iff`: in a commutative group, the subgroup generated
  by the elements of order prime to `n` consists of these elements.
* `TauCeti.pow_mul_eq_one_of_coprime`: if `a` kills `x ^ m` and `b` kills `x ^ n`, with `m` and `n`
  coprime, then `a * b` kills `x`.
-/

public section

/-- If `(x ^ m) ^ a = 1` and `(x ^ n) ^ b = 1` in a monoid, with `m` and `n` coprime, then
`x ^ (a * b) = 1`. -/
@[to_additive mul_nsmul_eq_zero_of_coprime
/-- If `a • m • x = 0` and `b • n • x = 0` in an additive monoid, with `m` and `n` coprime, then
`(a * b) • x = 0`. -/]
theorem TauCeti.pow_mul_eq_one_of_coprime {M : Type*} [Monoid M] {x : M} {a b m n : ℕ}
    (h : m.Coprime n) (ha : (x ^ m) ^ a = 1) (hb : (x ^ n) ^ b = 1) : x ^ (a * b) = 1 := by
  refine (pow_eq_one_iff_of_coprime h).1 ⟨?_, ?_⟩
  · rw [← pow_mul, mul_right_comm, mul_comm a, pow_mul, pow_mul, ha, one_pow]
  · rw [← pow_mul, mul_assoc, mul_comm, mul_comm b, pow_mul, pow_mul, hb, one_pow]

/-- The quotient map modulo the `n`-primary component of a torsion abelian group is bijective
on the elements with order prime to `n`. -/
@[to_additive /-- The quotient map modulo the `n`-primary component of a torsion abelian group is
bijective on the elements with order prime to `n`. -/]
theorem IsMulTorsion.mk_primaryComponent_restrict_coprime_bijective {G : Type*} [CommGroup G]
    (hG : IsMulTorsion G) (n : ℕ) :
    Function.Bijective fun x : {x : G // (orderOf x).Coprime n} ↦
      (x.val : G ⧸ CommGroup.primaryComponent G n) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp (QuotientGroup.eq_iff_div_mem.mp h)
    have hxy : orderOf (x / y) ∣ orderOf x * orderOf y := by
      simpa only [div_eq_mul_inv, orderOf_inv] using
        (Commute.all x y⁻¹).orderOf_mul_dvd_mul_orderOf
    apply Subtype.ext
    exact div_eq_one.mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((hx.mul_left hy).pow_right k) hxy
        (orderOf_dvd_of_pow_eq_one hk)))
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    -- Split the order of x as a primary factor a and a coprime factor c.
    obtain ⟨a, c, hac, ha, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime (hG x).orderOf_pos.ne' n
    have hcx : (x ^ a) ^ c = 1 := by rw [← pow_mul, ← hac, pow_orderOf_eq_one]
    have hcop := hc.of_dvd_left (orderOf_dvd_of_pow_eq_one hcx)
    obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime ((hcop.pow_right _).of_dvd_right ha).symm
    refine ⟨⟨(x ^ a) ^ b, hc.of_dvd_left (orderOf_dvd_of_pow_eq_one ?_)⟩,
      QuotientGroup.eq_iff_div_mem.mpr ?_⟩
    · rw [pow_right_comm, hcx, one_pow]
    · refine CommGroup.mem_primaryComponent.mpr ⟨orderOf x, ?_⟩
      have hax : ((x ^ a) ^ b / x) ^ a = 1 := by
        rw [div_pow, pow_right_comm (x ^ a) b a, hb, div_self']
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hax).trans ha)

open scoped IsMulCommutative in
/-- **The elements of order prime to `n` form a subgroup** of a commutative group: the subgroup
they generate consists of these elements. This fails without commutativity: in `S₃` with `n = 3`,
the transpositions generate the 3-cycles. -/
@[to_additive /-- **The elements of order prime to `n` form a subgroup** of a commutative group: the
subgroup they generate consists of these elements. -/]
theorem Subgroup.mem_closure_setOf_orderOf_coprime_iff {G : Type*} [Group G] [IsMulCommutative G]
    {n : ℕ} {g : G} :
    g ∈ Subgroup.closure {g : G | (orderOf g).Coprime n} ↔ (orderOf g).Coprime n := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.subset_closure hg⟩
  induction hg using Subgroup.closure_induction with
  | mem _ hx => exact hx
  | one => simp
  | mul x y _ _ hx hy =>
    exact Nat.Coprime.coprime_dvd_left (Commute.all x y).orderOf_mul_dvd_mul_orderOf
      (hx.mul_left hy)
  | inv x _ hx => rwa [orderOf_inv]
