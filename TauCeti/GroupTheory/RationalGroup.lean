/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Torsion
import TauCeti.Data.ZMod.Units
import TauCeti.GroupTheory.Perm.Cycle.Power

/-!
# Rational groups

A group `G` is **rational** (`TauCeti.IsRationalGroup G`) when every element `x` is conjugate to
each of its powers `x ^ n` with `n` prime to the order of `x`. For `x` of finite order these
powers are the generators of the cyclic subgroup `⟨x⟩`. For a finite group this is the
class-theoretic form of the condition, not treated here, that every complex irreducible character
takes rational values.
The symmetric groups on finite types are rational, while a commutative group is rational only
when its elements of finite order square to `1`.

The class is closed under isomorphism (`MulEquiv.isRationalGroup_iff`), under arbitrary products
(`TauCeti.isRationalGroup_pi_iff`, `TauCeti.isRationalGroup_prod_iff`), and under surjective
homomorphisms out of a torsion group (`TauCeti.IsRationalGroup.of_surjective`), so in particular
under quotients of finite groups. It is not closed under subgroups: the alternating group `A₃`,
cyclic of order three, sits inside the rational group `S₃`.

An element of infinite order is only required to be conjugate to its first power, since `1` is
the only natural number prime to `orderOf x = 0`. So the infinite cyclic group is rational, and the
torsion hypothesis in `TauCeti.IsRationalGroup.of_surjective` cannot be dropped, as the quotient
map `ℤ → ℤ ⧸ 3ℤ` shows.

## Main definitions

* `TauCeti.IsRationalGroup G`: every element is conjugate to each of its powers of exponent prime
  to its order.

## Main results

* `TauCeti.isRationalGroup_iff_forall_coprime_exponent`: in a group of nonzero exponent `e`, it is
  enough to test the exponents prime to `e`.
* `TauCeti.IsRationalGroup.isConj_inv`: in a rational group, an element of finite order is
  conjugate to its inverse.
* `TauCeti.isRationalGroup_iff_forall_isConj_inv`: when every element has order dividing `4` or
  `6`, a group is rational exactly when every element is conjugate to its inverse.
* `TauCeti.isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one`: a commutative group is rational
  exactly when its elements of finite order square to `1`.
* `TauCeti.IsRationalGroup.of_surjective`, `TauCeti.IsRationalGroup.quotient`: closure under
  homomorphic images of torsion groups.
* `TauCeti.isRationalGroup_pi_iff`, `TauCeti.isRationalGroup_prod_iff`: a product is rational
  exactly when every factor is.
* `Equiv.Perm.isRationalGroup`: the symmetric group on a finite type is rational.

## References

* D. Kletzing, *Structure and Representations of Q-Groups*, Lecture Notes in Mathematics 1084,
  Springer (1984).
-/

public section

open Function

namespace TauCeti

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- A group is **rational** when every element `x` is conjugate to each power `x ^ n` whose
exponent `n` is prime to the order of `x`. For an element of infinite order the only such
exponent is `n = 1`, so the condition only concerns elements of finite order. -/
def IsRationalGroup : Prop :=
  ∀ x : G, ∀ n : ℕ, n.Coprime (orderOf x) → IsConj x (x ^ n)

/-- Unfolds `TauCeti.IsRationalGroup`. -/
theorem isRationalGroup_iff :
    IsRationalGroup G ↔ ∀ x : G, ∀ n : ℕ, n.Coprime (orderOf x) → IsConj x (x ^ n) :=
  Iff.rfl

/-- In a rational group, an element is conjugate to each power of exponent prime to its order. -/
theorem IsRationalGroup.isConj_pow (h : IsRationalGroup G) (x : G) {n : ℕ}
    (hn : n.Coprime (orderOf x)) : IsConj x (x ^ n) :=
  h x n hn

/-- In a rational group, every element of finite order is conjugate to its inverse. -/
theorem IsRationalGroup.isConj_inv (h : IsRationalGroup G) {x : G} (hx : IsOfFinOrder x) :
    IsConj x x⁻¹ := by
  have hpos := hx.orderOf_pos
  have hinv : x ^ (orderOf x - 1) = x⁻¹ := by
    rw [pow_sub x hpos, pow_orderOf_eq_one, pow_one, one_mul]
  exact hinv ▸ h.isConj_pow x ((Nat.coprime_self_sub_left hpos).mpr (Nat.coprime_one_left _))

/-- In a group of nonzero exponent `e`, rationality only needs to be tested on the exponents
prime to `e`: these are the powers through which the units of `ZMod e` act. -/
theorem isRationalGroup_iff_forall_coprime_exponent (hG : Monoid.exponent G ≠ 0) :
    IsRationalGroup G ↔
      ∀ x : G, ∀ n : ℕ, n.Coprime (Monoid.exponent G) → IsConj x (x ^ n) := by
  refine ⟨fun h x n hn ↦ h x n (hn.coprime_dvd_right (Monoid.order_dvd_exponent x)),
    fun h x n hn ↦ ?_⟩
  obtain ⟨n', hn', hmod⟩ := hn.exists_coprime_modEq hG
  rw [← pow_eq_pow_iff_modEq.mpr hmod]
  exact h x n' hn'

/-- Modulo `m ∣ 4` or `m ∣ 6`, the only residues prime to `m` are `1` and `-1`. -/
private theorem mod_eq_one_or_eq_sub_one {m n : ℕ} (hm : m ∣ 4 ∨ m ∣ 6)
    (hn : n.Coprime m) : n % m = 1 % m ∨ n % m = m - 1 := by
  have hm0 : 0 < m := by
    rcases hm with hm | hm <;> exact Nat.pos_of_dvd_of_pos hm (by norm_num)
  have hr : (n % m).Coprime m := by rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hlt := Nat.mod_lt n hm0
  have hle : m ≤ 6 := by
    rcases hm with hm | hm <;> have := Nat.le_of_dvd (by norm_num) hm <;> omega
  generalize n % m = r at hr hlt ⊢
  interval_cases m <;> interval_cases r <;> revert hm hr <;> decide

/-- When every element has order dividing `4` or `6`, the only units modulo an element order are
`±1`, so a group is rational exactly when every element is conjugate to its inverse. This covers
the groups of exponent dividing `4` or `6`, such as the quaternion group of order eight and the
symmetric group `S₃`. -/
theorem isRationalGroup_iff_forall_isConj_inv (hG : ∀ x : G, orderOf x ∣ 4 ∨ orderOf x ∣ 6) :
    IsRationalGroup G ↔ ∀ x : G, IsConj x x⁻¹ := by
  have hfin (x : G) : IsOfFinOrder x := by
    rw [← orderOf_pos_iff]
    rcases hG x with hx | hx <;> exact Nat.pos_of_dvd_of_pos hx (by norm_num)
  refine ⟨fun h x ↦ h.isConj_inv (hfin x), fun h x n hn ↦ ?_⟩
  · have hx := hfin x
    rw [← pow_mod_orderOf]
    rcases mod_eq_one_or_eq_sub_one (hG x) hn with hr | hr
    · rw [hr, pow_mod_orderOf, pow_one]
    · rw [hr, pow_sub x hx.orderOf_pos, pow_orderOf_eq_one, pow_one, one_mul]
      exact h x

open scoped IsMulCommutative in
/-- A commutative group is rational exactly when each of its elements of finite order squares to
`1`: conjugacy is equality, and an element of finite order is a power of its inverse. -/
theorem isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one [IsMulCommutative G] :
    IsRationalGroup G ↔ ∀ x : G, IsOfFinOrder x → x ^ 2 = 1 := by
  refine ⟨fun h x hx ↦ ?_, fun h x n hn ↦ ?_⟩
  · rw [sq, mul_eq_one_iff_eq_inv]
    exact isConj_iff_eq.mp (h.isConj_inv hx)
  · rw [isConj_iff_eq]
    by_cases hx : IsOfFinOrder x
    · have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (h x hx)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · rw [h2', Nat.coprime_two_right] at hn
        obtain ⟨k, rfl⟩ := hn
        rw [pow_succ, pow_mul, h x hx, one_pow, one_mul]
    · rw [orderOf_eq_zero_iff.mpr hx, Nat.coprime_zero_right] at hn
      rw [hn, pow_one]

/-- Rationality is invariant under isomorphism. -/
theorem _root_.MulEquiv.isRationalGroup_iff (e : G ≃* H) :
    IsRationalGroup G ↔ IsRationalGroup H := by
  refine ⟨fun h y n hn ↦ ?_, fun h x n hn ↦ ?_⟩
  · rw [← e.symm.orderOf_eq] at hn
    simpa using e.toMonoidHom.map_isConj (h.isConj_pow (e.symm y) hn)
  · rw [← e.orderOf_eq] at hn
    simpa using e.symm.toMonoidHom.map_isConj (h.isConj_pow (e x) hn)

/-- A homomorphic image of a rational torsion group is rational. An exponent prime to the order of
`f x` is lifted, modulo that order, to one prime to the order of `x`.

The torsion hypothesis cannot be dropped: the infinite cyclic group is rational, while its
quotient of order three is not. -/
theorem IsRationalGroup.of_surjective (h : IsRationalGroup G) (hG : IsMulTorsion G)
    {f : G →* H} (hf : Surjective f) : IsRationalGroup H := by
  intro y n hn
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n', hn', hmod⟩ := hn.exists_coprime_modEq (hG x).orderOf_pos.ne'
  rw [← pow_eq_pow_iff_modEq.mpr hmod, ← map_pow]
  exact f.map_isConj (h.isConj_pow x hn')

/-- A quotient of a rational torsion group is rational. -/
theorem IsRationalGroup.quotient (h : IsRationalGroup G) (hG : IsMulTorsion G)
    (N : Subgroup G) [N.Normal] : IsRationalGroup (G ⧸ N) :=
  h.of_surjective hG (QuotientGroup.mk'_surjective N)

/-- A product of groups is rational exactly when every factor is. Conjugacy in the product is
conjugacy in each coordinate, and the order of each coordinate divides the order of the whole
element. -/
theorem isRationalGroup_pi_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] :
    IsRationalGroup (∀ i, G i) ↔ ∀ i, IsRationalGroup (G i) := by
  classical
  refine ⟨fun h i x n hn ↦ ?_, fun h x n hn ↦ ?_⟩
  · rw [← orderOf_piMulSingle i] at hn
    simpa using (Pi.evalMonoidHom G i).map_isConj (h.isConj_pow (Pi.mulSingle i x) hn)
  · have hc i : IsConj (x i) (x i ^ n) :=
      h i (x i) n (hn.coprime_dvd_right (orderOf_map_dvd (Pi.evalMonoidHom G i) x))
    choose c hc using fun i ↦ isConj_iff.mp (hc i)
    exact isConj_iff.mpr ⟨fun i ↦ c i, funext fun i ↦ by simpa using hc i⟩

/-- A product of two groups is rational exactly when both factors are. -/
theorem isRationalGroup_prod_iff :
    IsRationalGroup (G × H) ↔ IsRationalGroup G ∧ IsRationalGroup H := by
  refine ⟨fun h ↦ ⟨fun x n hn ↦ ?_, fun y n hn ↦ ?_⟩, fun ⟨hG, hH⟩ x n hn ↦ ?_⟩
  · rw [← orderOf_injective (MonoidHom.inl G H) (Prod.mk_left_injective 1) x] at hn
    simpa using (MonoidHom.fst G H).map_isConj (h.isConj_pow (x, 1) hn)
  · rw [← orderOf_injective (MonoidHom.inr G H) (Prod.mk_right_injective 1) y] at hn
    simpa using (MonoidHom.snd G H).map_isConj (h.isConj_pow (1, y) hn)
  · obtain ⟨c, hc⟩ := isConj_iff.mp
      (hG x.1 n (hn.coprime_dvd_right orderOf_fst_dvd_orderOf))
    obtain ⟨d, hd⟩ := isConj_iff.mp
      (hH x.2 n (hn.coprime_dvd_right orderOf_snd_dvd_orderOf))
    exact isConj_iff.mpr ⟨(c, d), Prod.ext (by simpa using hc) (by simpa using hd)⟩

end TauCeti

/-- The symmetric group on a finite type is rational: a power of a permutation with exponent prime
to its order has the same cycle type, hence is conjugate to it. -/
theorem Equiv.Perm.isRationalGroup {α : Type*} [Finite α] : TauCeti.IsRationalGroup (Perm α) := by
  classical
  cases nonempty_fintype α
  intro σ n hn
  exact isConj_iff_cycleType_eq.mpr (cycleType_pow_of_coprime hn).symm
