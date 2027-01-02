/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Basic
public import TauCeti.Data.Nat.Factorization.MulDvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Coprime

/-!
# Orders of elements and cardinalities

Let `g` have finite order `n` and let `f` divide `n`. The order of `g ^ k` is `n / gcd n k`, so
`f` divides it exactly when `f * gcd n k` divides `n`. That condition is decided one prime of `f`
at a time: it fails at `p` exactly when `k` is divisible by `p ^ (v_p n - v_p f + 1)`, the room
`n` leaves at `p` after `f`, plus one.

In a finite additive group with one, the cardinality casts to `0`, as Mathlib's
`Nat.cast_card_eq_zero` records, so the cardinality minus one casts to `-1`.

An `n`-th root of unity `x` is determined by its powers `x ^ (n / ℓ ^ v_ℓ(n))` at the primes
`ℓ ∣ n`, the projections of `x` to its `ℓ`-primary parts.

By Euler's theorem, raising an `n`-th root of unity to the power `q ^ φ(n)`, for `q` prime to `n`,
does nothing. In a group of order `N`, every `d`-th power is killed by the
`(N / gcd(N, d))`-th power map, since `d * (N / gcd(N, d))` is a multiple of `N`.

An element squaring to `1` only sees the parity of its exponent, so identities between products
of powers of such elements reduce to congruences modulo `2` between the exponents.

An element `x` of odd order `2 * r + 1` is the square of `x ^ (r + 1)`, so an element that is not a
square has even order. In the unit group of a finite field this turns a quadratic nonresidue into
an element of even multiplicative order.

If conjugation by `s` raises an element `t` of finite order to a power `q`, then `q` is
prime to the order of `t`, since conjugation preserves orders, and so `s` normalizes the cyclic
subgroup `⟨t⟩`. This is the finite shadow of a relation `s t s⁻¹ = t ^ q`, such as the one between
Frobenius and tame inertia.

A homomorphism into a commutative monoid has finite order exactly when its values have a common
positive exponent equal to one; the source only needs a multiplication and identity.

The order of the image of `g` in a quotient group `G ⧸ K` divides `n` exactly when `g ^ n` lies
in `K`; for a finite quotient, this is how the iterates of `g` that land in `K` are counted.
In particular `g ^ d ∈ K` for `d` that order. When the image of `g` has finite order, `g ^ d` is
the least positive power of `g` lying in `K`; otherwise `d = 0` and `g ^ d = 1`.

## Main results

* `MonoidHom.isOfFinOrder_iff_exists_pow_apply_eq_one`: the common-exponent characterization
  of finite order for monoid homomorphisms.
* `MonoidHom.pow_natCard_eq_one`, and its additive counterpart: raising a homomorphism from a
  group into a commutative monoid to `Nat.card G` yields the trivial homomorphism.
* `Nat.Coprime.subsingleton_monoidHom`, and its additive counterpart: a group of order prime to `n`
  has only the trivial homomorphism to a monoid in which every element has `n`-th power `1`.
* `MonoidHom.isOfFinOrder_of_finite_range`, and its additive counterpart: every value of a
  homomorphism from a group with finite range has finite order.
* `MonoidHom.orderOf_apply_pos_of_finite_range`, and its additive counterpart: the order of every
  value of a homomorphism of groups with finite range is positive.
* `SemiconjBy.orderOf_eq_of_isRegular`, and its additive counterpart: semiconjugacy by a regular
  (left- and right-cancellative) element preserves multiplicative order in any monoid.
* `Nat.Prime.pow_succ_dvd_orderOf_of_pow_ne_one`: a lower bound on prime-power orders.
* `Nat.Coprime.dvd_orderOf_pow`, and its additive counterpart: a divisor of the order still
  divides the order of a power with coprime exponent.
* `IsOfFinOrder.dvd_orderOf_pow_iff`, and its additive counterpart: divisibility of the order of
  a power as non-divisibility of its exponent by a prime power at each prime of `f`.
* `IsConj.orderOf_eq`, and its additive counterpart: conjugate elements of a monoid have the same
  order.
* `Commute.eq_of_mul_eq_mul_of_coprime`: in a commuting factorisation `x = a * u` with
  `a ^ m = 1`, `u ^ n = 1` and `m` prime to `n`, the factor `a` is determined by `x`, since it is
  the power `x ^ k` for `k ≡ 1 [MOD m]`, `k ≡ 0 [MOD n]`.
* `IsCoprime.orderOf_zpow`, and its additive counterpart: an integer exponent coprime to the order
  of `x` preserves it.
* `QuotientGroup.orderOf_mk_dvd_iff_pow_mem`, and its additive counterpart: the order of the
  image of `g` in a quotient `G ⧸ K` divides `n` exactly when `g ^ n ∈ K`.
* `Subgroup.mem_of_pow_mem_of_coprime_index`, and its additive counterpart: a normal subgroup
  contains `g` as soon as it contains a power of `g` with exponent coprime to its index.
* `TauCeti.finite_of_powers_eq_top`: a group generated as a monoid by one element is finite.
* `TauCeti.bijective_pow_of_prime_natCard`: in a group of prime order `p`, the powers
  `j ↦ g ^ j.val` (`j : Fin p`) of any non-identity element `g` enumerate the group.
* `Subgroup.eq_top_of_natCard_dvd_lcm_orderOf`, `AddSubgroup.eq_top_of_natCard_dvd_lcm_addOrderOf`:
  in a finite group, a subgroup is the whole group when the `lcm` of the orders of some of its
  elements is divisible by the order of the group.
* `Subgroup.liftClass`, `AddSubgroup.liftClass`: the power `g ^ d` of `g` lying in a normal
  subgroup `K`, where `d` is the order of `g` in `G ⧸ K`; it is the least positive such power when
  `d` is positive, and `1` when the image of `g` has infinite order.
* `TauCeti.natCast_natCard_sub_one_eq_neg_one`: in a finite additive group with one of
  cardinality `q`, the cast of `q - 1` is `-1`, a companion of Mathlib's `Nat.cast_card_eq_zero`.
* `TauCeti.pow_pow_totient_eq_self`: `x ^ q ^ φ(n) = x` whenever `x ^ n = 1` and `q` is prime to
  `n`.
* `TauCeti.exists_pow_pow_eq_of_coprime`, and its additive counterpart: an element `x` with
  `x ^ k = 1` is an `r`-th power of a power of `x` when `r` is coprime to `k`.
* `TauCeti.exists_le_forall_pow_prime_pow_eq_self_of_coprime`: in a finite group, some power
  `p ^ N`, with `N` as large as we like, fixes every element of order prime to `p`.
* `TauCeti.pow_pow_div_gcd_eq_one`: `(x ^ d) ^ (n / gcd(n, d)) = 1` whenever `x ^ n = 1`, and its
  additive counterpart.
* `TauCeti.eq_one_of_pow_ordCompl_eq_one`, `TauCeti.eq_of_pow_ordCompl_eq`: an element `x` with
  `x ^ n = 1` is determined by its powers `x ^ ordCompl[ℓ] n` at the primes `ℓ ∣ n`.
* `TauCeti.isSquare_of_odd_orderOf`, `TauCeti.even_orderOf_of_not_isSquare`, and their additive
  counterparts: an element of odd order is a square, so a non-square has even order.
* `TauCeti.exists_forall_pow_ne_of_not_isOfFinOrder`, and its additive counterpart: an element `H`
  of infinite order has `H ^ k ≠ a` for all large `k`.
* `TauCeti.zpow_injOn_Ico_orderOf`, and its additive counterpart: integer exponents in
  `[0, orderOf x)` give distinct powers of `x`, the integer-exponent form of Mathlib's
  `pow_injOn_Iio_orderOf`.
* `TauCeti.zpow_eq_zpow_iff_of_natAbs_sub_lt_orderOf`, and its additive counterpart: integer
  powers whose exponents differ by less than `orderOf x` agree only when the exponents do.
* `TauCeti.mul_pow_eq_of_sq_eq_one`: in a commutative monoid, exponents of elements squaring to
  `1` only matter modulo `2`.
* `TauCeti.coprime_orderOf_of_mul_mul_inv_eq_pow`,
  `TauCeti.mem_normalizer_zpowers_of_mul_mul_inv_eq_pow`: if `s * t * s⁻¹ = t ^ q` with `t` of
  finite order, then `q` is prime to the order of `t` and `s` normalizes `⟨t⟩`.
* `TauCeti.sq_conj_ne_inv`: if `s * t * s⁻¹ ∈ ⟨t⟩` and `4` divides the order of `t`, then
  conjugation by `s ^ 2` does not invert `t`.
* `TauCeti.lcm_erase_orderOf_eq_of_prod_eq_one`, `TauCeti.lcm_erase_addOrderOf_eq_of_sum_eq_zero`:
  if a finite family in a commutative monoid has product `1`, then leaving out one member does
  not change the `lcm` of the orders.
-/

public section

/-- A homomorphism into a commutative monoid has finite order exactly when all its values have
a common positive exponent equal to one. -/
theorem MonoidHom.isOfFinOrder_iff_exists_pow_apply_eq_one
    {A B : Type*} [MulOneClass A] [CommMonoid B] (f : A →* B) :
    IsOfFinOrder f ↔ ∃ n, 0 < n ∧ ∀ x, f x ^ n = 1 := by
  simp only [isOfFinOrder_iff_pow_eq_one, DFunLike.ext_iff, pow_apply,
    one_apply]

/-- Every value of a homomorphism from a group to a monoid has finite order if the homomorphism
has finite range. -/
@[to_additive /-- Every value of a homomorphism from an additive group to an additive monoid has
finite additive order if the homomorphism has finite range. -/]
theorem MonoidHom.isOfFinOrder_of_finite_range {G M : Type*} [Group G] [Monoid M] (f : G →* M)
    (h : (Set.range f).Finite) (g : G) : IsOfFinOrder (f g) := by
  obtain ⟨m, n, hmn, hf⟩ :=
    h.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ ↦ f (g ^ n)) fun n ↦ Set.mem_range_self _
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  rw [← map_pow, pow_sub g hmn.le, map_mul, ← hf, ← map_mul, mul_inv_cancel, map_one]

/-- The order of every value of a homomorphism of groups with finite range is positive. -/
@[to_additive /-- The additive order of every value of a homomorphism of additive groups with finite
range is positive. -/]
theorem MonoidHom.orderOf_apply_pos_of_finite_range {G H : Type*} [Group G] [Group H] (f : G →* H)
    [Finite f.range] (g : G) : 0 < orderOf (f g) :=
  (f.isOfFinOrder_of_finite_range (f.coe_range ▸ Set.toFinite _) g).orderOf_pos

/-- Raising a homomorphism from a group into a commutative monoid to `Nat.card G` yields the
trivial homomorphism. -/
@[to_additive
/-- Multiplying a homomorphism from an additive group into a commutative additive monoid by
`Nat.card G` yields the zero homomorphism. -/]
theorem MonoidHom.pow_natCard_eq_one {G M : Type*} [Group G] [CommMonoid M] (f : G →* M) :
    f ^ Nat.card G = 1 := by
  ext g
  rw [pow_apply, one_apply, ← map_pow, pow_card_eq_one', map_one]

/-- If `n` is coprime to the order of a group `G`, then the trivial homomorphism is the only one
from `G` to a monoid in which every element has `n`-th power `1`. For an infinite group
`Nat.card G = 0`, so the hypothesis forces `n = 1`. -/
@[to_additive
/-- If `n` is coprime to the order of an additive group `G`, then the zero homomorphism is the only
one from `G` to an additive monoid in which every element is annihilated by `n`. For an infinite
group `Nat.card G = 0`, so the hypothesis forces `n = 1`. -/]
theorem Nat.Coprime.subsingleton_monoidHom {G H : Type*} [Group G] [Monoid H] {n : ℕ}
    (hn : n.Coprime (Nat.card G)) (hH : ∀ h : H, h ^ n = 1) : Subsingleton (G →* H) := by
  refine subsingleton_of_forall_eq 1 fun φ ↦ MonoidHom.ext fun g ↦ ?_
  rw [one_apply]
  exact (pow_eq_one_iff_of_coprime hn).1 ⟨hH _, by rw [← map_pow, pow_card_eq_one', map_one]⟩

namespace SemiconjBy

/-- **Order invariance under semiconjugacy by a regular element.** If a left- and
right-cancellative element `a` of a monoid satisfies `a * x = y * a`, then `x` and `y` have the
same multiplicative order. This generalizes `SemiconjBy.orderOf_eq` from groups to monoids. -/
@[to_additive
/-- **Additive order invariance under semiconjugacy by a regular element.** If a left- and
right-cancellative element `a` of an additive monoid satisfies `a + x = y + a`, then `x` and `y`
have the same additive order. This generalizes `AddSemiconjBy.addOrderOf_eq` from additive groups
to additive monoids. -/]
theorem orderOf_eq_of_isRegular {M : Type*} [Monoid M] {a x y : M}
    (ha : IsRegular a) (h : SemiconjBy a x y) : orderOf x = orderOf y := by
  refine orderOf_eq_orderOf_iff.mpr fun k => ⟨fun hx => ?_, fun hy => ?_⟩
  · exact ha.right (by simpa [hx] using (h.pow_right k).eq.symm)
  · exact ha.left (by simpa [hy] using (h.pow_right k).eq)

end SemiconjBy

/-- If the order of `x` divides a power of a prime `p`, and `x ^ (p ^ k) ≠ 1`, then
`p ^ (k + 1)` divides the order of `x`. -/
theorem Nat.Prime.pow_succ_dvd_orderOf_of_pow_ne_one {M : Type*} [Monoid M] {p n k : ℕ}
    (hp : p.Prime) {x : M} (horder : orderOf x ∣ p ^ n) (hne : x ^ (p ^ k) ≠ 1) :
    p ^ (k + 1) ∣ orderOf x := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp horder
  rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one, hj, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hne
  rw [hj]
  exact pow_dvd_pow p (by omega)

/-- A divisor of the order of `g` still divides the order of `g ^ k` if it is coprime to `k`. -/
@[to_additive /-- A divisor of the additive order of `g` still divides the order of `k • g` if
it is coprime to `k`. -/]
theorem Nat.Coprime.dvd_orderOf_pow {G : Type*} [Monoid G] {g : G} {f k : ℕ}
    (hk : f.Coprime k) (hf : f ∣ orderOf g) : f ∣ orderOf (g ^ k) := by
  have h : orderOf g ∣ k * orderOf (g ^ k) :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one])
  exact hk.dvd_of_dvd_mul_left (hf.trans h)

namespace IsOfFinOrder

variable {G : Type*} [Monoid G]

/-- **When a number divides the order of a power.** Let `g` have finite order and let `f` divide
that order. Then `f` divides the order of `g ^ k` exactly when, for every prime `p` of `f`, the
exponent `k` is not divisible by `p ^ (v_p (orderOf g) - v_p f + 1)`.

The exponent is the room `orderOf g` leaves at `p` after `f` has taken `v_p f`, plus one: the
order of `g ^ k` is `orderOf g / gcd (orderOf g) k`, so `k` may absorb at most
`v_p (orderOf g) - v_p f` powers of `p`; the first forbidden exponent is that room plus one. -/
@[to_additive
/-- **When a number divides the additive order of a multiple.** Let `g` have finite additive order
and let `f` divide that order. Then `f` divides the additive order of `k • g` exactly when, for
every prime `p` of `f`, the exponent `k` is not divisible by
`p ^ (v_p (addOrderOf g) - v_p f + 1)`. -/]
theorem dvd_orderOf_pow_iff {g : G} (hg : IsOfFinOrder g) {f : ℕ}
    (hf : f ∣ orderOf g) (k : ℕ) :
    f ∣ orderOf (g ^ k) ↔
      ∀ p ∈ f.primeFactors, ¬p ^ ((orderOf g).factorization p - f.factorization p + 1) ∣ k := by
  have h0 : orderOf g ≠ 0 := hg.orderOf_pos.ne'
  rw [hg.orderOf_pow, Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ k), mul_comm,
    Nat.mul_dvd_iff_forall_not_pow_dvd h0 hf (Nat.gcd_dvd_left _ k)]
  refine forall₂_congr fun p hp => not_congr ?_
  rw [Nat.dvd_gcd_iff, and_iff_right <| Nat.pow_factorization_sub_factorization_add_one_dvd hp <|
    (Nat.dvd_of_mem_primeFactors hp).trans hf]

end IsOfFinOrder

/-- Conjugate elements of a monoid have the same order. -/
@[to_additive /-- Additively conjugate elements of an additive monoid have the same additive
order. -/]
theorem IsConj.orderOf_eq {G : Type*} [Monoid G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b :=
  orderOf_eq_orderOf_iff.2 fun n ↦ by
    rw [← isConj_one_right, ← isConj_one_right (a := b ^ n)]
    exact ⟨fun h' ↦ h'.trans (h.pow n), fun h' ↦ h'.trans (h.pow n).symm⟩

/-- **Commuting factorisations with coprime exponents are unique.** If `a * u = b * v`, where
`a` commutes with `u` and `b` with `v`, both `a` and `b` are killed by the `m`-th power map, both
`u` and `v` by the `n`-th, and `m` is prime to `n`, then `a = b`. For `k ≡ 1 [MOD m]` and
`k ≡ 0 [MOD n]`, both `a` and `b` are the `k`-th power of the common product. -/
theorem Commute.eq_of_mul_eq_mul_of_coprime {M : Type*} [Monoid M] {a u b v : M} {m n : ℕ}
    (hau : Commute a u) (hbv : Commute b v) (hmn : m.Coprime n) (ha : a ^ m = 1)
    (hb : b ^ m = 1) (hu : u ^ n = 1) (hv : v ^ n = 1) (h : a * u = b * v) : a = b := by
  obtain ⟨k, hk1, hk0⟩ := Nat.chineseRemainder hmn 1 0
  have key {x y : M} (hxy : Commute x y) (hx : x ^ m = 1) (hy : y ^ n = 1) : (x * y) ^ k = x := by
    rw [hxy.mul_pow, pow_eq_pow_of_modEq hk1 hx, pow_eq_pow_of_modEq hk0 hy, pow_one, pow_zero,
      mul_one]
  rw [← key hau ha hu, h, key hbv hb hv]

/-- An integer exponent coprime to the order of `x` preserves it. This is Mathlib's
`Nat.Coprime.orderOf_pow` for integer exponents. -/
@[to_additive /-- An integer coefficient coprime to the additive order of `x` preserves it. This
is Mathlib's `Nat.Coprime.addOrderOf_nsmul` for integer coefficients. -/]
theorem IsCoprime.orderOf_zpow {G : Type*} [Group G] {x : G} {u : ℤ}
    (h : IsCoprime u (orderOf x)) : orderOf (x ^ u) = orderOf x := by
  rw [← orderOf_pow_natAbs]
  exact Nat.Coprime.orderOf_pow (Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.mp h))

/-- Raising to an integer power coprime to `N` is injective on the elements whose order divides
`N`. -/
@[to_additive /-- Scaling by an integer coprime to `N` is injective on the elements whose additive
order divides `N`. -/]
theorem IsCoprime.injOn_zpow_of_orderOf_dvd {G : Type*} [Group G] {u : ℤ} {N : ℕ}
    (hu : IsCoprime u N) : Set.InjOn (· ^ u) {x : G | orderOf x ∣ N} := fun x hx y hy h ↦
  hu.eq_of_zpow_eq_zpow h <| by
    rw [zpow_natCast, zpow_natCast, orderOf_dvd_iff_pow_eq_one.mp hx,
      orderOf_dvd_iff_pow_eq_one.mp hy]

/-- The order of the image of `g` in `G ⧸ K` divides `n` exactly when `g ^ n` lies in `K`. -/
@[to_additive
/-- The additive order of the image of `g` in `G ⧸ K` divides `n` exactly when `n • g` lies in
`K`. -/]
theorem QuotientGroup.orderOf_mk_dvd_iff_pow_mem {G : Type*} [Group G] (K : Subgroup G)
    [K.Normal] (g : G) (n : ℕ) : orderOf (g : G ⧸ K) ∣ n ↔ g ^ n ∈ K := by
  rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- A normal subgroup `K` contains `g` as soon as it contains a power `g ^ n` whose exponent is
coprime to the index of `K`. -/
@[to_additive
/-- A normal additive subgroup `K` contains `g` as soon as it contains a multiple `n • g` whose
coefficient is coprime to the index of `K`. -/]
theorem Subgroup.mem_of_pow_mem_of_coprime_index {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {n : ℕ} (hn : K.index.Coprime n) {g : G} (hg : g ^ n ∈ K) : g ∈ K := by
  have horder : orderOf (g : G ⧸ K) = 1 :=
    Nat.eq_one_of_dvd_coprimes hn (K.index_eq_card ▸ _root_.orderOf_dvd_natCard _)
      ((QuotientGroup.orderOf_mk_dvd_iff_pow_mem K g n).mpr hg)
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp horder)

/-- An element of a subgroup whose underlying element is conjugate to `g` has the order of `g`. -/
@[to_additive /-- An element of an additive subgroup whose underlying element is additively
conjugate to `g` has the additive order of `g`. -/]
theorem Subgroup.orderOf_eq_of_coe_eq_conj {G : Type*} [Group G] {K : Subgroup G} {s : K}
    {x g : G} (hs : (s : G) = x * g * x⁻¹) : orderOf s = orderOf g := by
  rw [← Subgroup.orderOf_coe, hs]
  exact ((SemiconjBy.conj_mk x g).orderOf_eq x).symm

/-- In a finite group, a subgroup that contains elements `g j` (`j ∈ s`) whose orders have an
`lcm` divisible by the order of the group is the whole group. -/
@[to_additive /-- In a finite additive group, an additive subgroup that contains elements `g j`
(`j ∈ s`) whose additive orders have an `lcm` divisible by the order of the group is the whole
group. -/]
theorem Subgroup.eq_top_of_natCard_dvd_lcm_orderOf {G ι : Type*} [Group G] [Finite G]
    (H : Subgroup G) {s : Finset ι} {g : ι → G} (hg : ∀ j ∈ s, g j ∈ H)
    (hG : Nat.card G ∣ s.lcm fun j => orderOf (g j)) : H = ⊤ :=
  H.eq_top_of_card_eq (Nat.dvd_antisymm H.card_subgroup_dvd_card
    (hG.trans (Finset.lcm_dvd fun j hj => H.orderOf_dvd_natCard (hg j hj))))

namespace Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

/-- The power `g ^ d` of `g` lying in `K`, where `d` is the order of `g` in `G ⧸ K`. When the
image of `g` in `G ⧸ K` has finite order, this is the least positive power of `g` lying in `K`,
and, when `G` is commutative, for an orbit of class `g` it is the class of each of its primitive
lifts to the covering with deck group `G ⧸ K`. For noncommutative `G`, those lifts can instead have
classes conjugate to it by elements of `G`. When the image has infinite order, `d = 0` and this is
`1`. -/
@[to_additive
/-- The multiple `d • g` of `g` lying in `K`, where `d` is the additive order of `g` in `G ⧸ K`.
When the image of `g` in `G ⧸ K` has finite order, this is the least positive multiple of `g`
lying in `K`, and, when `G` is commutative, for an orbit of class `g` it is the class of each of
its primitive lifts to the covering with deck group `G ⧸ K`. For noncommutative `G`, those lifts can
instead have classes conjugate to it by elements of `G`. When the image has infinite order, `d = 0`
and this is `0`. -/]
noncomputable def liftClass (g : G) : K :=
  ⟨g ^ orderOf (g : G ⧸ K), (QuotientGroup.orderOf_mk_dvd_iff_pow_mem K _ _).1 dvd_rfl⟩

/-- The lift class of `g` is `g ^ d`, where `d` is the order of `g` in `G ⧸ K`. -/
@[to_additive (attr := simp)
/-- The lift class of `g` is `d • g`, where `d` is the order of `g` in `G ⧸ K`. -/]
theorem coe_liftClass (g : G) : (K.liftClass g : G) = g ^ orderOf (g : G ⧸ K) :=
  (rfl)

/-- The `n`-th power of the lift class of `g` is `g ^ (d * n)`, where `d` is the order of `g` in
`G ⧸ K`. -/
@[to_additive
/-- The `n`-th iterate of the lift class of `g` is the `(d * n)`-th iterate of `g`, where `d` is
the order of `g` in `G ⧸ K`. -/]
theorem coe_pow_liftClass (g : G) (n : ℕ) :
    ((K.liftClass g ^ n : K) : G) = g ^ (orderOf (g : G ⧸ K) * n) := by
  simp [pow_mul]

end Subgroup

namespace TauCeti

/-- The inverse of a power with exponent at most the order of the element is the power with
the complementary exponent. -/
theorem inv_pow_eq_pow_orderOf_sub {G : Type*} [Group G] (g : G) {m : ℕ} (hm : m ≤ orderOf g) :
    (g ^ m)⁻¹ = g ^ (orderOf g - m) := by
  rw [pow_sub g hm, pow_orderOf_eq_one, one_mul]

/-- In a finite additive group with one of cardinality `q`, the cast of `q - 1` is `-1`. -/
theorem natCast_natCard_sub_one_eq_neg_one (R : Type*) [AddGroupWithOne R] [Finite R] :
    ((Nat.card R - 1 : ℕ) : R) = -1 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have := Fintype.ofFinite R
  rw [Nat.cast_sub Finite.one_lt_card.le, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero,
    Nat.cast_one, zero_sub]

/-- The cardinality minus one of a finite additive group with one is coprime to its
characteristic. -/
theorem natCard_sub_one_coprime_char (R : Type*) [AddGroupWithOne R] [Finite R]
    (p : ℕ) [CharP R p] : (Nat.card R - 1).Coprime p := by
  let := Fintype.ofFinite R
  have hdvd : p ∣ Nat.card R := (CharP.cast_eq_zero_iff R p _).1 (by
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero])
  have hcard : 1 ≤ Nat.card R := Nat.card_pos
  exact ((Nat.coprime_self_sub_left hcard).2 (Nat.coprime_one_left _)).coprime_dvd_right hdvd

/-- **Euler's theorem on an `n`-th root of unity**: if `x ^ n = 1` in a monoid and `q` is prime to
`n`, then `x ^ q ^ φ(n) = x`, since `q ^ φ(n) ≡ 1 [MOD n]`. -/
theorem pow_pow_totient_eq_self {M : Type*} [Monoid M] {q n : ℕ} (hq : q.Coprime n) {x : M}
    (hx : x ^ n = 1) : x ^ q ^ n.totient = x := by
  rw [pow_eq_pow_mod _ hx, Nat.ModEq.pow_totient hq, ← pow_eq_pow_mod _ hx, pow_one]

/-- An element `x` of a monoid with `x ^ k = 1` is an `r`-th power of a power of `x` when `r` is
coprime to `k`. -/
@[to_additive /-- An element `x` of an additive monoid with `k • x = 0` is `r` times a multiple of
`x` when `r` is coprime to `k`. -/]
theorem exists_pow_pow_eq_of_coprime {G : Type*} [Monoid G] {x : G} {k r : ℕ}
    (hx : x ^ k = 1) (hrk : r.Coprime k) : ∃ m : ℕ, (x ^ m) ^ r = x := by
  obtain ⟨m, hm⟩ :=
    exists_pow_eq_self_of_coprime (hrk.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx))
  exact ⟨m, (pow_right_comm x m r).trans hm⟩

/-- In a finite group, for every `n` there is `N ≥ n` such that `g ^ (p ^ N) = g` for every
`g` of order coprime to the prime `p`. -/
theorem exists_le_forall_pow_prime_pow_eq_self_of_coprime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ N, n ≤ N ∧ ∀ g : G, (orderOf g).Coprime p → g ^ p ^ N = g := by
  set m := ordCompl[p] (Nat.card G)
  have hm0 : 0 < m := Nat.ordCompl_pos p Nat.card_pos.ne'
  refine ⟨m.totient * n, Nat.le_mul_of_pos_left n (Nat.totient_pos.2 hm0), fun g hg ↦ ?_⟩
  have hdvd : orderOf g ∣ m :=
    (Nat.Coprime.dvd_of_dvd_mul_left
      (hg.pow_right _)
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact orderOf_dvd_natCard _))
  -- Euler's theorem for the exponent `m` of the `p`-regular elements, iterated `n` times.
  have h1 : g ^ p ^ m.totient = g := pow_pow_totient_eq_self
    (Nat.coprime_ordCompl hp Nat.card_pos.ne') (orderOf_dvd_iff_pow_eq_one.1 hdvd)
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]

/-- If `x ^ n = 1` in a monoid, then every power `x ^ d` is killed by the `(n / gcd(n, d))`-th
power map: `(x ^ d) ^ (n / gcd(n, d)) = 1`. In a group of order `N` this applies with `n = N`
(Mathlib's `pow_card_eq_one'`). -/
@[to_additive nsmul_nsmul_div_gcd_eq_zero
/-- If `n • x = 0` in an additive monoid, then every multiple `d • x` is killed by multiplication
by `n / gcd(n, d)`: `(n / gcd(n, d)) • d • x = 0`. -/]
theorem pow_pow_div_gcd_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ} (hx : x ^ n = 1) (d : ℕ) :
    (x ^ d) ^ (n / n.gcd d) = 1 := by
  -- `d * (n / g) = n * (d / g)` with `g = gcd(n, d)` dividing both `n` and `d`.
  rw [← pow_mul, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm d,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), pow_mul, hx, one_pow]

/-- If `x ^ n = 1` with `n ≠ 0`, and `x ^ ordCompl[ℓ] n = 1` for every prime `ℓ ∣ n`, then
`x = 1`. -/
theorem eq_one_of_pow_ordCompl_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → x ^ ordCompl[ℓ] n = 1) : x = 1 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 hne)
  have hℓn : ℓ ∣ n := hdvd.trans (orderOf_dvd_of_pow_eq_one hx)
  exact hℓ.one_lt.ne' <| Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hℓ hn)
    (hdvd.trans (orderOf_dvd_of_pow_eq_one (h ℓ hℓ hℓn)))

/-- Two `n`-th roots of unity in a commutative monoid, `n ≠ 0`, are equal as soon as their powers
`x ^ ordCompl[ℓ] n` agree at every prime `ℓ ∣ n`. -/
theorem eq_of_pow_ordCompl_eq {M : Type*} [CommMonoid M] {x y : M} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → x ^ ordCompl[ℓ] n = y ^ ordCompl[ℓ] n) : x = y := by
  -- Both are units, so they can be compared in the commutative group `Mˣ`.
  lift x to Mˣ using IsUnit.of_pow_eq_one hx hn
  lift y to Mˣ using IsUnit.of_pow_eq_one hy hn
  simp only [← Units.val_pow_eq_pow_val, Units.val_eq_one, Units.val_inj] at hx hy h ⊢
  exact div_eq_one.1 <| eq_one_of_pow_ordCompl_eq_one hn (by rw [div_pow, hx, hy, div_one])
    fun ℓ hℓ hℓn ↦ by rw [div_pow, h ℓ hℓ hℓn, div_self']

/-- **Only parities matter for `2`-torsion exponents.** In a commutative monoid whose elements
`u, v, w, z` square to `1`, an identity between products of their powers holds as soon as the
exponents agree modulo `2`: here `S * (u * v) ^ A * (w * z) ^ B * w ^ C * u ^ D` regroups as
`S * z * (v * w) ^ E * u ^ F`. This is the sign bookkeeping behind induction steps on products
of quaternion symbols with binomial exponents. -/
theorem mul_pow_eq_of_sq_eq_one {G : Type*} [CommMonoid G] {S u v w z : G}
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (hw : w ^ 2 = 1) (hz : z ^ 2 = 1) {A B C D E F : ℕ}
    (hF : F ≡ A + D [MOD 2]) (hE : E ≡ A [MOD 2]) (hBC : E ≡ B + C [MOD 2]) (hB : 1 ≡ B [MOD 2]) :
    S * (u * v) ^ A * (w * z) ^ B * w ^ C * u ^ D = S * z * (v * w) ^ E * u ^ F := by
  conv_rhs => rw [pow_eq_pow_of_modEq hF hu, mul_pow, pow_eq_pow_of_modEq hE hv,
    pow_eq_pow_of_modEq hBC hw, ← pow_one z, pow_eq_pow_of_modEq hB hz]
  simp only [mul_pow, pow_add]
  ac_rfl

/-- **An element of odd order is a square.** If `x ^ (2 * r + 1) = 1`, then
`x = (x ^ (r + 1)) ^ 2`. -/
@[to_additive /-- An element of odd additive order is even: if `(2 * r + 1) • x = 0`, then
`x = (r + 1) • x + (r + 1) • x`. -/]
theorem isSquare_of_odd_orderOf {M : Type*} [Monoid M] {x : M} (hx : Odd (orderOf x)) :
    IsSquare x := by
  obtain ⟨m, hm⟩ := exists_pow_eq_pow_two_mul (pow_orderOf_eq_one x) hx 1
  rw [pow_one, pow_mul', sq] at hm
  exact ⟨x ^ m, hm⟩

/-- **A non-square has even order.** The order is `0`, which is even, when the element has
infinite order. -/
@[to_additive /-- An element that is not even has even additive order. -/]
theorem even_orderOf_of_not_isSquare {M : Type*} [Monoid M] {x : M} (hx : ¬IsSquare x) :
    Even (orderOf x) :=
  Nat.not_odd_iff_even.1 fun h ↦ hx (isSquare_of_odd_orderOf h)

/-- An element of infinite order has `H ^ k ≠ a` for all large `k`: the equation `H ^ k = a` holds
for at most one `k`. -/
@[to_additive]
theorem exists_forall_pow_ne_of_not_isOfFinOrder {G : Type*} [LeftCancelMonoid G] {H : G}
    (hH : ¬IsOfFinOrder H) (a : G) :
    ∃ N : ℕ, ∀ k, N ≤ k → H ^ k ≠ a := by
  exact Filter.eventually_atTop.1 (Nat.cofinite_eq_atTop ▸
    (injective_pow_iff_not_isOfFinOrder.2 hH).tendsto_cofinite.eventually
      (Filter.eventually_cofinite_ne a))

/-- Two integer powers of `x` whose exponents differ by less than `orderOf x` agree exactly when
the exponents agree. -/
@[to_additive /-- Two integer multiples of `x` whose coefficients differ by less than
`addOrderOf x` agree exactly when the coefficients agree. -/]
theorem zpow_eq_zpow_iff_of_natAbs_sub_lt_orderOf {G : Type*} [Group G] {x : G} {i j : ℤ}
    (h : (j - i).natAbs < orderOf x) : x ^ i = x ^ j ↔ i = j := by
  refine ⟨fun heq ↦ ?_, congrArg _⟩
  -- `orderOf x` divides `j - i`, which is shorter than `orderOf x`
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (zpow_eq_zpow_iff_modEq.mp heq).dvd
    (by rw [Int.abs_eq_natAbs]; omega))).symm

/-- Integer exponents in `[0, orderOf x)` give distinct powers of `x`. This is Mathlib's
`pow_injOn_Iio_orderOf` for integer exponents. -/
@[to_additive /-- Integer coefficients in `[0, addOrderOf x)` give distinct multiples of `x`.
This is Mathlib's `nsmul_injOn_Iio_addOrderOf` for integer coefficients. -/]
theorem zpow_injOn_Ico_orderOf {G : Type*} [Group G] (x : G) :
    (Set.Ico 0 (orderOf x : ℤ)).InjOn (x ^ ·) := by
  intro s hs t ht heq
  rw [Set.mem_Ico] at hs ht
  exact (zpow_eq_zpow_iff_of_natAbs_sub_lt_orderOf (by omega)).mp heq

section Conj

variable {G : Type*} [Group G] {s t : G} {q : ℕ}

/-- **A conjugate power is a coprime power.** If conjugation by `s` sends an element `t` of finite
order to `t ^ q`, then `q` is prime to the order of `t`: conjugation preserves orders,
and the order of `t ^ q` is `orderOf t / gcd (orderOf t) q`. -/
theorem coprime_orderOf_of_mul_mul_inv_eq_pow (ht : IsOfFinOrder t)
    (h : s * t * s⁻¹ = t ^ q) : q.Coprime (orderOf t) := by
  have hord : orderOf (t ^ q) = orderOf t := by
    rw [← h, ← MulAut.conj_apply]
    exact orderOf_injective (MulAut.conj s).toMonoidHom (MulAut.conj s).injective t
  rw [ht.orderOf_pow, Nat.div_eq_self] at hord
  exact Nat.coprime_comm.1 (hord.resolve_left ht.orderOf_pos.ne')

/-- **A conjugate power normalizes the cyclic subgroup.** If conjugation by `s` sends an element
`t` of finite order to `t ^ q`, then `s` normalizes the cyclic subgroup generated by
`t`. Since `q` is prime to the order of `t`, conjugation by `s⁻¹` is a power map on it as well. -/
theorem mem_normalizer_zpowers_of_mul_mul_inv_eq_pow (ht : IsOfFinOrder t)
    (h : s * t * s⁻¹ = t ^ q) : s ∈ Subgroup.normalizer (Subgroup.zpowers t : Set G) := by
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (coprime_orderOf_of_mul_mul_inv_eq_pow ht h)
  -- Conjugation by `s⁻¹` sends `t = (t ^ q) ^ k = (s * t * s⁻¹) ^ k` to `t ^ k`.
  have hinv : s⁻¹ * t * s = t ^ k := by
    conv_lhs => rw [← hk, ← h, conj_pow]
    group
  refine Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact Subgroup.mem_zpowers_iff.2 ⟨q * n, by rw [← conj_zpow, h, zpow_mul, zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine Subgroup.mem_zpowers_iff.2 ⟨k * n, ?_⟩
    have hx' : x = s⁻¹ * t ^ n * s⁻¹⁻¹ := by rw [hn]; group
    rw [hx', ← conj_zpow, inv_inv, hinv, zpow_mul, zpow_natCast]

/-- **The square of a normalizing element does not invert.** If `s * t * s⁻¹` lies in `⟨t⟩`, for
example because `s` normalizes `⟨t⟩`, and the order of `t` is divisible by `4`, then conjugation by
`s ^ 2` does not invert `t`. The order `0` of an element of infinite order is allowed. -/
theorem sq_conj_ne_inv (ht : 4 ∣ orderOf t) (h : s * t * s⁻¹ ∈ Subgroup.zpowers t) :
    s ^ 2 * t * (s ^ 2)⁻¹ ≠ t⁻¹ := fun hinv ↦ by
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp h
  -- If `s * t * s⁻¹ = t ^ e` and `s ^ 2` inverts `t`, then `-1` is the square of `e` modulo `4`.
  have h1 : t ^ (e * e) = t ^ (-1 : ℤ) := by
    rw [zpow_mul, he, conj_zpow, he, zpow_neg_one, ← hinv]
    simp only [sq, mul_inv_rev, mul_assoc]
  have h2 := (zpow_eq_zpow_iff_modEq.mp h1).of_dvd (Int.natCast_dvd_natCast.mpr ht)
  rw [Int.ModEq, ← sq, Nat.cast_ofNat, Int.sq_emod_four] at h2
  omega

end Conj

/-- A group generated as a monoid by one element `σ` is finite: `σ⁻¹` is a power of `σ`. -/
theorem finite_of_powers_eq_top {G : Type*} [Group G] {σ : G} (hσ : Submonoid.powers σ = ⊤) :
    Finite G := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff σ⁻¹ σ).mp (hσ ▸ Submonoid.mem_top _)
  have : Finite (Submonoid.powers σ) := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n + 1, n.succ_pos, by rw [pow_succ, hn, inv_mul_cancel]⟩).finite_powers
  exact .of_surjective Subtype.val fun g ↦ ⟨⟨g, hσ ▸ Submonoid.mem_top g⟩, rfl⟩

/-- In a group of prime order `p`, the powers `g ^ j` for `j : Fin p` of any non-identity element
`g` enumerate the group. -/
theorem bijective_pow_of_prime_natCard {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) {g : G} (hg : g ≠ 1) :
    Function.Bijective (fun j : Fin p ↦ g ^ j.val) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let : Fintype G := Fintype.ofFinite G
  have hord : orderOf g = p :=
    (hp.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard g)).resolve_left
      (fun h ↦ hg (orderOf_eq_one_iff.mp h))
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b hab ↦ Fin.ext (pow_injOn_Iio_orderOf (hord ▸ a.isLt) (hord ▸ b.isLt) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]

open Finset in
/-- If a finite family in a commutative monoid has product `1`, then the `lcm` of the orders of
all but one of its members is the `lcm` of all the orders. -/
@[to_additive /-- If a finite family in an additive commutative monoid sums to `0`, then the `lcm`
of the additive orders of all but one of its members is the `lcm` of all the additive orders. -/]
theorem lcm_erase_orderOf_eq_of_prod_eq_one {G ι : Type*} [CommMonoid G] [DecidableEq ι]
    {s : Finset ι} {x : ι → G} (hx : ∏ j ∈ s, x j = 1) (k : ι) :
    (s.erase k).lcm (fun j => orderOf (x j)) = s.lcm fun j => orderOf (x j) := by
  by_cases hks : k ∈ s
  swap
  · rw [erase_eq_of_notMem hks]
  set L := (s.erase k).lcm fun j => orderOf (x j)
  have hL : ∀ j ∈ s.erase k, x j ^ L = 1 := fun j hj =>
    orderOf_dvd_iff_pow_eq_one.1 (dvd_lcm hj)
  have hk : x k ^ L = 1 := by
    rw [← mul_prod_erase _ _ hks] at hx
    have := congrArg (· ^ L) hx
    simpa only [mul_pow, ← prod_pow, prod_eq_one hL, mul_one, one_pow] using this
  refine Nat.dvd_antisymm (lcm_mono (erase_subset k s)) (Finset.lcm_dvd fun j hj => ?_)
  by_cases hjk : j = k
  · exact hjk ▸ orderOf_dvd_of_pow_eq_one hk
  · exact dvd_lcm (mem_erase.2 ⟨hjk, hj⟩)

end TauCeti
