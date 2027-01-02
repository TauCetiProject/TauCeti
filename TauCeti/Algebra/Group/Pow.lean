/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Directed
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Group
import TauCeti.Data.Nat.Carry
import TauCeti.Data.Nat.Periodic.Basic

/-!
# Powers in monoids and groups

## Main results

* `TauCeti.pow_eq_pow_of_modEq_of_pow_add_eq` and
  `TauCeti.nsmul_eq_nsmul_of_modEq_of_add_nsmul_eq`: if `a ^ (i + q) = a ^ i`, then `a ^ m = a ^ n`
  whenever `m, n ≥ i` and `m ≡ n [MOD q]`.
* `TauCeti.pow_eq_pow_of_pow_succ_eq_pow`: if `a ^ (n + 1) = a ^ n` then `a ^ k = a ^ n` for all
  `k ≥ n`.
* `TauCeti.pow_pow_eq_self_of_pow_sq_eq_self`: if `a ^ (q ^ 2) = a` then `(a ^ q) ^ q = a`.
* `TauCeti.pow_pow_eq_self`: if `a ^ q = a`, then `a ^ q ^ k = a` for every `k : ℕ`.
* `TauCeti.apply_sub_mul_eq_pow_of_pow_eq`: if `x i ^ q = x (i - d)` for all `i : ℤ`, then
  `x (i - k * d) = x i ^ q ^ k`.
* `TauCeti.pow_eq_self_of_pow_sub_one_eq_one`: if `n ≠ 0` and `a ^ (n - 1) = 1`, then `a ^ n = a`.
* `TauCeti.pow_eq_one_or_pow_eq_self_of_sq_eq_one`: if `x ^ 2 = 1`, every power of `x` is `1`
  or `x`.
* `TauCeti.pow_eq_self_of_sq_eq_one_of_odd`, `TauCeti.zpow_eq_self_of_sq_eq_one_of_odd`: if
  `x ^ 2 = 1`, every odd power of `x` is `x`.
* `TauCeti.mul_zpow_mul_mul_zpow`: in a commutative group, integer powers of monomials
  `a ^ i * b ^ j` multiply by adding their exponent vectors.
* `TauCeti.conj_zpow_eq_zpow_iff`: in a commutative group, `y * x ^ n * y⁻¹ = x ^ m` if and only if
  `x ^ (m - n) = 1`.
* `TauCeti.zpow_mul_pow_of_conj_eq_zpow`: in a group, if `s * r * s⁻¹ = r ^ k`, then
  `(r ^ i * s) ^ n = r ^ (i * (1 + k + ⋯ + k ^ (n - 1))) * s ^ n`.
* `TauCeti.mul_pow_mul_eq_pow_succ_mul_pow`: in a commutative monoid, a natural power of a product
  times the first factor gives consecutive monomial exponents.
* `TauCeti.pow_mul_pow_eq_pow_of_pow_eq_one`: in a commutative monoid,
  `(ζ ^ j * z) ^ n = z ^ n` when `ζ ^ n = 1`.
* `TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self`: if `a ^ n = a`, then `a ^ (n - 1) = 1`.
* `TauCeti.eq_mul_zpow_sub_iff_mul_zpow_eq`: in a group, `a = b * h ^ (n - m)` if and only if
  `a * h ^ m = b * h ^ n`.
* `TauCeti.zpow_sub_mul_zpow_sub_mul_zpow`: shifting an ordered integer-power product by an
  integer power of the right factor pulls the inverse power of the left factor outside.
* `TauCeti.zpow_eq_zpow_of_modEq` and `TauCeti.zsmul_eq_zsmul_of_modEq`: in a division monoid,
  if `η ^ n = 1` and `l ≡ m [ZMOD n]`, then `η ^ l = η ^ m`.
* `TauCeti.zpow_neg_natCast_mul` and `TauCeti.neg_natCast_mul_zsmul`: in a division monoid,
  `x ^ (-(s * a)) = (x ^ (-a)) ^ s` for `s : ℕ` and `a : ℤ`.
* `TauCeti.pow_mul_mul_pow_mul_eq`: the carry of `Nat.add_eq_mod_add_carry`, read in the
  powers of an `n`-th root of `a`.
* `TauCeti.pow_two_pow_of_odd` and `TauCeti.nsmul_two_nsmul_of_odd`: for odd `n`, raising to the
  power `(n + 1) / 2` inverts squaring on elements killed by `n`.
* `TauCeti.directed_dvd_pow`: the powers of an element form a directed family for divisibility.
* `Function.Surjective.surjective_pow`: a surjective multiplicative map preserves surjectivity of
  the `n`-th power map.
* `Function.Bijective.bijective_pow_iff`: a bijective multiplicative map identifies bijectivity of
  the `n`-th power maps of its source and target.
* `IsUnit.isPeriodicPt_pow_iff`: a unit `x` is periodic of period `k` under `y ↦ y ^ q` (`0 < q`)
  if and only if `x ^ (q ^ k - 1) = 1`.

## Positive powers without identity

Without an identity there is no `x ^ 0`, so Mathlib's natural powers are unavailable; for example
a `NonUnitalRing` has none. `TauCeti.powSucc x n` is the product of `n + 1` copies of `x`, which
needs only a multiplication. In a monoid it is `x ^ (n + 1)` (`TauCeti.powSucc_eq_pow`), and
multiplicative maps preserve it (`TauCeti.map_powSucc`). In a semigroup positive powers add
their numbers of factors (`TauCeti.powSucc_add`).
-/

public section

namespace TauCeti

variable {M : Type*} [Monoid M] {a : M} {q : ℕ}

/-- If `a ^ (i + q) = a ^ i`, then the powers of `a` with exponent at least `i` repeat with
period `q`: two of them with exponents congruent modulo `q` are equal. The case `i = 0` is
Mathlib's `pow_eq_pow_of_modEq`, the case `q = 1` is `pow_eq_pow_of_pow_succ_eq_pow`. -/
@[to_additive nsmul_eq_nsmul_of_modEq_of_add_nsmul_eq
/-- If `(i + q) • a = i • a` in an additive monoid, then the multiples of `a` by numbers at least
`i` repeat with period `q`: two of them with coefficients congruent modulo `q` are equal. -/]
theorem pow_eq_pow_of_modEq_of_pow_add_eq {i m n : ℕ} (h : a ^ (i + q) = a ^ i) (hm : i ≤ m)
    (hn : i ≤ n) (hmn : m ≡ n [MOD q]) : a ^ m = a ^ n := by
  have hper (k : ℕ) (hk : i ≤ k) : a ^ (k + q) = a ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [add_assoc, pow_add, h, ← pow_add]
  have hmod : (m - i) % q = (n - i) % q :=
    Nat.ModEq.add_right_cancel' i (by rwa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn])
  calc a ^ m = a ^ (i + (m - i) % q) := Nat.apply_eq_apply_add_sub_mod (a := (a ^ ·)) hper hm
    _ = a ^ (i + (n - i) % q) := by rw [hmod]
    _ = a ^ n := (Nat.apply_eq_apply_add_sub_mod (a := (a ^ ·)) hper hn).symm

/-- Once the powers of `a` repeat once, they are constant from that point on. -/
theorem pow_eq_pow_of_pow_succ_eq_pow {n : ℕ} (h : a ^ (n + 1) = a ^ n) {k : ℕ} (hk : n ≤ k) :
    a ^ k = a ^ n :=
  pow_eq_pow_of_modEq_of_pow_add_eq h hk le_rfl Nat.modEq_one

/-- If `a ^ (q ^ 2) = a` then `(a ^ q) ^ q = a`. For example, an element of a field with `q ^ 2`
elements is fixed by applying the `q`-power map twice. -/
theorem pow_pow_eq_self_of_pow_sq_eq_self (ha : a ^ q ^ 2 = a) : (a ^ q) ^ q = a := by
  rw [← pow_mul, ← sq q, ha]

/-- If `a ^ q = a`, then `a ^ q ^ k = a` for every `k : ℕ`. -/
theorem pow_pow_eq_self (ha : a ^ q = a) (k : ℕ) : a ^ q ^ k = a := by
  have h := Function.IsFixedPt.iterate (f := (· ^ q)) ha k
  rwa [pow_iterate, Function.IsFixedPt] at h

/-- Going back by `k` steps of length `d` in a sequence with `x i ^ q = x (i - d)` raises the term
to the power `q ^ k`. The integer `d` may be negative. -/
theorem apply_sub_mul_eq_pow_of_pow_eq {x : ℤ → M} {d : ℤ} (hx : ∀ i, x i ^ q = x (i - d)) (i : ℤ)
    (k : ℕ) : x (i - k * d) = x i ^ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_one_mul, ← sub_sub, ← hx, ih, ← pow_mul, ← pow_succ]

/-- If `n ≠ 0` and `a ^ (n - 1) = 1`, then `a ^ n = a`. -/
theorem pow_eq_self_of_pow_sub_one_eq_one {n : ℕ} (hn : n ≠ 0) (ha : a ^ (n - 1) = 1) :
    a ^ n = a := by
  rw [← pow_sub_one_mul hn, ha, one_mul]

/-- If `x ^ 2 = 1`, every power of `x` is `1` or `x`: the power is determined by the parity of
the exponent. This is the monoid form, for natural exponents, of the group statement
`Subgroup.mem_zpowers_iff_of_sq_eq_one`. -/
theorem pow_eq_one_or_pow_eq_self_of_sq_eq_one {x : M} (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ n = 1 ∨ x ^ n = x := by
  rw [pow_eq_pow_mod n hx]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- If `x ^ 2 = 1`, every odd power of `x` is `x`. -/
theorem pow_eq_self_of_sq_eq_one_of_odd {x : M} (hx : x ^ 2 = 1) {n : ℕ} (hn : Odd n) :
    x ^ n = x := by
  rw [pow_eq_pow_mod n hx, Nat.odd_iff.mp hn, pow_one]

/-- In a group, if `x ^ 2 = 1`, every odd integer power of `x` is `x`. -/
@[to_additive zsmul_eq_self_of_two_nsmul_eq_zero_of_odd
/-- In an additive group, if `2 • x = 0`, every odd integer multiple of `x` is `x`. -/]
theorem zpow_eq_self_of_sq_eq_one_of_odd {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) {n : ℤ}
    (hn : Odd n) : x ^ n = x := by
  obtain ⟨m, rfl⟩ := hn
  rw [zpow_add_one, zpow_mul, zpow_ofNat, hx, one_zpow, one_mul]

/-- In a commutative group, `(a ^ i * b ^ j) ^ k * (a ^ i' * b ^ j') ^ k'` is the monomial with
exponents `(i * k + i' * k', j * k + j' * k')`: the integer matrix with columns `(i, j)` and
`(i', j')` acts on the exponent vector `(k, k')`. -/
theorem mul_zpow_mul_mul_zpow {G : Type*} [CommGroup G] (a b : G) (i j k i' j' k' : ℤ) :
    (a ^ i * b ^ j) ^ k * (a ^ i' * b ^ j') ^ k' =
      a ^ (i * k + i' * k') * b ^ (j * k + j' * k') := by
  simp only [mul_zpow, ← zpow_mul, zpow_add]
  ac_rfl

/-- A natural power of a product gives consecutive monomial exponents after multiplication by
the first factor. -/
theorem mul_pow_mul_eq_pow_succ_mul_pow {M : Type*} [CommMonoid M] (a b : M) (n : ℕ) :
    (a * b) ^ n * a = a ^ (n + 1) * b ^ n := by
  simp only [mul_pow, pow_succ]
  ac_rfl

/-- Multiplying by a power of an `n`-th root of unity does not change the `n`-th power. -/
theorem pow_mul_pow_eq_pow_of_pow_eq_one {M : Type*} [CommMonoid M] {n : ℕ} {ζ : M}
    (hζ : ζ ^ n = 1) (j : ℕ) (z : M) : (ζ ^ j * z) ^ n = z ^ n := by
  rw [mul_pow, pow_right_comm, hζ, one_pow, one_mul]

/-- If an integer power of an element equals that element, subtracting one from the exponent
makes the power equal to one. -/
theorem zpow_sub_one_eq_one_of_zpow_eq_self {A : Type*} [Group A] {a : A} {n : ℤ}
    (h : a ^ n = a) : a ^ (n - 1) = 1 := by
  rw [zpow_sub_one, h, mul_inv_cancel]

/-- Moving a power of `h` across an equation: `a = b * h ^ (n - m)` if and only if
`a * h ^ m = b * h ^ n`. -/
theorem eq_mul_zpow_sub_iff_mul_zpow_eq {G : Type*} [Group G] {a b h : G} {m n : ℤ} :
    a = b * h ^ (n - m) ↔ a * h ^ m = b * h ^ n := by
  rw [zpow_sub, ← mul_assoc, eq_mul_inv_iff_mul_eq]

/-- **Carries under scaling, in a monoid.** If `α ^ n = a` and `n = m d`, then for `p, q < d` the
product `α ^ (m p) * α ^ (m q)` is `α ^ ((m p + m q) % n)` times `a` when `p + q` carries
modulo `d`. -/
theorem pow_mul_mul_pow_mul_eq {α a : M} {n : ℕ} (hα : α ^ n = a) {m d p q : ℕ}
    (hmd : m * d = n) (hp : p < d) (hq : q < d) :
    α ^ (m * p) * α ^ (m * q) = α ^ ((m * p + m * q) % n) * if d ≤ p + q then a else 1 := by
  rw [← pow_add, Nat.add_eq_mod_add_carry hmd hp hq, pow_add, pow_mul, hα]
  split_ifs <;> simp

/-- Two involutions satisfying the length-three braid relation have product of cube one. -/
theorem mul_pow_three_eq_one_of_braid {G : Type*} [Monoid G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : a * b * a = b * a * b) :
    (a * b) ^ 3 = 1 := by
  calc
    _ = (a * b * a) * (b * a * b) := by simp [pow_succ, mul_assoc]
    _ = (b * a * b) * (b * a * b) := by rw [hab]
    _ = 1 := by simp only [mul_assoc, ← mul_assoc b b, hb, one_mul,
      ← mul_assoc a a, ha]

/-- Two involutions satisfying the length-four braid relation have product of fourth power one. -/
theorem mul_pow_four_eq_one_of_sq_eq_sq {G : Type*} [Monoid G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : (a * b) ^ 2 = (b * a) ^ 2) :
    (a * b) ^ 4 = 1 := by
  calc
    _ = (a * b) ^ 2 * (a * b) ^ 2 := by rw [← pow_add]
    _ = (b * a) ^ 2 * (a * b) ^ 2 := by rw [hab]
    _ = 1 := pow_mul_pow_eq_one 2 (by
      simp only [mul_assoc, ← mul_assoc a a, ha, one_mul, hb])

/-- For odd `n`, raising to the power `(n + 1) / 2` inverts squaring on elements `a` with
`a ^ n = 1`. -/
@[to_additive /-- For odd `n`, multiplying by `(n + 1) / 2` inverts doubling on elements `a` with
`n • a = 0`. -/]
theorem pow_two_pow_of_odd {n : ℕ} (hn : Odd n) {a : M} (ha : a ^ n = 1) :
    (a ^ 2) ^ ((n + 1) / 2) = a := by
  obtain ⟨t, rfl⟩ := hn
  rw [← pow_mul, show 2 * ((2 * t + 1 + 1) / 2) = 2 * t + 1 + 1 by omega, pow_succ, ha, one_mul]

/-- The powers of an element of a monoid form a directed family for divisibility. For example,
this is the directedness hypothesis for inverse limits along the powers of one element. -/
theorem directed_dvd_pow (a : M) : Directed (· ∣ ·) (fun k : ℕ ↦ a ^ k) :=
  fun k l ↦ ⟨max k l, pow_dvd_pow a (le_max_left k l), pow_dvd_pow a (le_max_right k l)⟩

/-- In a monoid with no `p`-torsion (`x ^ p = 1 → x = 1`), any element with `m ^ p ^ k = 1`
equals `1`. -/
@[to_additive eq_zero_of_pow_nsmul_eq_zero
/-- In an additive monoid with no `p`-torsion (`p • x = 0 → x = 0`), any element with
`p ^ k • m = 0` is zero. -/]
theorem eq_one_of_pow_pow_eq_one {p k : ℕ} {m : M}
    (hM : ∀ x : M, x ^ p = 1 → x = 1) (hk : m ^ p ^ k = 1) :
    m = 1 := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    apply hM
    rw [← pow_mul, ← pow_succ]
    exact hk

/-- Shifting an ordered integer-power product `a ^ (N - i) * b ^ (N - i)` by `b ^ i`
pulls `a ^ (-i)` to the left of `a ^ N * b ^ N`. -/
theorem zpow_sub_mul_zpow_sub_mul_zpow {G : Type*} [Group G] (a b : G) (N i : ℤ) :
    (a ^ (N - i) * b ^ (N - i)) * b ^ i = a ^ (-i) * (a ^ N * b ^ N) := by
  group

/-- In a division monoid, integer powers of an `n`-th root of unity with exponents congruent
modulo `n` agree. -/
@[to_additive
/-- In a subtraction monoid, integer multiples of an `n`-torsion element with coefficients
congruent modulo `n` agree. -/]
theorem zpow_eq_zpow_of_modEq {M : Type*} [DivisionMonoid M] {n : ℕ} {η : M}
    (hη : η ^ n = 1) {l m : ℤ} (h : l ≡ m [ZMOD n]) : η ^ l = η ^ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : l = m := by simpa [Int.ModEq] using h
    rfl
  obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one hη hn
  have hu : u ^ n = 1 := Units.ext (by rwa [Units.val_pow_eq_pow_val, Units.val_one])
  obtain ⟨c, hc⟩ := h.dvd
  have hm : m = l + n * c := by omega
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, hm, zpow_add, zpow_mul,
    zpow_natCast, hu, one_zpow, mul_one]

/-- In a division monoid, the power `x ^ (-(s * a))` with `s : ℕ` is the `s`-th power of
`x ^ (-a)`. -/
@[to_additive neg_natCast_mul_zsmul /-- In a subtraction monoid, the multiple `(-(s * a)) • x`
with `s : ℕ` is `s` times `(-a) • x`. -/]
theorem zpow_neg_natCast_mul {M : Type*} [DivisionMonoid M] (x : M) (s : ℕ) (a : ℤ) :
    x ^ (-(s * a)) = (x ^ (-a)) ^ s := by
  rw [← Int.mul_neg, zpow_mul', zpow_natCast]

/-- If `s * r * s⁻¹ = r ^ k`, then
`(r ^ i * s) ^ n = r ^ (i * (1 + k + ⋯ + k ^ (n - 1))) * s ^ n`. -/
theorem zpow_mul_pow_of_conj_eq_zpow {G : Type*} [Group G] {r s : G} {k : ℤ}
    (h : s * r * s⁻¹ = r ^ k) (i : ℤ) (n : ℕ) :
    (r ^ i * s) ^ n = r ^ (i * ∑ j ∈ Finset.range n, k ^ j) * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs (e : ℤ) : s * r ^ e = r ^ (k * e) * s := by
      rw [zpow_mul, ← h, conj_zpow, inv_mul_cancel_right]
    calc (r ^ i * s) ^ (n + 1)
        = r ^ i * (s * r ^ (i * ∑ j ∈ Finset.range n, k ^ j)) * s ^ n := by
          rw [pow_succ', ih]
          simp only [mul_assoc]
      _ = r ^ (i + k * (i * ∑ j ∈ Finset.range n, k ^ j)) * s ^ (n + 1) := by
          rw [hs, zpow_add, pow_succ']
          simp only [mul_assoc]
      _ = r ^ (i * ∑ j ∈ Finset.range (n + 1), k ^ j) * s ^ (n + 1) := by
          rw [geom_sum_succ, mul_add, mul_one, add_comm i, mul_left_comm k i]

/-- Raising an integral power commutes with the given natural power. -/
theorem zpow_pow_eq_of_pow_eq {G : Type*} [DivisionMonoid G] {p q : G} {r : ℕ}
    (hp : p ^ r = q) (k : ℤ) : (p ^ k) ^ r = q ^ k := by
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hp]

end TauCeti

/-- A surjective multiplicative map preserves surjectivity of the `n`-th power map. For instance,
if every element of a ring is an `n`-th power, then so is every element of each of its quotients;
no ideal or characteristic hypothesis is needed. -/
theorem Function.Surjective.surjective_pow {F M N : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {f : F} (hf : Function.Surjective f) {n : ℕ}
    (h : Function.Surjective fun x : M ↦ x ^ n) : Function.Surjective fun y : N ↦ y ^ n := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨z, rfl⟩ := h x
  exact ⟨f z, (map_pow f z n).symm⟩

/-- If `f : M → N` is a bijective multiplicative map, the `n`-th power map of `M` is bijective if
and only if that of `N` is. This transports unique `n`-divisibility. -/
theorem Function.Bijective.bijective_pow_iff {F M N : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {f : F} (hf : Function.Bijective f) {n : ℕ} :
    (Function.Bijective fun x : M ↦ x ^ n) ↔ Function.Bijective fun y : N ↦ y ^ n := by
  rw [← hf.of_comp_iff' fun x : M ↦ x ^ n, ← hf.of_comp_iff fun y : N ↦ y ^ n]
  simp only [Function.comp_def, map_pow]

/-- A unit `x` in a monoid is periodic of period `k` under `y ↦ y ^ q` (`0 < q`) if and only if
`x ^ (q ^ k - 1) = 1`. -/
theorem IsUnit.isPeriodicPt_pow_iff {M : Type*} [Monoid M] {x : M} (hx : IsUnit x)
    {q : ℕ} (hq : 0 < q) (k : ℕ) :
    Function.IsPeriodicPt (· ^ q) k x ↔ x ^ (q ^ k - 1) = 1 := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
  conv_lhs =>
    rw [← Nat.sub_add_cancel (Nat.one_le_pow k q hq), pow_succ]
    rhs
    rw [← one_mul x]
  exact hx.mul_left_inj

namespace TauCeti

section PowSucc

variable {M : Type*} [Mul M]

/-- The product of `n + 1` copies of `x`, multiplied from the left: `powSucc x 0 = x` and
`powSucc x (n + 1) = powSucc x n * x`. These are the positive powers of `x`, which make sense
without an identity; in a monoid `powSucc x n = x ^ (n + 1)` (`TauCeti.powSucc_eq_pow`). -/
def powSucc (x : M) : ℕ → M
  | 0 => x
  | n + 1 => powSucc x n * x

@[simp]
theorem powSucc_zero (x : M) : powSucc x 0 = x := (rfl)

theorem powSucc_succ (x : M) (n : ℕ) : powSucc x (n + 1) = powSucc x n * x := (rfl)

/-- Multiplicative maps preserve positive powers. -/
@[simp]
theorem map_powSucc {N F : Type*} [Mul N] [FunLike F M N] [MulHomClass F M N] (f : F) (x : M)
    (n : ℕ) : f (powSucc x n) = powSucc (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSucc_succ, map_mul, ih, powSucc_succ]

/-- In a semigroup, positive powers add their numbers of factors:
`x ^ (m + n + 2) = x ^ (m + 1) * x ^ (n + 1)`. -/
theorem powSucc_add {S : Type*} [Semigroup S] (x : S) (m n : ℕ) :
    powSucc x (m + n + 1) = powSucc x m * powSucc x n := by
  induction n with
  | zero => rw [add_zero, powSucc_succ, powSucc_zero]
  | succ n ih => rw [← add_assoc, powSucc_succ, ih, mul_assoc, ← powSucc_succ]

/-- In a semigroup, `powSucc x (n + 1)` is also `x` times `powSucc x n`. -/
theorem powSucc_succ' {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x (n + 1) = x * powSucc x n := by
  simpa only [zero_add, powSucc_zero] using powSucc_add x 0 n

/-- In a monoid, `powSucc x n` is the power `x ^ (n + 1)`. -/
@[simp]
theorem powSucc_eq_pow {M : Type*} [Monoid M] (x : M) (n : ℕ) : powSucc x n = x ^ (n + 1) := by
  induction n with
  | zero => rw [powSucc_zero, zero_add, pow_one]
  | succ n ih => rw [powSucc_succ, ih, ← pow_succ]

end PowSucc

/-- In a commutative group, the equation `y * x ^ n * y⁻¹ = x ^ m` is a condition on `x` only. -/
theorem conj_zpow_eq_zpow_iff {M : Type*} [CommGroup M] {m n : ℤ} {x y : M} :
    y * x ^ n * y⁻¹ = x ^ m ↔ x ^ (m - n) = 1 := by
  rw [mul_inv_cancel_comm, zpow_sub, mul_inv_eq_one, eq_comm]

end TauCeti
