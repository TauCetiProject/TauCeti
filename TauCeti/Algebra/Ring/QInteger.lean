/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import TauCeti.Algebra.Group.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Data.Nat.GCD
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.LinearCombination

/-!
# The q-integers

For an element `q` of a semiring and a natural number `n`, the `q`-integer
`[n]_q = ∑ i ∈ range n, q ^ i` is the finite geometric sum (`TauCeti.QCrys.qInteger`). It is
defined as a sum rather than as the quotient `(q ^ n - 1) / (q - 1)`, which is meaningless at
`q = 1` and wherever `q - 1` is a zero divisor; the identity `[n]_q * (q - 1) = q ^ n - 1` holds in
every ring (`TauCeti.QCrys.qInteger_mul_sub_one`), and `[n]_1 = n`
(`TauCeti.QCrys.qInteger_one_left`). The `q`-factorial is the product of the `q`-integers
`[1]_q ⋯ [n]_q` (`TauCeti.QCrys.qFactorial_eq_prod_range_qInteger`). In every ring, a
difference of powers of `q` factors as `q ^ m - q ^ k = (1 - q) · q ^ m · [k - m]_q` for `m ≤ k`
(`TauCeti.QCrys.pow_sub_pow_eq_one_sub_mul_pow_mul_qInteger`).

If a ring endomorphism `φ` sends `q` to `q ^ p`, as the Frobenius lift of the `q`-de Rham prism
does, the product `[p]_q · φ([p]_q) ⋯ φ^(r - 1)([p]_q)` telescopes to `[p ^ r]_q`
(`TauCeti.QCrys.prod_pow_apply_qInteger`). In every commutative ring
`n ∈ ([n]_q, [n]_{q ^ n})` (`TauCeti.QCrys.natCast_mem_span_qInteger_qInteger_pow`), since
`[n]_q` divides `[n]_{q ^ n} - n`. An additive map `V` with `V(q x) = r V(x)` satisfies
`V([n]_{q ^ k} x) = [n]_{r ^ k} V(x)` (`TauCeti.QCrys.apply_qInteger_pow_mul`).
If `e ∣ d`, `k ≠ 0` and `q ^ gcd(d, k) - 1` kills `y`, then
`[d/e]_{q ^ e} y = (lcm(d, k) / lcm(e, k)) [gcd(d, k) / gcd(e, k)]_{q ^ gcd(e, k)} y`
(`TauCeti.QCrys.qInteger_pow_mul_eq_of_pow_gcd_sub_one_mul_eq_zero`).

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Notation 16.1.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace QCrys

variable {R S : Type*}

section Semiring

variable [Semiring R] [Semiring S]

/-- The `q`-integer `[n]_q = ∑ i ∈ range n, q ^ i`, a finite geometric sum (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Notation 16.1). -/
def qInteger (q : R) (n : ℕ) : R :=
  ∑ i ∈ range n, q ^ i

theorem qInteger_eq_sum (q : R) (n : ℕ) : qInteger q n = ∑ i ∈ range n, q ^ i :=
  (rfl)

@[simp]
theorem qInteger_zero (q : R) : qInteger q 0 = 0 :=
  sum_range_zero _

theorem qInteger_succ (q : R) (n : ℕ) : qInteger q (n + 1) = qInteger q n + q ^ n :=
  sum_range_succ _ _

/-- At `q = 1` the `q`-integer `[n]_1` is `n`. -/
@[simp]
theorem qInteger_one_left (n : ℕ) : qInteger (1 : R) n = n :=
  one_geom_sum n

/-- The `q`-integers are natural under ring homomorphisms. -/
@[simp]
theorem map_qInteger {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (q : R) (n : ℕ) :
    f (qInteger q n) = qInteger (f q) n := by
  simp [qInteger]

/-- If an additive map `V` satisfies `V(q x) = r V(x)` for all `x`, then
`V([n]_{q ^ k} x) = [n]_{r ^ k} V(x)`. -/
theorem apply_qInteger_pow_mul {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (V : F)
    {q : R} {r : S} (h : ∀ x, V (q * x) = r * V x) (k n : ℕ) (x : R) :
    V (qInteger (q ^ k) n * x) = qInteger (r ^ k) n * V x := by
  simp only [qInteger, sum_mul, map_sum, ← pow_mul, apply_pow_mul_eq_pow_mul h]

end Semiring

/-- The `q`-factorial `TauCeti.qFactorial` is the product of the `q`-integers:
`[n]_q! = [1]_q [2]_q ⋯ [n]_q`. -/
theorem qFactorial_eq_prod_range_qInteger [CommSemiring R] (q : R) (n : ℕ) :
    qFactorial q n = ∏ m ∈ range n, qInteger q (m + 1) := by
  simp only [qFactorial_def, qInteger_eq_sum]

/-- If a ring endomorphism `φ` satisfies `φ(q) = q ^ p`, then
`[p]_q · φ([p]_q) ⋯ φ^(r - 1)([p]_q) = [p ^ r]_q`. -/
theorem prod_pow_apply_qInteger [CommSemiring R] {φ : R →+* R} {q : R} {p : ℕ}
    (hq : φ q = q ^ p) (r : ℕ) :
    ∏ s ∈ range r, (φ ^ s) (qInteger q p) = qInteger q (p ^ r) := by
  induction r with
  | zero => simp [qInteger]
  | succ r ih =>
    rw [prod_range_succ, ih, map_qInteger, pow_apply_of_apply_eq_pow hq, qInteger, qInteger,
      qInteger, pow_succ, geom_sum_range_mul]

/-- `[n]_q * (q - 1) = q ^ n - 1`, in every ring. -/
theorem qInteger_mul_sub_one [Ring R] (q : R) (n : ℕ) : qInteger q n * (q - 1) = q ^ n - 1 :=
  geom_sum_mul q n

/-- `[n]_q ≡ n` modulo `q - 1`, in every ring. -/
theorem sub_one_dvd_qInteger_sub_natCast [Ring R] (q : R) (n : ℕ) : q - 1 ∣ qInteger q n - n := by
  have h : qInteger q n - n = ∑ i ∈ range n, (q ^ i - 1) := by
    simp [qInteger_eq_sum, sum_sub_distrib]
  exact h ▸ dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one q i

/-- `n` and `[n]_q` generate the same ideal together with `q - 1`, since they are congruent
modulo `q - 1`. -/
theorem span_sub_one_natCast_eq_span_sub_one_qInteger [CommRing R] (q : R) (n : ℕ) :
    Ideal.span {q - 1, (n : R)} = Ideal.span {q - 1, qInteger q n} := by
  obtain ⟨c, hc⟩ := sub_one_dvd_qInteger_sub_natCast q n
  rw [sub_eq_iff_eq_add'.1 hc, mul_comm, Ideal.span_pair_add_mul_left]

/-- The difference of two powers of `q` factors through a `q`-integer: for `m ≤ k`,
`q ^ m - q ^ k = (1 - q) · q ^ m · [k - m]_q`, in every ring. -/
theorem pow_sub_pow_eq_one_sub_mul_pow_mul_qInteger [Ring R] (q : R) {m k : ℕ} (h : m ≤ k) :
    q ^ m - q ^ k = (1 - q) * q ^ m * qInteger q (k - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hcomm : Commute (1 - q) (q ^ m) :=
    ((Commute.one_left q).sub_left (Commute.refl q)).pow_right m
  have hgeom : (1 - q) * qInteger q d = 1 - q ^ d := by
    rw [qInteger_eq_sum, mul_neg_geom_sum]
  calc q ^ m - q ^ (m + d) = q ^ m * (1 - q ^ d) := by rw [mul_sub, mul_one, pow_add]
    _ = q ^ m * ((1 - q) * qInteger q d) := by rw [hgeom]
    _ = (1 - q) * q ^ m * qInteger q (m + d - m) := by
      rw [Nat.add_sub_cancel_left, ← mul_assoc, hcomm.eq]

/-- `n ∈ ([n]_q, [n]_{q ^ n})` in every commutative ring. For `n = p` and `φ(q) = q ^ p` this is
the condition `p ∈ I + φ(I) A` for the ideal `I = ([p]_q)` of the `q`-de Rham prism. -/
theorem natCast_mem_span_qInteger_qInteger_pow [CommRing R] (q : R) (n : ℕ) :
    (n : R) ∈ Ideal.span {qInteger q n, qInteger (q ^ n) n} := by
  obtain ⟨c, hc⟩ := geom_sum_dvd_geom_sum_pow_sub q n n
  simp only [← qInteger_eq_sum] at hc
  exact Ideal.mem_span_pair.mpr ⟨-c, 1, by linear_combination hc⟩

/-- Let `e ∣ d` and `k ≠ 0`. If `q ^ gcd(d, k) - 1` kills `y`, then
`[d/e]_{q ^ e} y = (lcm(d, k) / lcm(e, k)) [gcd(d, k) / gcd(e, k)]_{q ^ gcd(e, k)} y`. -/
theorem qInteger_pow_mul_eq_of_pow_gcd_sub_one_mul_eq_zero [Ring R] {q y : R} {d e k : ℕ}
    (hed : e ∣ d) (hk : 0 < k) (hy : (q ^ d.gcd k - 1) * y = 0) :
    qInteger (q ^ e) (d / e) * y =
      (d.lcm k / e.lcm k : ℕ) * (qInteger (q ^ e.gcd k) (d.gcd k / e.gcd k) * y) := by
  obtain rfl | he := Nat.eq_zero_or_pos e
  · simp [Nat.zero_dvd.1 hed]
  have hdvd : e.gcd k ∣ d.gcd k := Nat.gcd_dvd_gcd_of_dvd_left k hed
  have hcop : (e / e.gcd k).Coprime (d.gcd k / e.gcd k) := by
    rw [Nat.Coprime, Nat.gcd_div (Nat.gcd_dvd_left e k) hdvd, ← Nat.gcd_assoc,
      Nat.gcd_eq_left hed, Nat.div_self (Nat.gcd_pos_of_pos_left _ he)]
  -- The two `q`-integers are congruent modulo `X ^ gcd(d, k) - 1` in the commutative ring `ℤ[X]`.
  obtain ⟨z, hz⟩ := pow_sub_one_dvd_geom_sum_range_mul_pow_sub_of_coprime
    ((X : ℤ[X]) ^ e.gcd k) hcop (d.lcm k / e.lcm k)
  rw [← pow_mul, ← pow_mul, Nat.mul_div_cancel' hdvd, Nat.mul_div_cancel' (Nat.gcd_dvd_left e k),
    Nat.gcd_div_gcd_mul_lcm_div_lcm hed hk, ← qInteger_eq_sum, ← qInteger_eq_sum,
    sub_eq_iff_eq_add, mul_comm] at hz
  have hq := congrArg (aeval q) hz
  simp only [map_add, map_mul, map_sub, map_one, map_natCast, map_qInteger, map_pow, aeval_X] at hq
  rw [hq, add_mul, mul_assoc, hy, mul_zero, zero_add, mul_assoc]

end QCrys

end TauCeti
