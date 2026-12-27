/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Signed Laurent quantum Vandermonde convolution

The symmetric Laurent Gaussians satisfy
`[m+n choose r]_v = ∑_{a+b=r} v^(n*a-m*b) [m choose a]_v [n choose b]_v`
for all integers `m` and `n`. Working in `ℤ[v, v⁻¹]` makes the identity available
at every unit specialization, without dividing by quantum factorials. In particular,
negative toral weights and roots of unity are included.

After a reflection of the upper argument, the convolution gives the expansion of
`[x - s choose a]_v` in the products `[s choose i]_v [x - i choose a - i]_v`, a quantum form of
inclusion and exclusion.

## Main results

* `TauCeti.signedLaurentQuantumBinomial_add_left_eq`: the convolution.
* `TauCeti.signedLaurentQuantumBinomial_add_eq_sum_range`: the convolution with the opposite
  exponents, summed over `range (r + 1)`.
* `TauCeti.signedLaurentQuantumBinomial_sub`: the expansion of `[x - s choose a]_v` for integers
  `x` and `s`.
* `TauCeti.sum_range_signedLaurentQuantumBinomial_neg_mul`: the unitriangular matrices with entries
  `[-c choose b - a]_v` and `[c choose b - a]_v` are inverse to each other.
* `RingHom.eq_sum_signedLaurentQuantumBinomial_neg_smul`: the resulting inversion formula.

The proof extends the Pascal-recurrence argument of
`TauCeti.quantumBinomial_add_left_eq` to signed upper arguments: downward induction
uses that every Laurent monomial is a unit. The normalization is that of G. Lusztig,
*Introduction to Quantum Groups*, §§1.3 and 34.
-/

public section

noncomputable section

namespace TauCeti

open Finset LaurentPolynomial

/-- A summand of the signed Gaussian convolution satisfies the same Pascal rule as
its sum. -/
private theorem signedVandermonde_step (m n : ℤ) (a b : ℕ) {r : ℕ}
    (hab : a + b = r) :
    T (n * (a + 1) - (m + 1) * b) *
        signedLaurentQuantumBinomial (m + 1) (a + 1) * signedLaurentQuantumBinomial n b =
      T (m + n - r) *
          (T (n * a - m * b) *
            signedLaurentQuantumBinomial m a * signedLaurentQuantumBinomial n b) +
        T (-((r : ℤ) + 1)) *
          (T (n * (a + 1) - m * b) *
            signedLaurentQuantumBinomial m (a + 1) * signedLaurentQuantumBinomial n b) := by
  subst r
  rw [signedLaurentQuantumBinomial_succ_succ]
  push_cast
  simp only [mul_add, add_mul, ← mul_assoc, ← T_add]
  congr 4 <;> ring

/-- The convolution satisfies Pascal recurrence in its first upper argument. -/
private theorem signedVandermonde_succ (m n : ℤ) (r : ℕ) :
    (∑ p ∈ antidiagonal (r + 1), T (n * p.1 - (m + 1) * p.2) *
      signedLaurentQuantumBinomial (m + 1) p.1 * signedLaurentQuantumBinomial n p.2) =
    T (m + n - r) * (∑ p ∈ antidiagonal r, T (n * p.1 - m * p.2) *
      signedLaurentQuantumBinomial m p.1 * signedLaurentQuantumBinomial n p.2) +
    T (-((r : ℤ) + 1)) * (∑ p ∈ antidiagonal (r + 1), T (n * p.1 - m * p.2) *
      signedLaurentQuantumBinomial m p.1 * signedLaurentQuantumBinomial n p.2) := by
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl (fun p hp => signedVandermonde_step m n p.1 p.2
    (mem_antidiagonal.mp hp)), sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_sub, signedLaurentQuantumBinomial_zero_right,
    mul_one]
  rw [mul_add (T (-((r : ℤ) + 1)))]
  have hb : T (-((r : ℤ) + 1)) *
      (T (-(m * (r + 1))) * signedLaurentQuantumBinomial n (r + 1)) =
        T (-((m + 1) * (r + 1))) * signedLaurentQuantumBinomial n (r + 1) := by
    rw [← mul_assoc, ← T_add]
    congr 2
    ring
  rw [hb]
  abel

/-- **Signed quantum Vandermonde convolution** in the Laurent ring. Both upper arguments
may be negative; the exponent in the summand is `n*a-m*b`. -/
theorem signedLaurentQuantumBinomial_add_left_eq (m n : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial (m + n) r =
      ∑ p ∈ antidiagonal r, T (n * p.1 - m * p.2) *
        signedLaurentQuantumBinomial m p.1 * signedLaurentQuantumBinomial n p.2 := by
  suffices h : ∀ m : ℤ, ∀ r : ℕ, signedLaurentQuantumBinomial (m + n) r =
      ∑ p ∈ antidiagonal r, T (n * p.1 - m * p.2) *
        signedLaurentQuantumBinomial m p.1 * signedLaurentQuantumBinomial n p.2 from h m r
  intro m
  induction m using Int.induction_on with
  | zero =>
    intro r
    rw [zero_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_eq_single 0]
    · simp
    · intro a _ hne
      have hz : signedLaurentQuantumBinomial 0 a = 0 :=
        (signedLaurentQuantumBinomial_natCast 0 a).trans
          (laurentQuantumBinomial_eq_zero_of_lt (Nat.pos_of_ne_zero hne))
      simp [hz]
    · simp
  | succ m ih =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      rw [add_right_comm (m : ℤ) 1 n,
        signedLaurentQuantumBinomial_succ_succ, ih, ih, signedVandermonde_succ]
  | pred m ih =>
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      have h := signedVandermonde_succ (-m - 1) n r
      have hupper : -(m : ℤ) + n = (-m - 1 + n) + 1 := by ring
      rw [sub_add_cancel, ← ih, hupper, signedLaurentQuantumBinomial_succ_succ, ihr] at h
      have heq := add_left_cancel h
      -- The Pascal coefficient is a Laurent monomial, so it can be cancelled even
      -- when a quantum factorial would vanish after specialization.
      exact mul_left_cancel₀ (isUnit_T (-((r : ℤ) + 1))).ne_zero heq

/-- The signed quantum Vandermonde convolution summed over `range (r + 1)`, with the exponents
`m (r - a) - n a`, which are the negatives of those in `signedLaurentQuantumBinomial_add_left_eq`.
-/
theorem signedLaurentQuantumBinomial_add_eq_sum_range (m n : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial (m + n) r = ∑ a ∈ range (r + 1),
      T (m * (r - a : ℕ) - n * a) * signedLaurentQuantumBinomial m a *
        signedLaurentQuantumBinomial n (r - a) := by
  rw [← invert_signedLaurentQuantumBinomial, signedLaurentQuantumBinomial_add_left_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul, invert_T, invert_signedLaurentQuantumBinomial, neg_sub]

/-- **Shift of the upper argument.** For `x, s ∈ ℤ` and `a ∈ ℕ`,
`[x - s choose a] = ∑ (-1)^i v^(s (a - i) + i (x - a + 1)) [s choose i] [x - i choose a - i]`,
summed over `0 ≤ i ≤ a`. -/
theorem signedLaurentQuantumBinomial_sub (x s : ℤ) (a : ℕ) :
    signedLaurentQuantumBinomial (x - s) a = ∑ i ∈ range (a + 1),
      (-1) ^ i * T (s * (a - i) + i * (x - a + 1)) * signedLaurentQuantumBinomial s i *
        signedLaurentQuantumBinomial (x - i) (a - i) := by
  rw [← neg_sub s x, signedLaurentQuantumBinomial_neg,
    show s - x + a - 1 = (a - 1 - x) + s by ring, signedLaurentQuantumBinomial_add_left_eq,
    ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ a := mem_range_succ_iff.1 hi
  have hrefl : signedLaurentQuantumBinomial (a - 1 - x) (a - i) =
      (-1) ^ (a - i) * signedLaurentQuantumBinomial (x - i) (a - i) := by
    rw [show (a : ℤ) - 1 - x = -(x - a + 1) by ring, signedLaurentQuantumBinomial_neg,
      Nat.cast_sub hi]
    ring_nf
  have hsign : (-1 : ℤ[T;T⁻¹]) ^ a * (-1) ^ (a - i) = (-1) ^ i := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
    simp
  have hexp : s * ((a - i : ℕ) : ℤ) - (a - 1 - x) * i = s * (a - i) + i * (x - a + 1) := by
    rw [Nat.cast_sub hi]
    ring
  simp only [Prod.swap_prod_mk, hrefl, hexp, ← hsign]
  ring

/-- `∑ₖ [-c choose k] [c choose m - k]` is `1` for `m = 0` and `0` otherwise. In the convolution for
`-c + c` the powers of `v` in all summands are equal, so they cancel. -/
theorem sum_range_signedLaurentQuantumBinomial_neg_mul (c : ℤ) (m : ℕ) :
    ∑ k ∈ range (m + 1), signedLaurentQuantumBinomial (-c) k *
      signedLaurentQuantumBinomial c (m - k) = if m = 0 then 1 else 0 := by
  have h := signedLaurentQuantumBinomial_add_eq_sum_range (-c) c m
  have hexp : ∀ k ∈ range (m + 1), T (-c * (m - k : ℕ) - c * k) *
      signedLaurentQuantumBinomial (-c) k * signedLaurentQuantumBinomial c (m - k) =
        T (-c * m) * (signedLaurentQuantumBinomial (-c) k *
          signedLaurentQuantumBinomial c (m - k)) := fun k hk => by
    rw [mul_assoc, Nat.cast_sub (mem_range_succ_iff.1 hk)]
    congr 2
    ring
  rw [neg_add_cancel, sum_congr rfl hexp, ← mul_sum] at h
  refine (isUnit_T (-c * m)).mul_left_cancel (h.symm.trans ?_)
  have h0 := signedLaurentQuantumBinomial_natCast 0 m
  rw [Nat.cast_zero] at h0
  rw [h0]
  cases m <;> simp

/-- **Quantum binomial inversion.** If `x s = ∑ₜ [c choose t] y (s + t)` for all `s ≤ N`, with sums
over `t ≤ N - s`, then `y 0 = ∑ₛ [-c choose s] x s`. The binomials act through a homomorphism `f` to
the ring of scalars. -/
theorem _root_.RingHom.eq_sum_signedLaurentQuantumBinomial_neg_smul {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (f : ℤ[T;T⁻¹] →+* R) (c : ℤ) {N : ℕ} {x y : ℕ → M}
    (h : ∀ s ≤ N, x s =
      ∑ t ∈ range (N + 1 - s), f (signedLaurentQuantumBinomial c t) • y (s + t)) :
    y 0 = ∑ s ∈ range (N + 1), f (signedLaurentQuantumBinomial (-c) s) • x s := by
  have h1 : ∑ s ∈ range (N + 1), f (signedLaurentQuantumBinomial (-c) s) • x s =
      ∑ s ∈ range (N + 1), ∑ t ∈ range (N + 1 - s), f (signedLaurentQuantumBinomial (-c) s *
        signedLaurentQuantumBinomial c t) • y (s + t) :=
    sum_congr rfl fun s hs => by
      simp only [h s (mem_range_succ_iff.1 hs), smul_sum, smul_smul, map_mul]
  have h2 (m : ℕ) : ∑ k ∈ range (m + 1), f (signedLaurentQuantumBinomial (-c) k *
      signedLaurentQuantumBinomial c (m - k)) • y (k + (m - k)) =
        if m = 0 then y 0 else 0 := by
    rw [sum_congr rfl fun k hk => by rw [Nat.add_sub_cancel' (mem_range_succ_iff.1 hk)],
      ← sum_smul, ← map_sum, sum_range_signedLaurentQuantumBinomial_neg_mul]
    split_ifs with hm <;> simp [hm]
  rw [h1]
  exact (Finset.Nat.sum_range_sum_range_sub_eq
    (g := fun s t => f (signedLaurentQuantumBinomial (-c) s *
      signedLaurentQuantumBinomial c t) • y (s + t)) h2 N.succ_ne_zero).symm

end TauCeti
