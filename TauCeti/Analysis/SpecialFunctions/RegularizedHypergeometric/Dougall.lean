/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The terminating sums of Dougall and Rogers–Dougall

For `n : ℕ` and parameters in a field of characteristic zero, two terminating very-well-poised
sums (written with `List.terminatingSum`) have closed forms:

* Dougall's sum of a `2`-balanced `₇F₆` (DLMF 16.4.10): if `2a + 1 = b + c + d + f − n`, the sum
  with upper parameters `a, a/2 + 1, b, c, d, f, −n` and lower parameters
  `a/2, a − b + 1, a − c + 1, a − d + 1, a − f + 1, a + n + 1` is
  `(a + 1)ₙ (a − b − c + 1)ₙ (a − b − d + 1)ₙ (a − c − d + 1)ₙ
    /((a − b + 1)ₙ (a − c + 1)ₙ (a − d + 1)ₙ (a − b − c − d + 1)ₙ)`;
* the terminating Rogers–Dougall sum of a `₅F₄` (DLMF 16.4.9 at `d = −n`): the sum with upper
  parameters `a, a/2 + 1, b, c, −n` and lower parameters `a/2, a − b + 1, a − c + 1, a + n + 1` is
  `(a + 1)ₙ (a − b − c + 1)ₙ/((a − b + 1)ₙ (a − c + 1)ₙ)`, with no balance condition.

Both hold whenever the lower Pochhammer symbols of length `n` do not vanish. Each follows from an
identity without denominators, valid for all parameters in every commutative ring.

## Main results

* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_dougall`: Dougall's sum with cleared
  denominators.
* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_rogersDougall`: the terminating Rogers–Dougall
  sum with cleared denominators.
* `List.terminatingSum_dougall_7F6`: Dougall's sum, DLMF 16.4.10.
* `List.terminatingSum_rogersDougall_5F4`: the terminating Rogers–Dougall sum.

## Implementation notes

The very-well-poised factor `(a)ₖ (a/2 + 1)ₖ/(a/2)ₖ` is `(a)ₖ (a + 2k)/a`, which gives the factor
`(a + 2k) (a)ₖ` of the cleared sums. The cleared form of Dougall's sum is proved by a
Wilf–Zeilberger pair in `n`, with `a, b, c, d` fixed and `f` determined by the balance condition:
the summand of length `n + 1` plus a multiple of the one of length `n` is a difference
`G(k + 1) − G(k)` of an explicit certificate. The Rogers–Dougall sum is the limit `d → ∞` of
Dougall's sum, with `f` determined by the balance condition; algebraically, it is the comparison of
the coefficients of `X²ⁿ` in Dougall's sum over `R[X]` with `d = X`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.4.9 and 16.4.10,
  <https://dlmf.nist.gov/16.4>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Corollary 3.4.3 and Theorem 3.5.1.
* W. Koepf, *Hypergeometric Summation*, Chapter 6 and Table 6.2.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The summand of the polynomial Dougall sum. -/
private def dougallTerm (n : ℕ) (a b c d f : R) (k : ℕ) : R :=
  (-1) ^ k * n.choose k * (a + 2 * k) *
    ((ascPochhammer R k).eval a * (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
      (ascPochhammer R k).eval d * (ascPochhammer R k).eval f) *
    ((ascPochhammer R (n - k)).eval (a + n + 1 + k) *
      (ascPochhammer R (n - k)).eval (a - b + 1 + k) *
      (ascPochhammer R (n - k)).eval (a - c + 1 + k) *
      (ascPochhammer R (n - k)).eval (a - d + 1 + k) *
      (ascPochhammer R (n - k)).eval (a - f + 1 + k))

/-- The telescoping certificate of the polynomial Dougall sum. -/
private def dougallCert (n : ℕ) (a b c d f : R) : ℕ → R
  | 0 => 0
  | k + 1 => (-1) ^ k * n.choose k * ((a + 2 * n + 2) * (f + n + 1)) *
      ((ascPochhammer R (k + 1)).eval a * (ascPochhammer R (k + 1)).eval b *
        (ascPochhammer R (k + 1)).eval c * (ascPochhammer R (k + 1)).eval d *
        (ascPochhammer R k).eval (f + 1)) *
      ((ascPochhammer R (n - k)).eval (a + n + 2 + k) *
        (ascPochhammer R (n - k)).eval (a - b + 1 + k) *
        (ascPochhammer R (n - k)).eval (a - c + 1 + k) *
        (ascPochhammer R (n - k)).eval (a - d + 1 + k) *
        (ascPochhammer R (n - k)).eval (a - f + 1 + k))

/-- The polynomial identity behind the telescoping step at the index `k ≠ 0`, with
`r = n + 1 - k`: there `V` and `W` stand for `C(n, k - 1)` and `C(n, k)`, and `p`, `q`, `u`, `v`,
`w` for `f + k`, `a + 2k`, `a - b + k`, `a - c + k`, `a - d + k`. -/
private lemma dougall_identity {p q u v w k r V W : R} (hp : p = u + v + w + k + r - q)
    (hW : W * k = V * r) :
    (W + V) * q * p * (q - p) * ((u + r) * (v + r) * (w + r)) +
        W * q * (p - k) * (q + r) * ((p - u) * (p - v) * (p - w)) =
      (p + r) * (W * p * (q - k) * ((q - u) * (q - v) * (q - w)) +
        V * (q + r) * (q - p) * (u * v * w)) := by
  subst hp
  linear_combination ((u + v + w + k + r - q) - q) *
    (q * (u + v + w + k + r - q) * (u * v + u * w + v * w + (u + v + w) * r + r ^ 2) -
      (u + v + w + k + 2 * r) * (u * v * w)) * hW

/-- The polynomial identity behind the telescoping step at the index `0`, with the
notation of `dougall_identity`. -/
private lemma dougall_identity_zero {p q u v w r : R} (hp : p = u + v + w + r - q) :
    (q - p) * ((u + r) * (v + r) * (w + r)) + (q + r) * ((p - u) * (p - v) * (p - w)) =
      (p + r) * ((q - u) * (q - v) * (q - w)) := by
  subst hp
  ring

/-- A rising factorial with its first factor split off, up to the form of the arguments. -/
private lemma ascPochhammer_succ_eval_first {x y z : R} (s : ℕ) (hy : x = y) (hz : x + 1 = z) :
    (ascPochhammer R (s + 1)).eval x = y * (ascPochhammer R s).eval z := by
  rw [ascPochhammer_succ_eval_left, hz, hy]

/-- A rising factorial with its last factor split off, up to the form of the arguments. -/
private lemma ascPochhammer_succ_eval_last {x y z : R} (s : ℕ) (hy : x + s = y) (hz : x = z) :
    (ascPochhammer R (s + 1)).eval x = (ascPochhammer R s).eval z * y := by
  rw [ascPochhammer_succ_eval, hy, hz]

/-- The shift `(x + s) (x)ₛ = x (x + 1)ₛ` of a rising factorial, up to the form of the
arguments. -/
private lemma ascPochhammer_eval_mul_eq {x t y z : R} (s : ℕ) (ht : x + s = t) (hy : x = y)
    (hz : x + 1 = z) :
    (ascPochhammer R s).eval x * t = y * (ascPochhammer R s).eval z :=
  (ascPochhammer_succ_eval_last s ht rfl).symm.trans (ascPochhammer_succ_eval_first s hy hz)

/-- The relation `(k + 1) C(n, k + 1) = (n - k) C(n, k)` at `n = m + 1 + s`, `k = m`. -/
private lemma cast_choose_succ_mul (m s : ℕ) :
    ((m + 1 + s).choose (m + 1) : R) * (m + 1) = (m + 1 + s).choose m * (s + 1) := by
  have h := Nat.choose_succ_right_eq (m + 1 + s) m
  rw [show m + 1 + s - m = s + 1 by omega] at h
  exact_mod_cast congrArg (Nat.cast : ℕ → R) h

/-- The telescoping step at the index `0`. -/
private lemma dougall_step_zero (n : ℕ) {a b c d f : R} (h : 2 * a + 1 = b + c + d + f - n) :
    dougallTerm (n + 1) a b c d (f + 1) 0 +
        (a + 2 * n + 1) * (a + 2 * n + 2) * ((f - (a - b)) * (f - (a - c)) * (f - (a - d))) *
          dougallTerm n a b c d f 0 =
      dougallCert n a b c d f 1 - dougallCert n a b c d f 0 := by
  have hI := dougall_identity_zero (p := f) (q := a) (u := a - b) (v := a - c) (w := a - d)
    (r := (n : R) + 1) (by linear_combination -h)
  have hA := ascPochhammer_eval_mul_eq n (x := a + n + 1) (t := a + 2 * n + 1) (y := a + (n + 1))
    (z := a + n + 2) (by ring) (by ring) (by ring)
  have hX (x : R) : (ascPochhammer R (n + 1)).eval (a - x + 1) =
      (ascPochhammer R n).eval (a - x + 1) * (a - x + (n + 1)) :=
    ascPochhammer_succ_eval_last n (by ring) rfl
  simp only [dougallTerm, dougallCert, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, ascPochhammer_zero, eval_one, Nat.cast_zero, add_zero, mul_zero, sub_zero,
    one_mul, mul_one, zero_add, ascPochhammer_one, eval_X]
  rw [ascPochhammer_succ_eval_last n (x := a + ((n + 1 : ℕ) : R) + 1) (y := a + 2 * n + 2)
      (z := a + n + 2) (by push_cast; ring) (by push_cast; ring), hX b, hX c, hX d,
    ascPochhammer_succ_eval_first n (x := a - (f + 1) + 1) (y := a - f) (z := a - f + 1)
      (by ring) (by ring)]
  linear_combination (a * (a + 2 * n + 2) * ((ascPochhammer R n).eval (a - b + 1) *
      (ascPochhammer R n).eval (a - c + 1) * (ascPochhammer R n).eval (a - d + 1) *
      (ascPochhammer R n).eval (a - f + 1))) *
    ((ascPochhammer R n).eval (a + n + 2) * hI +
      ((f - (a - b)) * (f - (a - c)) * (f - (a - d))) * hA)

/-- The telescoping step at the index `m + 1`, with `n = m + 1 + s`. -/
private lemma dougall_step_succ (m s : ℕ) {a b c d f : R}
    (h : 2 * a + 1 = b + c + d + f - (m + 1 + s : ℕ)) :
    dougallTerm (m + 1 + s + 1) a b c d (f + 1) (m + 1) +
        (a + 2 * (m + 1 + s : ℕ) + 1) * (a + 2 * (m + 1 + s : ℕ) + 2) *
          ((f - (a - b)) * (f - (a - c)) * (f - (a - d))) *
            dougallTerm (m + 1 + s) a b c d f (m + 1) =
      dougallCert (m + 1 + s) a b c d f (m + 1 + 1) -
        dougallCert (m + 1 + s) a b c d f (m + 1) := by
  have e1 : m + 1 + s + 1 - (m + 1) = s + 1 := by omega
  have e2 : m + 1 + s - m = s + 1 := by omega
  push_cast at h
  have hI := dougall_identity (p := f + (m + 1)) (q := a + 2 * (m + 1)) (u := a - b + (m + 1))
    (v := a - c + (m + 1)) (w := a - d + (m + 1)) (by linear_combination -h)
    (cast_choose_succ_mul m s)
  have hA := ascPochhammer_eval_mul_eq s (x := a + (m + 1 + s) + 1 + (m + 1))
    (by ring : _ = a + 2 * (m + 1 + s) + 1) (by ring : _ = a + 2 * (m + 1) + (s + 1))
    (by ring : _ = a + (m + 1 + s) + 2 + (m + 1))
  -- one factor of `(a - x + 1 + k)_{s + 1}`, `(a - x + k)_{s + 1}` and `(x)_{k + 1}`, `k = m + 1`
  have hX (x : R) : (ascPochhammer R (s + 1)).eval (a - x + 1 + (m + 1)) =
      (ascPochhammer R s).eval (a - x + 1 + (m + 1)) * (a - x + (m + 1) + (s + 1)) :=
    ascPochhammer_succ_eval_last s (by ring) rfl
  have hY {x z : R} (hz : a - x + (m + 1) = z) : (ascPochhammer R (s + 1)).eval (a - x + 1 + m) =
      z * (ascPochhammer R s).eval (a - x + 1 + (m + 1)) :=
    ascPochhammer_succ_eval_first s (by rw [← hz]; ring) (by ring)
  have hZ (x : R) : (ascPochhammer R (m + 1 + 1)).eval x =
      (ascPochhammer R (m + 1)).eval x * (a + 2 * (m + 1) - (a - x + (m + 1))) :=
    ascPochhammer_succ_eval_last (m + 1) (by push_cast; ring) rfl
  simp only [dougallTerm, dougallCert, e1, e2, Nat.add_sub_cancel_left,
    Nat.choose_succ_succ' (m + 1 + s) m, pow_succ,
    ← add_sub_add_right_eq_sub f _ ((m : R) + 1)]
  push_cast
  rw [show f + (m + 1 + s) + 1 = f + (m + 1) + (s + 1) by ring, hX b, hX c, hX d, hY (x := b) rfl,
    hY (x := c) rfl, hY (x := d) rfl, hY (x := f) (z := a + 2 * (m + 1) - (f + (m + 1))) (by ring),
    hZ b, hZ c, hZ d,
    ascPochhammer_succ_eval_last s (x := a + (m + 1 + s + 1) + 1 + (m + 1))
      (y := a + 2 * (m + 1 + s) + 2) (z := a + (m + 1 + s) + 2 + (m + 1)) (by ring) (by ring),
    ascPochhammer_succ_eval_first s (x := a + (m + 1 + s) + 2 + m) (y := a + 2 * (m + 1) + (s + 1))
      (z := a + (m + 1 + s) + 2 + (m + 1)) (by ring) (by ring),
    ascPochhammer_succ_eval_first s (x := a - (f + 1) + 1 + (m + 1))
      (y := a + 2 * (m + 1) - (f + (m + 1))) (z := a - f + 1 + (m + 1)) (by ring) (by ring),
    ascPochhammer_succ_eval_last (m + 1)
      (by push_cast; ring : a + _ = a + 2 * (m + 1) - (m + 1)) rfl,
    ascPochhammer_succ_eval_last m (x := f + 1) (y := f + (m + 1)) (by ring) rfl,
    ascPochhammer_succ_eval_first m (x := f) (y := f + (m + 1) - (m + 1)) (by ring) rfl]
  -- name the linear factors, so that `ring` does not expand them
  generalize a - b + ((m : R) + 1) = u, a - c + ((m : R) + 1) = v, a - d + ((m : R) + 1) = w,
    f + ((m : R) + 1) = p, a + 2 * ((m : R) + 1) = q, a + 2 * ((m : R) + 1 + s) + 1 = t,
    a + 2 * ((m : R) + 1 + s) + 2 = e, (s : R) + 1 = r at hI hA ⊢
  linear_combination -((-1) ^ m * e *
      ((ascPochhammer R (m + 1)).eval a * (ascPochhammer R (m + 1)).eval b *
        (ascPochhammer R (m + 1)).eval c * (ascPochhammer R (m + 1)).eval d *
        (ascPochhammer R m).eval (f + 1)) *
      ((ascPochhammer R s).eval (a - b + 1 + (m + 1)) *
        (ascPochhammer R s).eval (a - c + 1 + (m + 1)) *
        (ascPochhammer R s).eval (a - d + 1 + (m + 1)) *
        (ascPochhammer R s).eval (a - f + 1 + (m + 1)))) *
    ((ascPochhammer R s).eval (a + (m + 1 + s) + 2 + (m + 1)) * hI +
      (m + 1 + s).choose (m + 1) * q * (p - (m + 1)) * ((p - u) * (p - v) * (p - w)) * hA)

/-- The last summand of the polynomial Dougall sum of length `n + 1` cancels the boundary value
of `dougallCert`. -/
private lemma dougallCert_add_dougallTerm (n : ℕ) (a b c d f : R) :
    dougallCert n a b c d f (n + 1) + dougallTerm (n + 1) a b c d (f + 1) (n + 1) = 0 := by
  simp only [dougallTerm, dougallCert, Nat.sub_self, Nat.choose_self, ascPochhammer_zero,
    eval_one, pow_succ, ascPochhammer_succ_eval n (f + 1)]
  push_cast
  ring

/-- With the fifth parameter fixed by the balance condition, the polynomial Dougall sums `Sₙ`
satisfy `Sₙ₊₁ = -(a + 2n + 1) (a + 2n + 2) (f - a + b) (f - a + c) (f - a + d) Sₙ`. -/
private lemma sum_dougallTerm_succ (n : ℕ) {a b c d f : R}
    (h : 2 * a + 1 = b + c + d + f - n) :
    ∑ k ∈ range (n + 1 + 1), dougallTerm (n + 1) a b c d (f + 1) k =
      -((a + 2 * n + 1) * (a + 2 * n + 2) * ((f - (a - b)) * (f - (a - c)) * (f - (a - d)))) *
        ∑ k ∈ range (n + 1), dougallTerm n a b c d f k := by
  have hstep (k : ℕ) (hk : k ∈ range (n + 1)) : dougallTerm (n + 1) a b c d (f + 1) k +
      (a + 2 * n + 1) * (a + 2 * n + 2) * ((f - (a - b)) * (f - (a - c)) * (f - (a - d))) *
        dougallTerm n a b c d f k =
      dougallCert n a b c d f (k + 1) - dougallCert n a b c d f k := by
    rcases k with _ | m
    · exact dougall_step_zero n h
    obtain ⟨s, rfl⟩ : ∃ s, n = m + 1 + s := ⟨n - (m + 1), by have := mem_range.1 hk; omega⟩
    exact dougall_step_succ m s h
  have htel := sum_congr rfl hstep
  rw [sum_add_distrib, ← mul_sum, sum_range_sub, dougallCert, sub_zero] at htel
  rw [sum_range_succ]
  linear_combination htel + dougallCert_add_dougallTerm n a b c d f

/-- **Dougall's sum with cleared denominators**, in terms of `dougallTerm`. -/
private lemma sum_dougallTerm (n : ℕ) {a b c d f : R} (h : 2 * a + 1 = b + c + d + f - n) :
    ∑ k ∈ range (n + 1), dougallTerm n a b c d f k =
      (-1) ^ n * (ascPochhammer R (2 * n + 1)).eval a * (ascPochhammer R n).eval (a - b - c + 1) *
        (ascPochhammer R n).eval (a - b - d + 1) * (ascPochhammer R n).eval (a - c - d + 1) := by
  induction n generalizing f with
  | zero => simp [dougallTerm]
  | succ n ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by ring⟩
    have hg : 2 * a + 1 = b + c + d + g - n := by
      push_cast at h
      linear_combination h
    rw [sum_dougallTerm_succ n hg, ih hg, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
      ascPochhammer_succ_eval_last n (x := a - b - c + 1) (y := g - (a - d))
        (by linear_combination hg) rfl,
      ascPochhammer_succ_eval_last n (x := a - b - d + 1) (y := g - (a - c))
        (by linear_combination hg) rfl,
      ascPochhammer_succ_eval_last n (x := a - c - d + 1) (y := g - (a - b))
        (by linear_combination hg) rfl,
      ascPochhammer_succ_eval (2 * n + 1 + 1), ascPochhammer_succ_eval (2 * n + 1), pow_succ]
    push_cast
    ring

/-- Over a nontrivial ring, the rising factorial of length `n` at `x - X` is `(-1) ^ n` times a
monic polynomial of degree `n`. -/
private lemma exists_isMonicOfDegree_ascPochhammer_eval_C_sub_X [Nontrivial R] (x : R) (n : ℕ) :
    ∃ p : R[X], p.IsMonicOfDegree n ∧ (ascPochhammer R[X] n).eval (C x - X) = C ((-1) ^ n) * p := by
  refine ⟨(ascPochhammer R[X] n).eval (X + C (1 - x - n)), ?_, ?_⟩
  · simpa using (isMonicOfDegree_X_add_one (1 - x - n)).ascPochhammer_eval one_ne_zero n
  · rw [C_pow, C_neg, C_1, ← ascPochhammer_eval_neg_sub_add_one]
    congr 1
    simp only [C_sub, C_1, C_eq_natCast]
    ring

/-- The coefficient of `X ^ (2n)` in the typical product of the polynomial Dougall sum with
`d = X` and `f = g - X`, for `n = k + l`. -/
private lemma coeff_dougall_product (x : R) (k l : ℕ) (g y z : R) :
    (C x * ((ascPochhammer R[X] k).eval X * (ascPochhammer R[X] k).eval (C g - X) *
      ((ascPochhammer R[X] l).eval (C y - X) * (ascPochhammer R[X] l).eval (X + C z)))).coeff
        (2 * (k + l)) = (-1) ^ (k + l) * x := by
  nontriviality R
  obtain ⟨p, hp, hp'⟩ := exists_isMonicOfDegree_ascPochhammer_eval_C_sub_X g k
  obtain ⟨q, hq, hq'⟩ := exists_isMonicOfDegree_ascPochhammer_eval_C_sub_X y l
  have hm := (((isMonicOfDegree_X R).ascPochhammer_eval one_ne_zero k).mul hp).mul
    (hq.mul ((isMonicOfDegree_X_add_one z).ascPochhammer_eval one_ne_zero l))
  rw [show 1 * k + k + (l + 1 * l) = 2 * (k + l) by ring] at hm
  rw [hp', hq', show ∀ u v w w' : R[X], C x * (u * (C ((-1) ^ k) * v) * (C ((-1) ^ l) * w * w')) =
    C ((-1) ^ (k + l) * x) * (u * v * (w * w')) by intros; simp only [C_mul, pow_add]; ring,
    coeff_C_mul, ((isMonicOfDegree_iff _ _).1 hm).2, mul_one]

/-- The coefficient of `X ^ (2n)` in the value of the polynomial Dougall sum with `d = X`. -/
private lemma coeff_dougall_value (x y z : R) (n : ℕ) :
    (C x * ((ascPochhammer R[X] n).eval (C y - X) * (ascPochhammer R[X] n).eval (C z - X))).coeff
      (2 * n) = x := by
  nontriviality R
  obtain ⟨p, hp, hp'⟩ := exists_isMonicOfDegree_ascPochhammer_eval_C_sub_X y n
  obtain ⟨q, hq, hq'⟩ := exists_isMonicOfDegree_ascPochhammer_eval_C_sub_X z n
  have hpq := hp.mul hq
  rw [← two_mul] at hpq
  rw [hp', hq', mul_mul_mul_comm, ← C_mul, neg_one_pow_mul_neg_one_pow, C_1, one_mul, coeff_C_mul,
    ((isMonicOfDegree_iff _ _).1 hpq).2, mul_one]

/-- The coefficient of `X ^ (2n)` in a summand of the polynomial Dougall sum with `d = X` and
`f = g - X`, for `n = k + l`. -/
private lemma coeff_dougallTerm (k l : ℕ) (a b c g : R) :
    (dougallTerm (k + l) (C a) (C b) (C c) X (C g - X) k).coeff (2 * (k + l)) =
      (-1) ^ (k + l) * ((-1) ^ k * ((k + l).choose k : R) * (a + 2 * k) *
        ((ascPochhammer R k).eval a * (ascPochhammer R k).eval b * (ascPochhammer R k).eval c) *
        ((ascPochhammer R l).eval (a + (k + l : ℕ) + 1 + k) *
          (ascPochhammer R l).eval (a - b + 1 + k) *
          (ascPochhammer R l).eval (a - c + 1 + k))) := by
  have hC (m : ℕ) (x : R) : C ((ascPochhammer R m).eval x) = (ascPochhammer R[X] m).eval (C x) := by
    rw [← ascPochhammer_map C, eval_map_apply]
  have hf : C a - (C g - X) + 1 + (k : R[X]) = X + C (a - g + 1 + k) := by
    simp only [C_sub, C_add, C_1, C_eq_natCast]
    ring
  have hd : C a - X + 1 + (k : R[X]) = C (a + 1 + k) - X := by
    simp only [C_add, C_1, C_eq_natCast]
    ring
  have hmul (t A B G P Q Y Z S T U : R[X]) : t * (A * B * G * Y * Z) * (P * Q * S * T * U) =
      t * (A * B * G) * (P * Q * S) * (Y * Z * (T * U)) := by ring
  rw [← coeff_dougall_product _ k l g (a + 1 + k) (a - g + 1 + k), dougallTerm,
    Nat.add_sub_cancel_left, hf, hd, hmul]
  simp only [C_mul, C_pow, C_neg, C_1, hC, C_add, C_sub, C_eq_natCast, C_ofNat]

/-- **Dougall's sum with cleared denominators**: in every commutative ring, if
`2a + 1 = b + c + d + f − n`, then
`∑_{k ≤ n} (−1)ᵏ C(n, k) (a + 2k) (a)ₖ (a + n + 1 + k)ₙ₋ₖ ∏ₓ (x)ₖ (a − x + 1 + k)ₙ₋ₖ`, with `x`
running over `b, c, d, f`, equals
`(−1)ⁿ (a)₂ₙ₊₁ (a − b − c + 1)ₙ (a − b − d + 1)ₙ (a − c − d + 1)ₙ`. Over a field of
characteristic zero where the denominators do not vanish, this is DLMF 16.4.10 multiplied by
`a (a + n + 1)ₙ ∏ₓ (a − x + 1)ₙ`; here no parameter is excluded. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer_dougall (n : ℕ) {a b c d f : R}
    (h : 2 * a + 1 = b + c + d + f - n) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : R) * (a + 2 * k) *
        ((ascPochhammer R k).eval a * (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
          (ascPochhammer R k).eval d * (ascPochhammer R k).eval f) *
        ((ascPochhammer R (n - k)).eval (a + n + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - b + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - c + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - d + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - f + 1 + k)) =
      (-1) ^ n * (ascPochhammer R (2 * n + 1)).eval a * (ascPochhammer R n).eval (a - b - c + 1) *
        (ascPochhammer R n).eval (a - b - d + 1) * (ascPochhammer R n).eval (a - c - d + 1) := by
  simpa only [dougallTerm] using sum_dougallTerm n h

/-- **The terminating Rogers–Dougall sum with cleared denominators**: in every commutative ring,
`∑_{k ≤ n} (−1)ᵏ C(n, k) (a + 2k) (a)ₖ (b)ₖ (c)ₖ (a + n + 1 + k)ₙ₋ₖ (a − b + 1 + k)ₙ₋ₖ
(a − c + 1 + k)ₙ₋ₖ = (a)₂ₙ₊₁ (a − b − c + 1)ₙ`. Over a field of characteristic zero where the
denominators do not vanish, this is DLMF 16.4.9 at `d = −n`, multiplied by
`a (a + n + 1)ₙ (a − b + 1)ₙ (a − c + 1)ₙ`; here no parameter is excluded. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer_rogersDougall (n : ℕ) (a b c : R) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : R) * (a + 2 * k) *
        ((ascPochhammer R k).eval a * (ascPochhammer R k).eval b * (ascPochhammer R k).eval c) *
        ((ascPochhammer R (n - k)).eval (a + n + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - b + 1 + k) *
          (ascPochhammer R (n - k)).eval (a - c + 1 + k)) =
      (ascPochhammer R (2 * n + 1)).eval a * (ascPochhammer R n).eval (a - b - c + 1) := by
  have hC (m : ℕ) (x : R) : (ascPochhammer R[X] m).eval (C x) = C ((ascPochhammer R m).eval x) := by
    rw [← ascPochhammer_map C, eval_map_apply]
  -- the limit `d → ∞`: in Dougall's sum over `R[X]`, with `d = X` and `f = g - X`, compare the
  -- coefficients of `X ^ (2n)`
  set g := 2 * a + 1 + n - b - c with hg
  have h := sum_dougallTerm n (a := C a) (b := C b) (c := C c) (d := X) (f := C g - X) (by
    simp only [hg, C_sub, C_add, C_mul, C_1, C_eq_natCast, C_ofNat]
    ring)
  have hval : (-1) ^ n * (ascPochhammer R[X] (2 * n + 1)).eval (C a) *
      (ascPochhammer R[X] n).eval (C a - C b - C c + 1) *
      (ascPochhammer R[X] n).eval (C a - C b - X + 1) *
      (ascPochhammer R[X] n).eval (C a - C c - X + 1) =
      C ((-1) ^ n * ((ascPochhammer R (2 * n + 1)).eval a *
        (ascPochhammer R n).eval (a - b - c + 1))) *
        ((ascPochhammer R[X] n).eval (C (a - b + 1) - X) *
          (ascPochhammer R[X] n).eval (C (a - c + 1) - X)) := by
    simp only [C_mul, C_pow, C_neg, C_1, ← hC, C_sub, C_add, sub_add_eq_add_sub _ X, mul_assoc]
  have h' := congrArg (fun p : R[X] ↦ p.coeff (2 * n)) (h.trans hval)
  simp only [finsetSum_coeff, coeff_dougall_value] at h'
  rw [← neg_one_pow_mul_neg_one_pow_mul n (_ * _), ← h', mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [coeff_dougallTerm, neg_one_pow_mul_neg_one_pow_mul, Nat.add_sub_cancel_left]

end TauCeti

namespace List

/-- The very-well-poised factor: `a (a/2 + 1)ₖ (a/2 + k)ₙ₋ₖ = (a/2)ₙ (a + 2k)`. -/
private lemma mul_ascPochhammer_eval_half_add_one {K : Type*} [Field K] [NeZero (2 : K)] (a : K)
    {n k : ℕ} (hk : k ≤ n) :
    a * ((ascPochhammer K k).eval (a / 2 + 1) * (ascPochhammer K (n - k)).eval (a / 2 + k)) =
      (ascPochhammer K n).eval (a / 2) * (a + 2 * k) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, (mul_div_cancel₀ a two_ne_zero).symm⟩
  have h := TauCeti.ascPochhammer_succ_eval_left k b
  rw [ascPochhammer_succ_eval] at h
  rw [mul_div_cancel_left₀ b two_ne_zero, TauCeti.ascPochhammer_eval_eq_mul_of_le b hk]
  linear_combination -(2 * (ascPochhammer K (n - k)).eval (b + k)) * h

variable {K : Type*} [Field K] [CharZero K]

/-- A terminating very-well-poised sum with upper parameters `−n, a, a/2 + 1` and `x ∈ l`, and
lower parameters `a/2, a + n + 1` and `a − x + 1` for `x ∈ l`, multiplied by `a` and by its lower
Pochhammer symbols of length `n` except `(a/2)ₙ`. -/
private lemma terminatingSum_veryWellPoised_mul (n : ℕ) (a : K) (l : List K)
    (ha : (ascPochhammer K n).eval (a / 2) ≠ 0) (hn : (ascPochhammer K n).eval (a + n + 1) ≠ 0)
    (hl : (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod ≠ 0) :
    terminatingSum (-(n : K) :: a :: (a / 2 + 1) :: l)
        (a / 2 :: (a + n + 1) :: l.map (a - · + 1)) n *
        (a * ((ascPochhammer K n).eval (a + n + 1) *
          (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod)) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : K) * (a + 2 * k) *
        ((ascPochhammer K k).eval a * (l.map fun x => (ascPochhammer K k).eval x).prod) *
        ((ascPochhammer K (n - k)).eval (a + n + 1 + k) *
          (l.map fun x => (ascPochhammer K (n - k)).eval (a - x + 1 + k)).prod) := by
  have h := terminatingSum_neg_natCast_cons_mul_prod n (a :: (a / 2 + 1) :: l)
    (a / 2 :: (a + n + 1) :: l.map (a - · + 1))
    (by simpa only [map_cons, prod_cons, map_map, Function.comp_def] using
      mul_ne_zero ha (mul_ne_zero hn hl))
  simp only [map_cons, prod_cons, map_map, Function.comp_def] at h
  refine mul_left_cancel₀ ha ?_
  rw [mul_sum]
  calc _ = a * (terminatingSum (-(n : K) :: a :: (a / 2 + 1) :: l)
        (a / 2 :: (a + n + 1) :: l.map (a - · + 1)) n * ((ascPochhammer K n).eval (a / 2) *
          ((ascPochhammer K n).eval (a + n + 1) *
            (l.map fun x => (ascPochhammer K n).eval (a - x + 1)).prod))) := by ring
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      linear_combination ((-1) ^ k * (n.choose k : K) * (ascPochhammer K k).eval a *
        (l.map fun x => (ascPochhammer K k).eval x).prod *
        (ascPochhammer K (n - k)).eval (a + n + 1 + k) *
        (l.map fun x => (ascPochhammer K (n - k)).eval (a - x + 1 + k)).prod) *
        mul_ascPochhammer_eval_half_add_one a (Nat.lt_succ_iff.1 (mem_range.1 hk))

/-- **Dougall's sum of a `2`-balanced very-well-poised `₇F₆`** (DLMF 16.4.10): for `n : ℕ` and
parameters in a field of characteristic zero with `2a + 1 = b + c + d + f − n`, where the
lower Pochhammer symbols `(a/2)ₙ`, `(a + n + 1)ₙ` and `(a − x + 1)ₙ`, for `x = b, c, d, f`, do not
vanish, the terminating sum with upper parameters `a, a/2 + 1, b, c, d, f, −n` and lower parameters
`a/2, a − b + 1, a − c + 1, a − d + 1, a − f + 1, a + n + 1` is
`(a + 1)ₙ (a − b − c + 1)ₙ (a − b − d + 1)ₙ (a − c − d + 1)ₙ
  /((a − b + 1)ₙ (a − c + 1)ₙ (a − d + 1)ₙ (a − b − c − d + 1)ₙ)`.
The balance condition gives `(a − f + 1)ₙ = (−1)ⁿ (a − b − c − d + 1)ₙ`, so the right side has a
nonzero denominator. -/
theorem terminatingSum_dougall_7F6 (n : ℕ) (a b c d f : K)
    (hbal : 2 * a + 1 = b + c + d + f - n)
    (h : (ascPochhammer K n).eval (a / 2) * (ascPochhammer K n).eval (a - b + 1) *
      (ascPochhammer K n).eval (a - c + 1) * (ascPochhammer K n).eval (a - d + 1) *
      (ascPochhammer K n).eval (a - f + 1) * (ascPochhammer K n).eval (a + n + 1) ≠ 0) :
    terminatingSum [a, a / 2 + 1, b, c, d, f, -(n : K)]
        [a / 2, a - b + 1, a - c + 1, a - d + 1, a - f + 1, a + n + 1] n =
      (ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - b - c + 1) *
          (ascPochhammer K n).eval (a - b - d + 1) * (ascPochhammer K n).eval (a - c - d + 1) /
        ((ascPochhammer K n).eval (a - b + 1) * (ascPochhammer K n).eval (a - c + 1) *
          (ascPochhammer K n).eval (a - d + 1) *
          (ascPochhammer K n).eval (a - b - c - d + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hf⟩, hn⟩ := h
  have ha0 : a ≠ 0 := fun h0 => ha (by simp [h0, ascPochhammer_ne_zero_eval_zero, hn0])
  have hrefl := TauCeti.ascPochhammer_eval_neg_sub_add_one (a - b - c - d + 1) n
  rw [show -(a - b - c - d + 1) - n + 1 = a - f + 1 by linear_combination -hbal] at hrefl
  have hg : (ascPochhammer K n).eval (a - b - c - d + 1) ≠ 0 := right_ne_zero_of_mul (hrefl ▸ hf)
  have hS := terminatingSum_veryWellPoised_mul n a [b, c, d, f] ha hn
    (by simp [hb, hc, hd, hf])
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, ← mul_assoc] at hS
  have hD := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_dougall n hbal
  simp only [← mul_assoc] at hD
  rw [hD, hrefl, TauCeti.ascPochhammer_succ_eval_left, two_mul, TauCeti.ascPochhammer_add_eval,
    add_right_comm a 1] at hS
  have hup : [a, a / 2 + 1, b, c, d, f, -(n : K)].Perm [-(n : K), a, a / 2 + 1, b, c, d, f] :=
    perm_append_singleton _ [a, a / 2 + 1, b, c, d, f]
  have hlow : [a - b + 1, a - c + 1, a - d + 1, a - f + 1, a + n + 1].Perm
      [a + n + 1, a - b + 1, a - c + 1, a - d + 1, a - f + 1] :=
    perm_append_singleton _ [a - b + 1, a - c + 1, a - d + 1, a - f + 1]
  rw [hup.terminatingSum_eq (hlow.cons (a / 2)),
    eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hg)]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha0 hn)
    (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := K))))) ?_
  linear_combination hS

/-- **The terminating Rogers–Dougall sum of a very-well-poised `₅F₄`** (DLMF 16.4.9 at `d = −n`):
for `n : ℕ` and parameters in a field of characteristic zero, where the lower Pochhammer symbols
`(a/2)ₙ`, `(a − b + 1)ₙ`, `(a − c + 1)ₙ` and `(a + n + 1)ₙ` do not vanish, the terminating sum with
upper parameters `a, a/2 + 1, b, c, −n` and lower parameters `a/2, a − b + 1, a − c + 1, a + n + 1`
is `(a + 1)ₙ (a − b − c + 1)ₙ/((a − b + 1)ₙ (a − c + 1)ₙ)`. No balance condition is needed. -/
theorem terminatingSum_rogersDougall_5F4 (n : ℕ) (a b c : K)
    (h : (ascPochhammer K n).eval (a / 2) * (ascPochhammer K n).eval (a - b + 1) *
      (ascPochhammer K n).eval (a - c + 1) * (ascPochhammer K n).eval (a + n + 1) ≠ 0) :
    terminatingSum [a, a / 2 + 1, b, c, -(n : K)]
        [a / 2, a - b + 1, a - c + 1, a + n + 1] n =
      (ascPochhammer K n).eval (a + 1) * (ascPochhammer K n).eval (a - b - c + 1) /
        ((ascPochhammer K n).eval (a - b + 1) * (ascPochhammer K n).eval (a - c + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hn⟩ := h
  have ha0 : a ≠ 0 := fun h0 => ha (by simp [h0, ascPochhammer_ne_zero_eval_zero, hn0])
  have hS := terminatingSum_veryWellPoised_mul n a [b, c] ha hn (by simp [hb, hc])
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one, ← mul_assoc] at hS
  have hD := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_rogersDougall n a b c
  simp only [← mul_assoc] at hD
  rw [hD, TauCeti.ascPochhammer_succ_eval_left, two_mul, TauCeti.ascPochhammer_add_eval,
    add_right_comm a 1] at hS
  have hup : [a, a / 2 + 1, b, c, -(n : K)].Perm [-(n : K), a, a / 2 + 1, b, c] :=
    perm_append_singleton _ [a, a / 2 + 1, b, c]
  have hlow : [a - b + 1, a - c + 1, a + n + 1].Perm [a + n + 1, a - b + 1, a - c + 1] :=
    perm_append_singleton _ [a - b + 1, a - c + 1]
  rw [hup.terminatingSum_eq (hlow.cons (a / 2)), eq_div_iff (mul_ne_zero hb hc)]
  refine mul_left_cancel₀ (mul_ne_zero ha0 hn) ?_
  linear_combination hS

end List
