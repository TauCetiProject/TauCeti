/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Pfaff–Saalschütz sum

For `n : ℕ` and parameters with `c + d = a + b + 1 − n` (a balanced `₃F₂`), the terminating sum
with upper parameters `−n, a, b` and lower parameters `c, d` is (DLMF 16.4.3)

`∑_{k ≤ n} (−n)ₖ (a)ₖ (b)ₖ/((c)ₖ (d)ₖ k!) = (c − a)ₙ (c − b)ₙ/((c)ₙ (c − a − b)ₙ)`,

in a field of characteristic zero, provided `(c)ₙ ≠ 0` and `(d)ₙ ≠ 0`.

It follows from the polynomial identity, valid in every commutative semiring,

`∑_{m ≤ n} C(n, m) (r)ₘ (s)ₘ (x)ₙ₋ₘ (x + r + s + m)ₙ₋ₘ = (x + r)ₙ (x + s)ₙ`,

at `x = 1 − n − c`, `r = a`, `s = b`, by the reflection `(c)ₘ (1 − n − c)ₙ₋ₘ = (−1)ⁿ⁻ᵐ (c)ₙ`.

## Main results

* `TauCeti.sum_choose_mul_ascPochhammer_saalschutz`: the polynomial form of the sum.
* `List.terminatingSum_saalschutz`: the Pfaff–Saalschütz sum, DLMF 16.4.3.

## Implementation notes

The polynomial identity is proved over commutative rings by induction on `n`, generalizing `x`,
with the telescoping certificate
`G(m + 1) = −C(n, m) (r)ₘ₊₁ (s)ₘ₊₁ (x + 1)ₙ₋ₘ (x + r + s + m + 1)ₙ₋ₘ`, and transferred to
commutative semirings through the polynomial ring over `ℕ`. It is the `q → 1` form of
`sum_qBinom_saalschutz` in `DLMF/QSeries/Saalschutz.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), from which the proof is adapted.

## References

* NIST *Digital Library of Mathematical Functions*, 16.4.3, <https://dlmf.nist.gov/16.4>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 2.2.6.
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

section Polynomial

variable {R : Type*} [CommSemiring R]

/-- The summand of the polynomial Pfaff–Saalschütz sum. -/
private def saalTerm (r s : R) (n : ℕ) (x : R) (m : ℕ) : R :=
  n.choose m * (ascPochhammer R m).eval r * (ascPochhammer R m).eval s *
    (ascPochhammer R (n - m)).eval x * (ascPochhammer R (n - m)).eval (x + r + s + m)

/-- A ring hom commutes with the summand of the polynomial Pfaff–Saalschütz sum. -/
private lemma map_saalTerm {S : Type*} [CommSemiring S] (f : R →+* S) (r s : R) (n : ℕ) (x : R)
    (m : ℕ) : f (saalTerm r s n x m) = saalTerm (f r) (f s) n (f x) m := by
  simp only [saalTerm, map_mul, map_natCast, map_add, ← eval_map_apply, ascPochhammer_map]

end Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- The telescoping certificate of the polynomial Pfaff–Saalschütz sum. -/
private def saalCert (r s : R) (n : ℕ) (x : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(n.choose k * (ascPochhammer R (k + 1)).eval r * (ascPochhammer R (k + 1)).eval s *
      (ascPochhammer R (n - k)).eval (x + 1) *
      (ascPochhammer R (n - k)).eval (x + r + s + (k + 1 : ℕ)))

/-- One step of the recursion in `n`, as a telescoping difference of `saalCert`. -/
private lemma saal_step (r s x : R) (n m : ℕ) :
    saalTerm r s (n + 1) x m - (x + r) * (x + s) * saalTerm r s n (x + 1) m =
      saalCert r s n x (m + 1) - saalCert r s n x m := by
  have hL (y : R) (j : ℕ) :
      (ascPochhammer R (j + 1)).eval y = y * (ascPochhammer R j).eval (y + 1) := by
    rw [add_comm j, ascPochhammer_add_eval, ascPochhammer_one, eval_X, Nat.cast_one]
  rcases m with _ | k
  · simp only [saalTerm, saalCert, Nat.choose_zero_right, ascPochhammer_zero, eval_one,
      Nat.sub_zero, Nat.cast_zero, add_zero, Nat.cast_one, mul_one, one_mul, zero_add, sub_zero,
      ascPochhammer_one, eval_X, hL]
    have h1 : x + 1 + r + s = x + r + s + 1 := by ring
    rw [h1]
    ring
  rcases lt_trichotomy k n with h | rfl | h
  rotate_left
  · simp [saalTerm, saalCert]
  · simp [saalTerm, saalCert, Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans
      (Nat.lt_succ_self k)), Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ h)]
  obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
  have e1 : k + 1 + j + 1 - (k + 1) = j + 1 := by omega
  have e2 : k + 1 + j - (k + 1) = j := by omega
  have e3 : k + 1 + j - k = j + 1 := by omega
  have hC := Nat.choose_succ_right_eq (k + 1 + j) k
  rw [e3] at hC
  have hP := Nat.choose_succ_succ' (k + 1 + j) k
  simp only [saalCert, saalTerm, e1, e2, e3]
  have hA : x + 1 + r + s + ((k + 1 : ℕ) : R) = x + r + s + ((k + 1 : ℕ) : R) + 1 := by ring
  have hB : x + r + s + ((k + 1 + 1 : ℕ) : R) = x + r + s + ((k + 1 : ℕ) : R) + 1 := by
    push_cast; ring
  rw [hA, hB, hL x j, hL (x + r + s + ((k + 1 : ℕ) : R)) j, ascPochhammer_succ_eval (k + 1) r,
    ascPochhammer_succ_eval (k + 1) s, ascPochhammer_succ_eval j (x + 1), hP]
  have hC' : ((k + 1 + j).choose (k + 1) : R) * (k + 1 : ℕ) =
      ((k + 1 + j).choose k : R) * (j + 1 : ℕ) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hC]
  push_cast at hC' ⊢
  linear_combination (ascPochhammer R (k + 1)).eval r * (ascPochhammer R (k + 1)).eval s *
    (ascPochhammer R j).eval (x + 1) *
    (ascPochhammer R j).eval (x + r + s + (k + 1) + 1) * (x + r + s + (k + 1)) * hC'

/-- The polynomial Pfaff–Saalschütz sum over a commutative ring. -/
private lemma sum_saalTerm (r s : R) (n : ℕ) (x : R) :
    ∑ m ∈ range (n + 1), saalTerm r s n x m =
      (ascPochhammer R n).eval (x + r) * (ascPochhammer R n).eval (x + s) := by
  induction n generalizing x with
  | zero => simp [saalTerm]
  | succ n ih =>
    have hsum : ∑ m ∈ range (n + 1 + 1),
        (saalTerm r s (n + 1) x m - (x + r) * (x + s) * saalTerm r s n (x + 1) m) =
          saalCert r s n x (n + 1 + 1) - saalCert r s n x 0 := by
      rw [← sum_range_sub (saalCert r s n x)]
      exact sum_congr rfl fun m _ => saal_step r s x n m
    have hlast : saalTerm r s n (x + 1) (n + 1) = 0 := by simp [saalTerm]
    have hcert : saalCert r s n x (n + 1 + 1) = 0 := by simp [saalCert]
    rw [sum_sub_distrib, ← mul_sum, sum_range_succ (fun m => saalTerm r s n (x + 1) m),
      hlast, add_zero, ih, hcert] at hsum
    have h1 : x + 1 + r = x + r + 1 := by ring
    have h2 : x + 1 + s = x + s + 1 := by ring
    simp only [saalCert, sub_zero, h1, h2] at hsum
    rw [sub_eq_zero.mp hsum, add_comm n 1, ascPochhammer_add_eval, ascPochhammer_add_eval]
    simp only [ascPochhammer_one, eval_X, Nat.cast_one]
    ring

end Ring

/-- **The Pfaff–Saalschütz sum in polynomial form**: in every commutative semiring,
`∑_{m ≤ n} C(n, m) (r)ₘ (s)ₘ (x)ₙ₋ₘ (x + r + s + m)ₙ₋ₘ = (x + r)ₙ (x + s)ₙ`. -/
theorem sum_choose_mul_ascPochhammer_saalschutz {R : Type*} [CommSemiring R] (n : ℕ)
    (x r s : R) :
    ∑ m ∈ range (n + 1), (n.choose m : R) * (ascPochhammer R m).eval r *
        (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval x *
        (ascPochhammer R (n - m)).eval (x + r + s + m) =
      (ascPochhammer R n).eval (x + r) * (ascPochhammer R n).eval (x + s) := by
  -- Transfer from the polynomial ring over `ℤ`, through the one over `ℕ`.
  have hP : ∑ m ∈ range (n + 1), saalTerm (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℕ)
      (MvPolynomial.X 2) n (MvPolynomial.X 0) m =
        (ascPochhammer _ n).eval (MvPolynomial.X 0 + MvPolynomial.X 1) *
          (ascPochhammer _ n).eval (MvPolynomial.X 0 + MvPolynomial.X 2) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa only [map_sum, map_saalTerm, map_mul, map_add, ← eval_map_apply, ascPochhammer_map,
      MvPolynomial.map_X] using sum_saalTerm (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 2) n (MvPolynomial.X 0)
  simpa only [map_sum, map_saalTerm, map_mul, map_add, ← eval_map_apply, ascPochhammer_map,
    MvPolynomial.eval₂Hom_X', saalTerm, map_natCast, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) ![x, r, s]) hP

end TauCeti

namespace List

variable {K : Type*} [Field K] [CharZero K]

/-- The Pfaff–Saalschütz terminating sum, multiplied by `(c)ₙ (d)ₙ`, is the polynomial
Pfaff–Saalschütz sum at `x = 1 − n − c` (with `(d + m)ₙ₋ₘ` in place of `(x + a + b + m)ₙ₋ₘ`),
up to the sign `(−1)ⁿ`. -/
private lemma terminatingSum_mul_eq_sum (n : ℕ) (a b c d : K)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0) :
    terminatingSum [-(n : K), a, b] [c, d] n *
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval d) =
      (-1) ^ n * ∑ m ∈ Finset.range (n + 1), (n.choose m : K) * (ascPochhammer K m).eval a *
        (ascPochhammer K m).eval b * (ascPochhammer K (n - m)).eval (1 - n - c) *
        (ascPochhammer K (n - m)).eval (d + m) := by
  rw [terminatingSum_def, sum_mul, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  -- `(c)ₘ (1 − n − c)ₙ₋ₘ = (−1)ⁿ⁻ᵐ (c)ₙ` and `(d)ₙ = (d)ₘ (d + m)ₙ₋ₘ`
  have hcn := TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub c hmn
  have hsplit (y : K) : (ascPochhammer K n).eval y =
      (ascPochhammer K m).eval y * (ascPochhammer K (n - m)).eval (y + m) := by
    rw [← TauCeti.ascPochhammer_add_eval, Nat.add_sub_cancel' hmn]
  have hcm : (ascPochhammer K m).eval c ≠ 0 := left_ne_zero_of_mul (hsplit c ▸ hc)
  have hdm : (ascPochhammer K m).eval d ≠ 0 := left_ne_zero_of_mul (hsplit d ▸ hd)
  have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hsign : (-1 : K) ^ n = (-1) ^ m * (-1) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hσ : (-1 : K) ^ (n - m) * (-1) ^ (n - m) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one]
  rw [hsplit d, hsign, TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp
  linear_combination (-((n.choose m : K) * (ascPochhammer K m).eval a *
    (ascPochhammer K m).eval b * (ascPochhammer K (n - m)).eval (d + m))) *
      ((-1) ^ (n - m) * hcn + (ascPochhammer K n).eval c * hσ)

/-- **The Pfaff–Saalschütz sum** (DLMF 16.4.3): for `n : ℕ` and parameters in a field of
characteristic zero with `c + d = a + b + 1 − n`, `(c)ₙ ≠ 0` and `(d)ₙ ≠ 0`,
`∑_{k ≤ n} (−n)ₖ (a)ₖ (b)ₖ/((c)ₖ (d)ₖ k!) = (c − a)ₙ (c − b)ₙ/((c)ₙ (c − a − b)ₙ)`.
The balance condition gives `(d)ₙ = (−1)ⁿ (c − a − b)ₙ`, so the right side has a nonzero
denominator. -/
theorem terminatingSum_saalschutz (n : ℕ) (a b c d : K) (hcd : c + d = a + b + 1 - n)
    (hc : (ascPochhammer K n).eval c ≠ 0) (hd : (ascPochhammer K n).eval d ≠ 0) :
    terminatingSum [-(n : K), a, b] [c, d] n =
      (ascPochhammer K n).eval (c - a) * (ascPochhammer K n).eval (c - b) /
        ((ascPochhammer K n).eval c * (ascPochhammer K n).eval (c - a - b)) := by
  -- the reflections `(1 − n − y)ₙ = (−1)ⁿ (y)ₙ`
  have hrefl (y z : K) (hyz : z = -y - n + 1) :
      (ascPochhammer K n).eval z = (-1) ^ n * (ascPochhammer K n).eval y := by
    rw [hyz, TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have hdn := hrefl (c - a - b) d (by linear_combination hcd)
  have hP := TauCeti.sum_choose_mul_ascPochhammer_saalschutz n (1 - n - c) a b
  have hx : 1 - (n : K) - c + a + b = d := by linear_combination -hcd
  rw [hx, hrefl (c - a) (1 - n - c + a) (by ring), hrefl (c - b) (1 - n - c + b) (by ring)] at hP
  have key := terminatingSum_mul_eq_sum n a b c d hc hd
  rw [hP, hdn] at key
  have hcd0 : (ascPochhammer K n).eval (c - a - b) ≠ 0 := right_ne_zero_of_mul (hdn ▸ hd)
  have hσ : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [eq_div_iff (mul_ne_zero hc hcd0)]
  linear_combination (-1 : K) ^ n * key - (terminatingSum [-(n : K), a, b] [c, d] n *
    (ascPochhammer K n).eval c * (ascPochhammer K n).eval (c - a - b) -
      (1 + (-1 : K) ^ n * (-1) ^ n) * (ascPochhammer K n).eval (c - a) *
        (ascPochhammer K n).eval (c - b)) * hσ

end List
