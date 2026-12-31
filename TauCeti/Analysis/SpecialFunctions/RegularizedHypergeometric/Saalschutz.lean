/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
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
* `TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz`: the sum with cleared
  denominators, for all parameters.
* `TauCeti.sum_choose_mul_ascPochhammer_euler`: Euler's transformation of the Gauss series,
  multiplied by a binomial series, as an identity between its coefficients.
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
  rcases m with _ | k
  · simp only [saalTerm, saalCert, Nat.choose_zero_right, ascPochhammer_zero, eval_one,
      Nat.sub_zero, Nat.cast_zero, add_zero, Nat.cast_one, mul_one, one_mul, zero_add, sub_zero,
      ascPochhammer_one, eval_X, ascPochhammer_succ_eval, ← ascPochhammer_eval_succ]
    have h1 : x + 1 + r + s = x + r + s + 1 := by ring
    rw [h1]
    ring
  rcases lt_trichotomy k n with h | rfl | h
  · -- k < n: the main case.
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
    rw [hA, hB, ascPochhammer_succ_eval j x, ← ascPochhammer_eval_succ j x,
      ascPochhammer_succ_eval j (x + r + s + ((k + 1 : ℕ) : R)),
      ← ascPochhammer_eval_succ j (x + r + s + ((k + 1 : ℕ) : R)),
      ascPochhammer_succ_eval (k + 1) r,
      ascPochhammer_succ_eval (k + 1) s, ascPochhammer_succ_eval j (x + 1), hP]
    have hC' : ((k + 1 + j).choose (k + 1) : R) * (k + 1 : ℕ) =
        ((k + 1 + j).choose k : R) * (j + 1 : ℕ) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hC]
    push_cast at hC' ⊢
    linear_combination (ascPochhammer R (k + 1)).eval r * (ascPochhammer R (k + 1)).eval s *
      (ascPochhammer R j).eval (x + 1) *
      (ascPochhammer R j).eval (x + r + s + (k + 1) + 1) * (x + r + s + (k + 1)) * hC'
  · -- k = n: the boundary term.
    simp [saalTerm, saalCert]
  · -- n < k: all terms vanish.
    simp [saalTerm, saalCert, Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans
      (Nat.lt_succ_self k)), Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ h)]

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
    rw [sub_eq_zero.mp hsum, ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
      ascPochhammer_succ_eval, ← ascPochhammer_eval_succ]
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

/-- The reflections `(1 − d − n)ₙ₋ₘ = (−1)ⁿ⁻ᵐ (d + m)ₙ₋ₘ` inside a Pfaff–Saalschütz-type sum:
`(−1)ⁿ ∑_{m ≤ n} C(n, m) (r)ₘ (s)ₘ (1 − d − n)ₙ₋ₘ Xₘ
  = ∑_{m ≤ n} (−1)ᵐ C(n, m) (r)ₘ (s)ₘ (d + m)ₙ₋ₘ Xₘ`. -/
private theorem neg_one_pow_mul_sum_choose_mul_ascPochhammer_one_sub_sub {R : Type*} [CommRing R]
    (n : ℕ) (r s d : R) (X : ℕ → R) :
    (-1) ^ n * ∑ m ∈ range (n + 1), (n.choose m : R) * (ascPochhammer R m).eval r *
        (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval (1 - d - n) * X m =
      ∑ m ∈ range (n + 1), (-1) ^ m * (n.choose m : R) * (ascPochhammer R m).eval r *
        (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval (d + m) * X m := by
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hr := ascPochhammer_eval_one_sub_sub_add (d + m) n m
  rw [show 1 - (d + m) - n + (m : R) = 1 - d - n by ring] at hr
  have hsign : (-1 : R) ^ n = (-1) ^ m * (-1) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [hr, hsign]
  linear_combination ((-1) ^ m * (n.choose m : R) * (ascPochhammer R m).eval r *
    (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval (d + m) * X m) *
    neg_one_pow_mul_neg_one_pow (α := R) (n - m)

/-- **The Pfaff–Saalschütz sum with cleared denominators**: in every commutative ring, if
`d + e = r + s + 1 − n`, then
`∑_{m ≤ n} (−1)ᵐ C(n, m) (r)ₘ (s)ₘ (d + m)ₙ₋ₘ (e + m)ₙ₋ₘ = (−1)ⁿ (d − r)ₙ (d − s)ₙ`.
Over a field where `(d)ₙ (e)ₙ ≠ 0` this is DLMF 16.4.3 multiplied by `(d)ₙ (e)ₙ`; here no
parameter is excluded. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz {R : Type*} [CommRing R] (n : ℕ)
    {r s d e : R} (h : d + e = r + s + 1 - n) :
    ∑ m ∈ range (n + 1), (-1) ^ m * (n.choose m : R) * (ascPochhammer R m).eval r *
        (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval (d + m) *
        (ascPochhammer R (n - m)).eval (e + m) =
      (-1) ^ n * (ascPochhammer R n).eval (d - r) * (ascPochhammer R n).eval (d - s) := by
  have hP := sum_choose_mul_ascPochhammer_saalschutz n (1 - d - n) r s
  -- the balance turns the last argument into `e + m`; the reflections
  -- `(1 − (d − r) − n)ₙ = (−1)ⁿ (d − r)ₙ`, and the same for `s`, give the right side
  have he (m : ℕ) : 1 - d - n + r + s + (m : R) = e + m := by linear_combination -h
  simp only [he] at hP
  rw [show 1 - d - n + r = -(d - r) - n + 1 by ring, show 1 - d - n + s = -(d - s) - n + 1 by ring,
    ascPochhammer_eval_neg_sub_add_one, ascPochhammer_eval_neg_sub_add_one] at hP
  calc _ = (-1) ^ n * ∑ m ∈ range (n + 1), (n.choose m : R) * (ascPochhammer R m).eval r *
        (ascPochhammer R m).eval s * (ascPochhammer R (n - m)).eval (1 - d - n) *
        (ascPochhammer R (n - m)).eval (e + m) :=
        (neg_one_pow_mul_sum_choose_mul_ascPochhammer_one_sub_sub n r s d
          fun m => (ascPochhammer R (n - m)).eval (e + m)).symm
    _ = _ := by
        rw [hP]
        linear_combination ((-1) ^ n * (ascPochhammer R n).eval (d - r) *
          (ascPochhammer R n).eval (d - s)) * neg_one_pow_mul_neg_one_pow (α := R) n

/-- **Euler's transformation in terms of coefficients**: in every commutative ring,
`∑_{k ≤ n} C(n, k) (a)ₖ (b)ₖ (c + k)ₙ₋ₖ (d)ₙ₋ₖ
  = ∑_{k ≤ n} C(n, k) (c − a)ₖ (c − b)ₖ (c + k)ₙ₋ₖ (a + b + d − c)ₙ₋ₖ`.
Over a field of characteristic zero where `(c)ₙ ≠ 0`, division by `(c)ₙ n!` turns this into the
equality of the coefficients of `zⁿ` in
`(1 − z)^(−d) ₂F₁(a, b; c; z) = (1 − z)^(c − a − b − d) ₂F₁(c − a, c − b; c; z)`. -/
theorem sum_choose_mul_ascPochhammer_euler {R : Type*} [CommRing R] (n : ℕ) (a b c d : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (ascPochhammer R k).eval a *
        (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (c + k) *
        (ascPochhammer R (n - k)).eval d =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R k).eval (c - b) * (ascPochhammer R (n - k)).eval (c + k) *
        (ascPochhammer R (n - k)).eval (a + b + d - c) := by
  -- expand `(c - a)ₖ (c - b)ₖ` by the Pfaff–Saalschütz sum, exchange the summations, and evaluate
  -- the inner sum by the Chu–Vandermonde identity
  have hsaal (k : ℕ) : (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      ∑ m ∈ range (k + 1), (k.choose m : R) * (ascPochhammer R m).eval a *
        (ascPochhammer R m).eval b * (ascPochhammer R (k - m)).eval (c - a - b) *
        (ascPochhammer R (k - m)).eval (c + m) := by
    have h := sum_choose_mul_ascPochhammer_saalschutz k (c - a - b) a b
    rw [show c - a - b + a + b = c by ring, show c - a - b + a = c - b by ring,
      show c - a - b + b = c - a by ring] at h
    rw [mul_comm, ← h]
  have hchu (j : ℕ) : (ascPochhammer R j).eval d = ∑ i ∈ range (j + 1), (j.choose i : R) *
      (ascPochhammer R i).eval (c - a - b) * (ascPochhammer R (j - i)).eval (a + b + d - c) := by
    rw [sum_choose_mul_ascPochhammer_eval j (Commute.all _ _)]
    congr 1
    ring
  symm
  calc _ = ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1), (n.choose m : R) *
          (ascPochhammer R m).eval a * (ascPochhammer R m).eval b *
          (ascPochhammer R (n - m)).eval (c + m) * (((n - m).choose (k - m) : R) *
            (ascPochhammer R (k - m)).eval (c - a - b) *
            (ascPochhammer R (n - m - (k - m))).eval (a + b + d - c)) := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mul_assoc (n.choose k : R), hsaal, mul_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun m hm ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have hmk : m ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hm)
        have hch : (n.choose k : R) * k.choose m = n.choose m * (n - m).choose (k - m) := by
          rw [← Nat.cast_mul, Nat.choose_mul hmk, Nat.cast_mul]
        rw [ascPochhammer_eval_add_eq_mul_of_le c hmk hkn, Nat.sub_sub_sub_cancel_right hmk]
        linear_combination (ascPochhammer R m).eval a * (ascPochhammer R m).eval b *
          (ascPochhammer R (k - m)).eval (c - a - b) * (ascPochhammer R (k - m)).eval (c + m) *
          (ascPochhammer R (n - k)).eval (c + k) *
          (ascPochhammer R (n - k)).eval (a + b + d - c) * hch
    _ = _ := by
        rw [sum_comm' (t' := range (n + 1)) (s' := fun m ↦ Ico m (n + 1)) (by
          intro k m; simp only [mem_range, mem_Ico]; omega)]
        refine sum_congr rfl fun m hm ↦ ?_
        rw [hchu, mul_sum, sum_Ico_eq_sum_range,
          Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hm))]
        simp only [Nat.add_sub_cancel_left]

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
  have h := terminatingSum_neg_natCast_cons_mul_prod n [a, b] [c, d]
    (by simpa using mul_ne_zero hc hd)
  simp only [map_cons, map_nil, prod_cons, prod_nil, mul_one] at h
  rw [h, sub_right_comm (1 : K) n c]
  exact (sum_congr rfl fun m _ => by ring).trans
    (TauCeti.neg_one_pow_mul_sum_choose_mul_ascPochhammer_one_sub_sub n a b c
      fun m => (ascPochhammer K (n - m)).eval (d + m)).symm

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
  have key' := congrArg (fun z : K => (-1) ^ n * z) key
  simp only [mul_assoc, TauCeti.mul_neg_one_pow_mul,
    TauCeti.neg_one_pow_mul_neg_one_pow_mul] at key'
  rw [eq_div_iff (mul_ne_zero hc hcd0)]
  linear_combination key'

end List
