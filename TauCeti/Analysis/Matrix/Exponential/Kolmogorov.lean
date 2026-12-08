/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Uniqueness for the Kolmogorov forward and backward equations

For a real square matrix `Q`, the transition matrices `P(t) = exp (t • Q)` of a continuous-time
Markov chain solve the forward equation `P' = P Q` and the backward equation `P' = Q P` with
`P(0) = 1`. This file proves that they are the only solutions on `[0, ∞)`: a matrix function `P`
with `P 0 = 1` whose entries have, at every time `t ≥ 0`, derivative within `[0, ∞)` equal to the
corresponding entry of `P t * Q` (or of `Q * P t`) is `exp (t • Q)` at every time `t ≥ 0`.

No hypothesis on `Q` is needed: the statements hold for every square matrix, not only for
Q-matrices, and the entries may lie in any complete normed `ℝ`-algebra, for instance `ℝ` or
`ℂ`. Time is real. The derivatives are entrywise, so no norm on matrices is chosen. At `t = 0`
the derivative is one-sided. The derivative must be taken within `[0, ∞)`, and not only within
`[t, ∞)`: for `Q = 0`, the function equal to `1` on `[0, 1)` and to `2 • 1` on `[1, ∞)` has right
derivative `0 = P t * Q` at every time, but it is not constant.

## Main statements

* `Matrix.eq_exp_smul_of_backward`: uniqueness for the backward equation `P' = Q P`.
* `Matrix.eq_exp_smul_of_forward`: uniqueness for the forward equation `P' = P Q`.

## Proof

For the backward equation, every entry of `R s = exp (s • -Q) * P s` has right derivative
`(exp (s • -Q) * -Q * P s + exp (s • -Q) * (Q * P s)) i j = 0` within `[0, ∞)`, so it is constant
on `[0, ∞)` (`constant_of_has_deriv_right_zero`). Hence `R t = R 0 = 1`, and
`P t = exp (t • Q) * R t = exp (t • Q)`. For the forward equation the same argument applies to
`P s * exp (s • -Q)`, since `Q` commutes with `exp (s • -Q)`.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 20.1, equation (20.7), for the forward and backward
  equations.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapters 2 and 3, for the
  forward and backward equations.
-/

public section

open NormedSpace Set

namespace Matrix

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- A matrix function equal to `1` at `0`, whose entries have derivative `0` within `[0, ∞)` at
every time `t ≥ 0`, is `1` at every time `t ≥ 0`. -/
private theorem eq_one_of_hasDerivWithinAt_zero {S E : Type*} [DecidableEq S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [One E] {R : ℝ → Matrix S S E} (h0 : R 0 = 1)
    (hR : ∀ t, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun s => R s i j) 0 (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : R t = 1 := by
  ext i j
  have hconst := constant_of_has_deriv_right_zero (f := fun s => R s i j)
    (fun s hs => (hR s hs.1 i j).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hR s hs.1 i j).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  rw [hconst, h0]

variable {S 𝔸 : Type*} [Fintype S] [DecidableEq S]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Uniqueness for the Kolmogorov backward equation.** A matrix function with `P 0 = 1`
whose entries have, at every time `t ≥ 0`, derivative within `[0, ∞)` equal to the entries of
`Q * P t` is `exp (t • Q)` at every time `t ≥ 0`. -/
theorem eq_exp_smul_of_backward (Q : Matrix S S 𝔸) (P : ℝ → Matrix S S 𝔸) (h0 : P 0 = 1)
    (hP : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun s => P s i j) ((Q * P t) i j) (Ici 0) t) :
    ∀ t, 0 ≤ t → P t = exp (t • Q) := by
  -- Every entry of `exp (s • -Q) * P s` has right derivative `0` on `[0, ∞)`.
  have hR (t : ℝ) (ht : 0 ≤ t) (i j : S) :
      HasDerivWithinAt (fun s => (exp (s • -Q) * P s) i j) 0 (Ici 0) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_exp_smul_apply (-Q) i k t).hasDerivWithinAt.fun_mul (hP t ht k j)
    have key : exp (t • -Q) * -Q * P t + exp (t • -Q) * (Q * P t) = 0 := by
      rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel]
    have hkey : (exp (t • -Q) * -Q * P t) i j + (exp (t • -Q) * (Q * P t)) i j = 0 := by
      rw [← Matrix.add_apply, key, Matrix.zero_apply]
    simp only [Matrix.mul_apply]
    exact h.congr_deriv (by simpa only [Matrix.mul_apply, Finset.sum_add_distrib] using hkey)
  intro t ht
  have h1 := eq_one_of_hasDerivWithinAt_zero (R := fun s => exp (s • -Q) * P s)
    (by rw [zero_smul, exp_zero, h0, Matrix.one_mul]) hR ht
  calc P t = exp (t • Q) * (exp (-(t • Q)) * P t) := (exp_mul_exp_neg_mul _ _).symm
    _ = exp (t • Q) := by rw [← smul_neg, h1, Matrix.mul_one]

/-- **Uniqueness for the Kolmogorov forward equation.** A matrix function with `P 0 = 1`
whose entries have, at every time `t ≥ 0`, derivative within `[0, ∞)` equal to the entries of
`P t * Q` is `exp (t • Q)` at every time `t ≥ 0`. -/
theorem eq_exp_smul_of_forward (Q : Matrix S S 𝔸) (P : ℝ → Matrix S S 𝔸) (h0 : P 0 = 1)
    (hP : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun s => P s i j) ((P t * Q) i j) (Ici 0) t) :
    ∀ t, 0 ≤ t → P t = exp (t • Q) := by
  -- Every entry of `P s * exp (s • -Q)` has right derivative `0` on `[0, ∞)`.
  have hR (t : ℝ) (ht : 0 ≤ t) (i j : S) :
      HasDerivWithinAt (fun s => (P s * exp (s • -Q)) i j) 0 (Ici 0) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
      (hP t ht i k).fun_mul (hasDerivAt_exp_smul_apply (-Q) k j t).hasDerivWithinAt
    have hc : Commute Q (exp (t • -Q)) := ((Commute.refl Q).neg_right.smul_right t).exp_right
    have key : P t * Q * exp (t • -Q) + P t * (exp (t • -Q) * -Q) = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_neg, ← hc.eq, ← Matrix.mul_assoc, add_neg_cancel]
    have hkey : (P t * Q * exp (t • -Q)) i j + (P t * (exp (t • -Q) * -Q)) i j = 0 := by
      rw [← Matrix.add_apply, key, Matrix.zero_apply]
    simp only [Matrix.mul_apply]
    exact h.congr_deriv (by simpa only [Matrix.mul_apply, Finset.sum_add_distrib] using hkey)
  intro t ht
  have h1 := eq_one_of_hasDerivWithinAt_zero (R := fun s => P s * exp (s • -Q))
    (by rw [zero_smul, exp_zero, h0, Matrix.one_mul]) hR ht
  calc P t = P t * exp (-(t • Q)) * exp (t • Q) := by
        rw [Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
    _ = exp (t • Q) := by rw [← smul_neg, h1, Matrix.one_mul]

end Matrix
