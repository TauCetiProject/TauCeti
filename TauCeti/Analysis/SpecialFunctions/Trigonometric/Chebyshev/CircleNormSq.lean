/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The squared modulus of a real polynomial on a circle

Let `f` be a real polynomial of degree at most `d` and `ρ` a real number. On the circle
`z = ρ e^{iθ}` the squared modulus `|f(z)|² = f(z) f(conj z)` is a real polynomial of degree at most
`d` in `cos θ`: with `f = ∑ⱼ cⱼ Xʲ`,

`|f(ρ e^{iθ})|² = ∑ⱼ ∑ₖ cⱼ cₖ ρ^(j + k) cos ((j - k) θ) = ∑ⱼ ∑ₖ cⱼ cₖ ρ^(j + k) T_(j - k)(cos θ)`.

This is Newman's observation in the proof of Meinardus's asymptotics: for a real rational function
`r = p / q` of type `(m, n)`, the function `x ↦ |r(z)|²` with `z = e^{iθ} / 2`, `x = cos θ`, is a
real rational function of `x` of type `(m, n)`.

## Main statements

* `Polynomial.exists_natDegree_le_and_eval_cos_eq_norm_aeval_sq`: the squared modulus of a real
  polynomial on the circle of radius `ρ` is a real polynomial of no larger degree in `cos θ`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5A, p. 138.
-/

public section

open Complex Finset

namespace Polynomial

/-- **The squared modulus of a real polynomial on a circle**: for a real polynomial `f` and a real
radius `ρ` there is a real polynomial `S` of degree at most that of `f` with
`S(cos θ) = |f(ρ e^{iθ})|²` for every real `θ`. -/
theorem exists_natDegree_le_and_eval_cos_eq_norm_aeval_sq (f : ℝ[X]) (ρ : ℝ) :
    ∃ S : ℝ[X], S.natDegree ≤ f.natDegree ∧ ∀ θ : ℝ,
      S.eval (Real.cos θ) = ‖aeval (ρ * exp (θ * I)) f‖ ^ 2 := by
  set d := f.natDegree
  let S : ℝ[X] := ∑ j ∈ range (d + 1), ∑ k ∈ range (d + 1),
    C (f.coeff j * f.coeff k * ρ ^ (j + k)) * Chebyshev.T ℝ ((j : ℤ) - k)
  refine ⟨S, ?_, fun θ ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
    omega
  -- the squared modulus as a double sum of `cⱼ cₖ ρ^(j + k) e^{i (j - k) θ}`
  have hz (j k : ℕ) : (ρ * exp (θ * I) : ℂ) ^ j * (starRingEnd ℂ) (ρ * exp (θ * I)) ^ k =
      ((ρ ^ (j + k) : ℝ) : ℂ) * exp ((((j : ℤ) - k : ℤ) * θ : ℝ) * I) := by
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_pow, mul_pow,
      ← exp_natCast_mul, ← exp_natCast_mul, mul_mul_mul_comm, ← pow_add, ← exp_add]
    push_cast
    congr 2
    ring
  have hsq : ‖aeval (ρ * exp (θ * I)) f‖ ^ 2 = ∑ j ∈ range (d + 1), ∑ k ∈ range (d + 1),
      f.coeff j * f.coeff k * ρ ^ (j + k) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) := by
    have hw : aeval (ρ * exp (θ * I)) f * (starRingEnd ℂ) (aeval (ρ * exp (θ * I)) f) =
        ∑ j ∈ range (d + 1), ∑ k ∈ range (d + 1),
        ((f.coeff j * f.coeff k : ℝ) : ℂ) * (((ρ ^ (j + k) : ℝ) : ℂ) *
          exp ((((j : ℤ) - k : ℤ) * θ : ℝ) * I)) := by
      rw [aeval_eq_sum_range, map_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
      rw [← hz, Complex.real_smul, Complex.real_smul, map_mul, conj_ofReal, map_pow]
      push_cast
      ring
    rw [← normSq_eq_norm_sq, ← ofReal_re (normSq _), ← mul_conj, hw, re_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [re_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re]
    ring
  rw [hsq]
  simp only [S, eval_finsetSum, eval_mul, eval_C, Chebyshev.T_real_cos]

end Polynomial
