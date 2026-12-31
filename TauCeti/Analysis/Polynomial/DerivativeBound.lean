/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TrigPoly
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.LagrangeBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.SecondKind.Bound

/-!
# The inequalities of Bernstein and Markov

These inequalities bound the derivative of a polynomial by the polynomial itself.

* *Bernstein's inequality for trigonometric polynomials*: if `|t| ≤ M` on `ℝ` for a real
  trigonometric polynomial `t` of degree at most `n`, then `|t′| ≤ n M` on `ℝ`.
* *Bernstein's inequality for algebraic polynomials*: if `p` has degree at most `n` and `|p| ≤ M`
  on `[-1, 1]`, then `√(1 - x²) |p′(x)| ≤ n M`.
* *Markov's inequality*: under the same hypotheses `|p′| ≤ n² M` on `[-1, 1]`. By an affine change
  of variable, `(b - a) |p′| ≤ 2 n² M` on `[a, b]` when `|p| ≤ M` there.

All three rest on *Schur's inequality*: if `q` has degree at most `n` and `√(1 - x²) |q(x)| ≤ M`,
then `|q| ≤ (n + 1) M` on `[-1, 1]`. Between the extreme zeros of `T (n + 1)` the weight
`√(1 - x²)` is at least `1 / (n + 1)`. Outside them `q` is compared with the Chebyshev polynomial
`U n` of the second kind, by Lagrange interpolation at the zeros of `T (n + 1)`
(`Polynomial.abs_eval_le_mul_abs_eval_U_of_forall_chebyshevRoot`).

For a trigonometric polynomial `t` and a point `x`, the odd part of `θ ↦ t(x + θ)` is
`sin θ · q(cos θ)` for a polynomial `q` of degree less than `n` with `q(1) = t′(x)`, so Schur's
inequality for `q` at the point `1` is Bernstein's inequality for `t` at `x`. The algebraic form
follows by the substitution `x = cos θ`, and Markov's inequality is Schur's inequality for the
derivative, whose hypothesis is the algebraic form of Bernstein's inequality.

## Main statements

* `Polynomial.abs_eval_le_of_sqrt_one_sub_sq_mul_abs_eval_le`: Schur's inequality.
* `TauCeti.abs_deriv_trigPoly_le`, `TauCeti.abs_iteratedDeriv_trigPoly_le`: Bernstein's inequality
  for trigonometric polynomials, for the first and for higher derivatives.
* `Polynomial.sqrt_one_sub_sq_mul_abs_eval_derivative_le`: Bernstein's inequality for algebraic
  polynomials.
* `Polynomial.abs_eval_derivative_le_sq_mul`: Markov's inequality.
* `Polynomial.sub_mul_abs_eval_derivative_le`: Markov's inequality on an interval `[a, b]`.

## References

* A. Shadrin, *Twelve proofs of the Markov inequality*, in *Approximation Theory: a volume dedicated
  to Borislav Bojanov*, Marin Drinov Academic Publishing House, Sofia, 2004, §4.1: inequalities
  (4.1)–(4.3), Theorem 4.1 and I. Schur's proof.
* Q. Sun, *Elementary Approximation Theory*, lecture notes, 2011, Theorem 2.1.1, for the
  trigonometric form, there with a different proof.
* [Tau Ceti PR #55312](https://github.com/TauCetiProject/TauCeti/pull/55312) by Vilin97 (closed,
  unmerged), an earlier formalization of these inequalities, for the plan of the proof: the
  reduction to Schur's inequality and the comparison with `U n`.
-/

public section

open Finset Real

namespace Polynomial

open Polynomial.Chebyshev TauCeti

/-- Between the extreme zeros `± cos (π / (2 (n + 1)))` of `T (n + 1)`, the weight `√(1 - x²)` is
at least `1 / (n + 1)`. -/
private theorem inv_le_sqrt_one_sub_sq {n : ℕ} {x : ℝ} (hx : |x| ≤ chebyshevRoot (n + 1) 0) :
    ((n : ℝ) + 1)⁻¹ ≤ √(1 - x ^ 2) := by
  set α := π / (2 * ((n : ℝ) + 1)) with hα
  have hroot : chebyshevRoot (n + 1) 0 = cos α := by simp [hα]
  have hα₀ : 0 ≤ α := by positivity
  have hα₁ : α ≤ π / 2 := by
    rw [hα]
    gcongr
    linarith [n.cast_nonneg (α := ℝ)]
  calc ((n : ℝ) + 1)⁻¹ = 2 / π * α := by rw [hα]; field_simp
    _ ≤ sin α := mul_le_sin hα₀ hα₁
    _ ≤ |sin α| := le_abs_self _
    _ = √(1 - cos α ^ 2) := abs_sin_eq_sqrt_one_sub_cos_sq α
    _ ≤ √(1 - x ^ 2) := by
      rw [← hroot, ← sq_abs x]
      gcongr

/-- **Schur's inequality.** If `p` has degree at most `n` and `√(1 - t²) |p(t)| ≤ M` for all `t`
between the extreme zeros `± cos (π / (2 (n + 1)))` of `T (n + 1)`, then `|p| ≤ (n + 1) M` on
`[-1, 1]`. -/
theorem abs_eval_le_of_sqrt_one_sub_sq_mul_abs_eval_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : ∀ t, |t| ≤ chebyshevRoot (n + 1) 0 → √(1 - t ^ 2) * |p.eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ (n + 1) * M := by
  have hn : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  rcases le_total |x| (chebyshevRoot (n + 1) 0) with hxr | hxr
  · rw [← inv_mul_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_right (inv_le_sqrt_one_sub_sq hxr) (abs_nonneg _)).trans (hM x hxr)
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ √(1 - chebyshevRoot (n + 1) 0 ^ 2) * _).trans
    (hM _ (abs_chebyshevRoot_le_chebyshevRoot_zero _ 0))
  have hnode : ∀ i < n + 1, |p.eval (chebyshevRoot (n + 1) i)| ≤
      M * |(U ℝ n).eval (chebyshevRoot (n + 1) i)| := fun i _ ↦ by
    -- At the zeros of `T (n + 1)` the weight is `|U n|⁻¹`.
    have hU : √(1 - chebyshevRoot (n + 1) i ^ 2) *
        |(U ℝ n).eval (chebyshevRoot (n + 1) i)| = 1 := by
      have h := congrArg abs (eval_U_real_chebyshevRoot_mul_sin n i)
      rwa [abs_mul, abs_sin_eq_sqrt_one_sub_cos_sq, ← chebyshevRoot_def, abs_neg_one_pow,
        mul_comm] at h
    calc |p.eval (chebyshevRoot (n + 1) i)|
        = √(1 - chebyshevRoot (n + 1) i ^ 2) * |p.eval (chebyshevRoot (n + 1) i)| *
            |(U ℝ n).eval (chebyshevRoot (n + 1) i)| := by
          rw [mul_right_comm, hU, one_mul]
      _ ≤ _ := by
          gcongr
          exact hM _ (abs_chebyshevRoot_le_chebyshevRoot_zero _ i)
  calc |p.eval x| ≤ M * |(U ℝ n).eval x| :=
        abs_eval_le_mul_abs_eval_U_of_forall_chebyshevRoot hp hnode hxr
    _ ≤ M * (n + 1) := by
        gcongr
        simpa [abs_of_pos hn] using abs_eval_U_real_le n (abs_le.mpr hx)
    _ = (n + 1) * M := mul_comm _ _

end Polynomial

namespace TauCeti

open Polynomial.Chebyshev in
/-- **Bernstein's inequality for trigonometric polynomials.** If a real trigonometric polynomial
of degree at most `n` is bounded in absolute value by `M`, then its derivative is bounded in
absolute value by `n M`. -/
theorem abs_deriv_trigPoly_le (n : ℕ) (a b : ℕ → ℝ) {M : ℝ} (hM : ∀ θ, |trigPoly n a b θ| ≤ M)
    (x : ℝ) : |deriv (trigPoly n a b) x| ≤ n * M := by
  rcases n with _ | n
  · simp
  -- The sine coefficients of `θ ↦ t(x + θ)`, and the polynomial `q` with
  -- `sin θ · q(cos θ) = (t(x + θ) - t(x - θ)) / 2`.
  set c : ℕ → ℝ := fun k ↦ b k * cos (k * x) - a k * sin (k * x) with hc
  set q := ∑ k ∈ range (n + 1), Polynomial.C (c (k + 1)) * U ℝ k with hq
  have hdeg : q.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      (by simpa [natDegree_U_natCast] using mem_range_succ_iff.mp hk)
  have hodd (θ : ℝ) : |q.eval (cos θ) * sin θ| ≤ M := by
    have h := trigPoly_sub_trigPoly_neg (n + 1)
      (fun k ↦ a k * cos (k * x) + b k * sin (k * x)) c θ
    rw [← trigPoly_apply_add, ← trigPoly_apply_add] at h
    rw [hq, eval_cos_sum_U_mul_sin, abs_le]
    constructor <;> linarith [abs_le.mp (hM (x + θ)), abs_le.mp (hM (x + -θ))]
  have hone : deriv (trigPoly (n + 1) a b) x = q.eval 1 := by
    rw [deriv_trigPoly, trigPoly_def, sum_range_succ', hq, Polynomial.eval_finsetSum]
    simp only [Nat.cast_zero, zero_mul, neg_zero, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hc, Polynomial.eval_mul, Polynomial.eval_C, U_eval_one]
    push_cast
    ring
  rw [hone, Nat.cast_succ]
  refine Polynomial.abs_eval_le_of_sqrt_one_sub_sq_mul_abs_eval_le hdeg (fun t ht ↦ ?_) (by simp)
  have ht' := abs_le.mp (ht.trans (chebyshevRoot_mem_Icc _ _).2)
  have h := hodd (arccos t)
  rwa [cos_arccos ht'.1 ht'.2, sin_arccos, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_comm] at h

/-- **Bernstein's inequality for higher derivatives.** If a real trigonometric polynomial of degree
at most `n` is bounded in absolute value by `M`, then its `m`-th derivative is bounded in absolute
value by `n ^ m * M`. -/
theorem abs_iteratedDeriv_trigPoly_le (m n : ℕ) (a b : ℕ → ℝ) {M : ℝ}
    (hM : ∀ θ, |trigPoly n a b θ| ≤ M) (x : ℝ) :
    |iteratedDeriv m (trigPoly n a b) x| ≤ (n : ℝ) ^ m * M := by
  induction m generalizing a b M with
  | zero => simpa using hM x
  | succ m ih =>
    rw [iteratedDeriv_succ', deriv_trigPoly, pow_succ, mul_assoc]
    exact ih _ _ fun θ ↦ by simpa using abs_deriv_trigPoly_le n a b hM θ

end TauCeti

namespace Polynomial

open TauCeti

/-- **Bernstein's inequality for algebraic polynomials.** If `p` has degree at most `n` and
`|p| ≤ M` on `[-1, 1]`, then `√(1 - x²) |p′(x)| ≤ n M`. For `x` outside `[-1, 1]` the left-hand side
is `0`, by the convention for the square root of a negative number. -/
theorem sqrt_one_sub_sq_mul_abs_eval_derivative_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) (x : ℝ) :
    √(1 - x ^ 2) * |p.derivative.eval x| ≤ n * M := by
  rcases le_or_gt |x| 1 with hx | hx
  · obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
    set a := chebyshevCoeff fun y ↦ p.eval y
    have ht : trigPoly n a 0 = fun θ ↦ p.eval (cos θ) := by
      ext θ
      rw [trigPoly_zero_right, eval_cos_eq_cosinePolynomial hp]
    have h := abs_deriv_trigPoly_le n a 0 (fun θ ↦ by rw [ht]; exact hM _ (cos_mem_Icc θ))
      (arccos x)
    have hd : HasDerivAt (fun θ ↦ p.eval (cos θ))
        (p.derivative.eval (cos (arccos x)) * -sin (arccos x)) (arccos x) :=
      (p.hasDerivAt _).comp _ (hasDerivAt_cos _)
    rw [ht, hd.deriv, cos_arccos hx₀ hx₁, sin_arccos, mul_neg, abs_neg, abs_mul,
      abs_of_nonneg (sqrt_nonneg _), mul_comm] at h
    exact h
  · have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
    rw [sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs x]), zero_mul]
    positivity

/-- **Markov's inequality.** If `p` has degree at most `n` and `|p| ≤ M` on `[-1, 1]`, then
`|p′| ≤ n² M` on `[-1, 1]`. -/
theorem abs_eval_derivative_le_sq_mul {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  rcases n with _ | n
  · simp [derivative_of_natDegree_zero (Nat.le_zero.mp hp)]
  have h := abs_eval_le_of_sqrt_one_sub_sq_mul_abs_eval_le (p := derivative p) (n := n)
    ((natDegree_derivative_le p).trans (by omega))
    (fun t _ ↦ sqrt_one_sub_sq_mul_abs_eval_derivative_le hp hM t) hx
  calc |p.derivative.eval x| ≤ (n + 1) * ((n + 1 : ℕ) * M) := h
    _ = ((n + 1 : ℕ) : ℝ) ^ 2 * M := by push_cast; ring

/-- **Markov's inequality on an interval.** If `p` has degree at most `n` and `|p| ≤ M` on `[a, b]`,
then `(b - a) |p′| ≤ 2 n² M` on `[a, b]`. -/
theorem sub_mul_abs_eval_derivative_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {a b M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (b - a) * |p.derivative.eval x| ≤ 2 * (n : ℝ) ^ 2 * M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · rw [sub_self, zero_mul]
    positivity
  have hba : 0 < b - a := sub_pos.2 hab
  -- Pull `p` back along the affine map that takes `[-1, 1]` to `[a, b]`.
  set q := p.comp (C ((b - a) / 2) * X + C ((a + b) / 2)) with hq
  have hqd : q.natDegree ≤ n :=
    (natDegree_comp_le_of_natDegree_le_one natDegree_linear_le).trans hp
  have himg : (fun t ↦ (b - a) / 2 * t + (a + b) / 2) '' Set.Icc (-1) 1 = Set.Icc a b := by
    rw [Set.image_affine_Icc (half_pos hba)]
    congr 1 <;> ring
  have hqM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M := fun t ht ↦ by
    simpa [hq] using hM _ (himg ▸ Set.mem_image_of_mem _ ht)
  obtain ⟨t, ht, rfl⟩ := himg.symm ▸ hx
  have h := abs_eval_derivative_le_sq_mul hqd hqM ht
  have hd : q.derivative.eval t =
      (b - a) / 2 * p.derivative.eval ((b - a) / 2 * t + (a + b) / 2) := by
    simp [hq, derivative_comp]
  rw [hd, abs_mul, abs_of_pos (half_pos hba)] at h
  linarith

end Polynomial
