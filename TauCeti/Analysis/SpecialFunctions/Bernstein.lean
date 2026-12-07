/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The rate of convergence of the Bernstein polynomials

Mathlib proves that the Bernstein approximations `Bₙ f` of a continuous function `f` on `[0, 1]`
converge uniformly to `f` (`bernsteinApproximation_uniform`). This file makes that quantitative
with Popoviciu's estimate `‖Bₙ f - f‖ ≤ (3/2) ω(f, 1/√n)` for `n ≥ 1`, where `ω` is the modulus
of continuity `TauCeti.modulusOfContinuity`.

The proof bounds `|f (k/n) - f x|` by `(1 + √n |x - k/n|) ω(f, 1/√n)`, sums against the
Bernstein basis, which is a probability distribution on the nodes `k/n`, and bounds the first
absolute moment `∑ₖ |x - k/n| bₙₖ(x)` by the square root of the variance `x (1 - x)/n ≤ 1/(4n)`.

## Main declarations

* `TauCeti.sum_dist_mul_bernstein_le`: the first absolute moment of the Bernstein basis is at
  most `1/(2√n)`.
* `TauCeti.norm_bernsteinApproximation_sub_le`: Popoviciu's estimate.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), Theorem 3.6.1.
* Tiberiu Popoviciu, *Sur l'approximation des fonctions convexes d'ordre supérieur*,
  Mathematica (Cluj) 10 (1935), 49–54.
-/

public section

open scoped unitInterval

namespace TauCeti

/-- The first absolute moment of the Bernstein basis about `x` is at most `1/(2√n)`:
`∑ₖ |k/n - x| bₙₖ(x) ≤ 1/(2√n)`. It is the square root of the bound `1/(4n)` on the variance
`bernstein.variance`. -/
theorem sum_dist_mul_bernstein_le {n : ℕ} (hn : n ≠ 0) (x : I) :
    ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x ≤ 1 / (2 * √n) := by
  set S := ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg dist_nonneg bernstein_nonneg
  -- Cauchy–Schwarz with the weights `bₙₖ(x)`, which sum to `1`.
  have hCS : S ^ 2 ≤ (x : ℝ) * (1 - x) / n := by
    rw [← bernstein.variance hn x, ← one_mul (∑ k : Fin (n + 1), _),
      ← bernstein.probability n x]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ bernstein_nonneg)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) bernstein_nonneg) fun k _ ↦ le_of_eq ?_
    rw [Subtype.dist_eq, Real.dist_eq, mul_pow, sq_abs]
    ring
  have hx : (x : ℝ) * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
  have hn' : (0 : ℝ) < n := by positivity
  have hsq : S ^ 2 ≤ (1 / (2 * √n)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn'.le]
    calc S ^ 2 ≤ (x : ℝ) * (1 - x) / n := hCS
      _ ≤ 1 / 4 / n := by gcongr
      _ = 1 ^ 2 / (2 ^ 2 * n) := by ring
  exact (sq_le_sq₀ hS (by positivity)).1 hsq

/-- **Popoviciu's estimate** for the rate of the Bernstein polynomials: for `f` continuous on
`[0, 1]` and `n ≥ 1`, `‖Bₙ f - f‖ ≤ (3/2) ω(f, 1/√n)`. -/
theorem norm_bernsteinApproximation_sub_le (f : C(I, ℝ)) {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinApproximation n f - f‖ ≤ 3 / 2 * modulusOfContinuity f (1 / √n) := by
  have hω := modulusOfContinuity_nonneg f (1 / √n)
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  -- Each node contributes at most `(1 + √n |x - k/n|) ω(f, 1/√n)`.
  have hterm (k : Fin (n + 1)) : dist (f (bernstein.z k)) (f x) ≤
      (1 + √n * dist (bernstein.z k) x) * modulusOfContinuity f (1 / √n) := by
    refine (dist_le_modulusOfContinuity f (le_of_eq ?_)).trans
      (modulusOfContinuity_mul_le (convex_Icc 0 1) f (by positivity) _)
    field_simp
  have hsum : bernsteinApproximation n f x - f x =
      ∑ k : Fin (n + 1), bernstein n k x * (f (bernstein.z k) - f x) := by
    simp only [bernsteinApproximation.apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, bernstein.probability, one_mul]
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hsum]
  calc |∑ k : Fin (n + 1), bernstein n k x * (f (bernstein.z k) - f x)|
      ≤ ∑ k : Fin (n + 1), bernstein n k x * dist (f (bernstein.z k)) (f x) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg bernstein_nonneg, Real.dist_eq]
    _ ≤ ∑ k : Fin (n + 1), bernstein n k x *
          ((1 + √n * dist (bernstein.z k) x) * modulusOfContinuity f (1 / √n)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) bernstein_nonneg
    _ = ∑ k : Fin (n + 1), (bernstein n k x * modulusOfContinuity f (1 / √n) +
          √n * modulusOfContinuity f (1 / √n) * (dist (bernstein.z k) x * bernstein n k x)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 + √n * ∑ k : Fin (n + 1), dist (bernstein.z k) x * bernstein n k x) *
          modulusOfContinuity f (1 / √n) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, bernstein.probability]
        ring
    _ ≤ 3 / 2 * modulusOfContinuity f (1 / √n) := by
        have h := mul_le_mul_of_nonneg_left (sum_dist_mul_bernstein_le hn x) hsqrt.le
        rw [show √(n : ℝ) * (1 / (2 * √n)) = 1 / 2 by field_simp] at h
        gcongr
        linarith

end TauCeti
