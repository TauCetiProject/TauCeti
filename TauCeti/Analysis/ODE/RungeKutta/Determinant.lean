/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.EulerHomogeneous
import TauCeti.Analysis.SpecialFunctions.Exp.ExponentialPolynomial

/-!
# Runge–Kutta methods do not conserve the determinant

For a matrix differential equation `Y' = A₀ Y` with trace-free `A₀`, the determinant of the exact
solution is constant (Liouville). No consistent Runge–Kutta method conserves it in dimension
`n ≥ 3`: there are a trace-free `A₀`, a step size, a starting value and a stage vector whose
step changes the determinant (`TauCeti.ButcherTableau.exists_det_step_ne`).

The proof takes `A₀ = diag d` with `∑ d_r = 0`, `h = 1` and `Y₀ = 1`. Where `det (1 - d_r A) ≠ 0`
for every `r`, the stage equations have a diagonal solution and the step is
`diag (R(d_r))`, where `R(z) = 1 + z bᵀ (1 - z A)⁻¹ 𝟙 = P(z) / Q(z)` is the stability function,
with `Q(z) = det (1 - z A)` (Mathlib's `Matrix.charpolyRev`) and `P` a polynomial. If the
determinant `∏ R(d_r)` were always `1`, then `d = (t, t, -2t, 0, …)` and `(2t, -2t, 0, …)` would
give `R(2t) = R(t)²` near `0`; since `R'(0) = ∑ b_i = 1`, the doubling relation forces
`log R(t) = t`, so `P(t) = Q(t) e^t` near `0`, which is impossible for nonzero polynomials
(`TauCeti.finite_setOf_sum_eval_mul_exp_eq_zero`).

The consistency hypothesis `∑ b_i = 1` is needed: for `b = 0` the step is the identity. So is
`n ≥ 3`: for `n = 2` the implicit midpoint rule conserves the determinant of trace-free systems.

## Main results

* `TauCeti.ButcherTableau.exists_det_step_ne`: for `n ≥ 3` and `∑ b_i = 1`, a step of the method
  on some trace-free linear system `Y' = A₀ Y` changes `det Y`.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Theorem IV.3.3, p. 106, with Lemmas IV.3.1 and IV.3.2, pp. 105–106.
-/

public section

open Filter Matrix Polynomial Topology

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The polynomial `bᵀ adj (1 - X A) 𝟙`. -/
private noncomputable def stabAux : ℝ[X] :=
  ∑ i, C (T.b i) * ((1 - (X : ℝ[X]) • T.A.map C).adjugate *ᵥ fun _ ↦ 1) i

/-- The numerator `P = Q + X bᵀ adj (1 - X A) 𝟙` of the stability function, whose denominator is
`Q = A.charpolyRev`. -/
private noncomputable def stabNum : ℝ[X] := T.A.charpolyRev + X * T.stabAux

/-- Evaluating `1 - X A` at `x` gives `1 - x A`. -/
private theorem mapMatrix_one_sub_X_smul (x : ℝ) :
    (evalRingHom x).mapMatrix (1 - (X : ℝ[X]) • T.A.map C) = 1 - x • T.A := by
  ext i j
  simp [Matrix.one_apply, apply_ite, mul_comm (T.A _ _)]

/-- `Q(x) = det (1 - x A)`. -/
private theorem eval_charpolyRev_eq_det (x : ℝ) :
    T.A.charpolyRev.eval x = (1 - x • T.A).det := by
  rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det, mapMatrix_one_sub_X_smul]

/-- `bᵀ adj (1 - X A) 𝟙` evaluated at `x`. -/
private theorem eval_stabAux (x : ℝ) :
    T.stabAux.eval x = ∑ i, T.b i * ((1 - x • T.A).adjugate *ᵥ fun _ ↦ 1) i := by
  simp only [stabAux, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coe_evalRingHom, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    mapMatrix_one_sub_X_smul]
  simp [Function.comp_def]

/-- `P(x) = det (1 - x A) + x bᵀ adj (1 - x A) 𝟙`. -/
private theorem eval_stabNum (x : ℝ) : T.stabNum.eval x = (1 - x • T.A).det +
    x * ∑ i, T.b i * ((1 - x • T.A).adjugate *ᵥ fun _ ↦ 1) i := by
  rw [stabNum, eval_add, eval_mul, eval_X, eval_stabAux, eval_charpolyRev_eq_det]

/-- Where `Q(x) ≠ 0`, the vector `u = (1 - x A)⁻¹ 𝟙` solves `u = 𝟙 + x A u`, and
`1 + x bᵀ u = P(x) / Q(x)`. -/
private theorem stage_and_eq_div {x : ℝ} (hx : T.A.charpolyRev.eval x ≠ 0) :
    (∀ i, ((1 - x • T.A)⁻¹ *ᵥ fun _ ↦ 1) i =
        1 + x * ∑ j, T.A i j * ((1 - x • T.A)⁻¹ *ᵥ fun _ ↦ 1) j) ∧
      1 + x * ∑ i, T.b i * ((1 - x • T.A)⁻¹ *ᵥ fun _ ↦ 1) i =
        T.stabNum.eval x / T.A.charpolyRev.eval x := by
  rw [eval_stabNum, eval_charpolyRev_eq_det]
  rw [eval_charpolyRev_eq_det] at hx
  set M := 1 - x • T.A with hM
  set u := M⁻¹ *ᵥ fun _ ↦ (1 : ℝ) with hu_def
  have hu : M *ᵥ u = fun _ ↦ 1 := by
    rw [hu_def, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx), one_mulVec]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have := congrFun hu i
    rw [hM, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, mulVec, dotProduct]
    ring
  · have hw : u = M.det⁻¹ • (M.adjugate *ᵥ fun _ ↦ 1) := by
      rw [hu_def, inv_def, Ring.inverse_eq_inv', smul_mulVec]
    rw [hw, eq_div_iff hx]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (T.b _), ← Finset.mul_sum]
    field_simp

/-- `P(0) = 1`. -/
private theorem eval_zero_stabNum : T.stabNum.eval 0 = 1 := by
  rw [eval_stabNum, zero_smul, sub_zero, det_one, zero_mul, add_zero]

/-- The stability function `R = P / Q`. -/
private noncomputable def stab (x : ℝ) : ℝ := T.stabNum.eval x / T.A.charpolyRev.eval x

/-- `R'(0) = ∑ b_i`. -/
private theorem hasDerivAt_stab : HasDerivAt T.stab (∑ i, T.b i) 0 := by
  have h := (T.stabNum.hasDerivAt 0).div (T.A.charpolyRev.hasDerivAt 0)
    (by rw [Matrix.eval_charpolyRev]; exact one_ne_zero)
  convert h using 1
  · ext x
    rw [stab, Pi.div_apply]
  rw [eval_zero_stabNum, Matrix.eval_charpolyRev, stabNum, derivative_add, derivative_mul,
    derivative_X, eval_add, eval_add, eval_mul, eval_mul, eval_X, eval_one, eval_stabAux,
    zero_smul, sub_zero, adjugate_one, one_mulVec]
  simp

/-- The step on `Y' = A₀ Y` from `Y₀ = 1` with `h = 1`, for stages that are diagonal matrices. -/
private theorem of_one_add_sum_diagonal {n : ℕ} (β : Fin s → ℝ) (v : Fin s → Fin n → ℝ) :
    of (of.symm 1 + (1 : ℝ) • ∑ j, β j • of.symm (diagonal (v j))) =
      diagonal fun r ↦ 1 + ∑ j, β j * v j r := by
  ext a c
  rcases eq_or_ne a c with rfl | hac
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply, hac]

/-- For `A₀ = diag d` with `Q(d r) ≠ 0` for every `r`, the stage equations of `Y' = A₀ Y` with
`h = 1` and `Y₀ = 1` have a solution whose step has determinant `∏ r, R(d r)`. -/
private theorem exists_isStage_diagonal {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ r, T.A.charpolyRev.eval (d r) ≠ 0) :
    ∃ k : Fin s → Fin n → Fin n → ℝ,
      T.IsStage (fun _ Y ↦ of.symm (diagonal d * of Y)) 0 (of.symm 1) 1 k ∧
        (of (of.symm 1 + (1 : ℝ) • ∑ i, T.b i • k i)).det = ∏ r, T.stab (d r) := by
  obtain ⟨u, hu, hR⟩ : ∃ u : Fin n → Fin s → ℝ,
      (∀ r i, u r i = 1 + d r * ∑ j, T.A i j * u r j) ∧
        ∀ r, 1 + d r * ∑ i, T.b i * u r i = T.stab (d r) :=
    ⟨_, fun r ↦ (T.stage_and_eq_div (hd r)).1, fun r ↦ (T.stage_and_eq_div (hd r)).2⟩
  refine ⟨fun i ↦ of.symm (diagonal fun r ↦ d r * u r i), isStage_iff.mpr fun i ↦ ?_, ?_⟩
  · simp only [of_one_add_sum_diagonal, diagonal_mul_diagonal]
    congr 2
    funext r
    rw [hu r i]
    simp only [Finset.mul_sum, mul_left_comm (d r)]
  · rw [of_one_add_sum_diagonal, det_diagonal]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← hR r]
    simp only [Finset.mul_sum, mul_left_comm (d r)]

/-- `R(0) = 1`. -/
private theorem stab_zero : T.stab 0 = 1 := by
  rw [stab, eval_zero_stabNum, Matrix.eval_charpolyRev, div_one]

/-- For `A₀ = diag (a, b, c, 0, …, 0)` of order `m + 3` with `Q(a)`, `Q(b)`, `Q(c)` nonzero, the
stage equations of `Y' = A₀ Y` with `h = 1` and `Y₀ = 1` have a solution whose step has
determinant `R(a) R(b) R(c)`. -/
private theorem exists_isStage_diagonal_cons (m : ℕ) {a b c : ℝ}
    (ha : T.A.charpolyRev.eval a ≠ 0) (hb : T.A.charpolyRev.eval b ≠ 0)
    (hc : T.A.charpolyRev.eval c ≠ 0) :
    ∃ k : Fin s → Fin (m + 3) → Fin (m + 3) → ℝ,
      T.IsStage (fun _ Y ↦ of.symm (diagonal (Fin.cons a (Fin.cons b (Fin.cons c 0))) * of Y))
        0 (of.symm 1) 1 k ∧
        (of (of.symm 1 + (1 : ℝ) • ∑ i, T.b i • k i)).det = T.stab a * T.stab b * T.stab c := by
  have hd (r : Fin (m + 3)) :
      T.A.charpolyRev.eval ((Fin.cons a (Fin.cons b (Fin.cons c 0)) : Fin (m + 3) → ℝ) r) ≠ 0 := by
    refine Fin.cases ha (Fin.cases hb (Fin.cases hc fun r ↦ ?_)) r
    simp
  obtain ⟨k, hk, hdet⟩ := T.exists_isStage_diagonal _ hd
  refine ⟨k, hk, hdet.trans ?_⟩
  simp [Fin.prod_univ_succ, stab_zero, mul_assoc]

/-- `Q` is nonzero and `R` is positive on an interval around `0`. -/
private theorem exists_pos_forall_abs_lt :
    ∃ ε > 0, ∀ x, |x| < ε → T.A.charpolyRev.eval x ≠ 0 ∧ 0 < T.stab x := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), T.A.charpolyRev.eval x ≠ 0 :=
    (Polynomial.continuous _).continuousAt.eventually_ne (by
      rw [Matrix.eval_charpolyRev]; exact one_ne_zero)
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < T.stab x :=
    continuousAt_const.eventually_lt T.hasDerivAt_stab.continuousAt
      (by rw [stab_zero]; exact one_pos)
  simpa [Metric.eventually_nhds_iff, Real.dist_eq] using h1.and h2

/-- **Runge–Kutta methods do not conserve the determinant.** For `n ≥ 3` and a consistent
tableau (`∑ b_i = 1`), there are a trace-free `A₀`, a step size `h`, a starting value `Y₀` and a
stage vector `k` of the method on `Y' = A₀ Y` whose step changes the determinant. -/
theorem exists_det_step_ne {n : ℕ} (hn : 3 ≤ n) (hb : ∑ i, T.b i = 1) :
    ∃ A₀ : Matrix (Fin n) (Fin n) ℝ, A₀.trace = 0 ∧
      ∃ (h : ℝ) (Y₀ : Fin n → Fin n → ℝ) (k : Fin s → Fin n → Fin n → ℝ),
        T.IsStage (fun _ Y ↦ of.symm (A₀ * of Y)) 0 Y₀ h k ∧
          (of (Y₀ + h • ∑ i, T.b i • k i)).det ≠ (of Y₀).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra! H
  have hR := T.hasDerivAt_stab
  rw [hb] at hR
  obtain ⟨ε, hε, hQ⟩ := T.exists_pos_forall_abs_lt
  have h3 {a b c : ℝ} (habc : a + b + c = 0) (ha : T.A.charpolyRev.eval a ≠ 0)
      (hb : T.A.charpolyRev.eval b ≠ 0) (hc : T.A.charpolyRev.eval c ≠ 0) :
      T.stab a * T.stab b * T.stab c = 1 := by
    obtain ⟨k, hk, hdet⟩ := T.exists_isStage_diagonal_cons m ha hb hc
    have h := H _ (by simp [trace_diagonal, Fin.sum_univ_succ, ← add_assoc, habc]) 1 _ k hk
    rwa [hdet, Equiv.apply_symm_apply, det_one] at h
  have hdouble (t : ℝ) (ht : |t| < ε / 2) : T.stab (2 * t) = T.stab t ^ 2 := by
    have h2t : |2 * t| < ε := by rw [abs_mul, abs_two]; linarith
    have hm2t : |-(2 * t)| < ε := by rwa [abs_neg]
    have h1 := h3 (a := t) (b := t) (c := -(2 * t)) (by ring)
      (hQ t (by linarith [abs_nonneg t])).1 (hQ t (by linarith [abs_nonneg t])).1 (hQ _ hm2t).1
    have h2 := h3 (a := 2 * t) (b := -(2 * t)) (c := 0) (by ring)
      (hQ _ h2t).1 (hQ _ hm2t).1 (hQ 0 (by simpa using hε)).1
    rw [stab_zero, mul_one] at h2
    linear_combination (-T.stab (2 * t)) * h1 + T.stab t ^ 2 * h2
  have hlog (t : ℝ) (ht : |t| < ε / 2) : Real.log (T.stab t) = t := by
    have hd : HasDerivAt (fun x ↦ Real.log (T.stab x)) 1 0 := by
      simpa [stab_zero] using hR.log (by rw [stab_zero]; exact one_ne_zero)
    simpa using eq_smul_of_hasDerivAt_of_two_mul hd
      (fun t ht ↦ by rw [hdouble t ht, Real.log_pow, smul_eq_mul, Nat.cast_ofNat]) ht
  have hQ0 : T.A.charpolyRev ≠ 0 := fun h ↦ by simpa [h] using T.A.eval_charpolyRev
  have hP0 : -T.stabNum ≠ 0 := fun h ↦ by simpa [neg_eq_zero.mp h] using T.eval_zero_stabNum
  have hfin := finite_setOf_sum_eval_mul_exp_eq_zero (s := Finset.univ) Finset.univ_nonempty
    (γ := ![1, 0]) (by simp [Set.InjOn, Fin.forall_fin_two]) (p := ![T.A.charpolyRev, -T.stabNum])
    (by simp [Fin.forall_fin_two, hQ0, hP0])
  refine hfin.not_infinite (infinite_of_mem_nhds 0 (Metric.mem_nhds_iff.mpr
    ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩))
  rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
  have hQt := hQ t (by linarith [abs_nonneg t])
  have hexp : T.stab t = Real.exp t :=
    (Real.exp_log hQt.2).symm.trans (congrArg Real.exp (hlog t ht))
  rw [stab, div_eq_iff hQt.1] at hexp
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_neg, one_mul, zero_mul, Real.exp_zero, mul_one, hexp]
  ring

end TauCeti.ButcherTableau
