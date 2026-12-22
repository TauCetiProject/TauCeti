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
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.DilationEquation.Linear
import TauCeti.Analysis.ODE.RungeKutta.Stability.Polynomial
import TauCeti.Analysis.SpecialFunctions.Exp.ExponentialPolynomial
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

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
private noncomputable def realStabAux : ℝ[X] :=
  (C ∘ T.b) ⬝ᵥ (1 - (X : ℝ[X]) • T.A.map C).adjugate *ᵥ 1

/-- The numerator `P = Q + X bᵀ adj (1 - X A) 𝟙` of the stability function, whose denominator is
`Q = A.charpolyRev`. -/
private theorem realStabNum_eq_add : T.realStabNum = T.A.charpolyRev + X * T.realStabAux := by
  rw [realStabNum_def, charpolyRev, Matrix.map_sub _ (map_sub C), Matrix.map_vecMulVec C,
    smul_sub, ← sub_add, ← smul_vecMulVec, det_add_vecMulVec, mulVec_smul, dotProduct_smul,
    smul_eq_mul, charpolyRev, realStabAux]
  simp only [Function.comp_def, Pi.one_apply, map_one]
  rfl

/-- `bᵀ adj (1 - X A) 𝟙` evaluated at `x`. -/
private theorem eval_realStabAux (x : ℝ) :
    T.realStabAux.eval x = T.b ⬝ᵥ (1 - x • T.A).adjugate *ᵥ 1 := by
  have hb : evalRingHom x ∘ C ∘ T.b = T.b := by ext; simp
  have h1 : evalRingHom x ∘ (1 : Fin s → ℝ[X]) = 1 := by ext; simp
  rw [realStabAux, ← coe_evalRingHom, RingHom.map_dotProduct_mulVec, ← RingHom.mapMatrix_apply,
    RingHom.map_adjugate, mapMatrix_evalRingHom_one_sub_X_smul, hb, h1]

/-- `P(x) = det (1 - x A) + x bᵀ adj (1 - x A) 𝟙`. -/
private theorem eval_realStabNum (x : ℝ) : T.realStabNum.eval x = (1 - x • T.A).det +
    x * (T.b ⬝ᵥ (1 - x • T.A).adjugate *ᵥ 1) := by
  rw [realStabNum_eq_add, eval_add, eval_mul, eval_X, eval_realStabAux,
    eval_charpolyRev_eq_det_one_sub_smul]

/-- Where `Q(x) ≠ 0`, the vector `u = (1 - x A)⁻¹ 𝟙` solves `u = 𝟙 + x A u`, and
`1 + x bᵀ u = P(x) / Q(x)`. -/
private theorem stage_and_eq_div {x : ℝ} (hx : T.A.charpolyRev.eval x ≠ 0) :
    (∀ i, ((1 - x • T.A)⁻¹ *ᵥ 1) i = 1 + x * ∑ j, T.A i j * ((1 - x • T.A)⁻¹ *ᵥ 1) j) ∧
      1 + x * ∑ i, T.b i * ((1 - x • T.A)⁻¹ *ᵥ 1) i =
        T.realStabNum.eval x / T.A.charpolyRev.eval x := by
  rw [eval_realStabNum, eval_charpolyRev_eq_det_one_sub_smul]
  rw [eval_charpolyRev_eq_det_one_sub_smul] at hx
  set M := 1 - x • T.A with hM
  set u := M⁻¹ *ᵥ (1 : Fin s → ℝ) with hu_def
  have hu : M *ᵥ u = 1 := mulVec_nonsing_inv_mulVec (isUnit_iff_ne_zero.mpr hx) 1
  refine ⟨fun i ↦ ?_, ?_⟩
  · apply sub_eq_iff_eq_add.mp
    have h : u i - x * (T.A *ᵥ u) i = 1 := by
      simpa [hM, sub_mulVec, smul_mulVec] using congrFun hu i
    simpa [mulVec, dotProduct] using h
  · have hw : T.b ⬝ᵥ u = M.det⁻¹ * (T.b ⬝ᵥ M.adjugate *ᵥ 1) := by
      rw [hu_def, inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← dotProduct, hw]
    field_simp

/-- `P(0) = 1`. -/
private theorem eval_zero_realStabNum : T.realStabNum.eval 0 = 1 := by
  rw [eval_realStabNum, zero_smul, sub_zero, det_one, zero_mul, add_zero]

/-- The stability function `R = P / Q`. -/
private noncomputable def realStab (x : ℝ) : ℝ := T.realStabNum.eval x / T.A.charpolyRev.eval x

/-- `R'(0) = ∑ b_i`. -/
private theorem hasDerivAt_realStab : HasDerivAt T.realStab (∑ i, T.b i) 0 := by
  have h := (T.realStabNum.hasDerivAt 0).div (T.A.charpolyRev.hasDerivAt 0)
    (by rw [Matrix.eval_charpolyRev]; exact one_ne_zero)
  convert h using 1
  · ext x
    rw [realStab, Pi.div_apply]
  simp [realStabNum_eq_add, eval_realStabAux, dotProduct_one]

/-- For `A₀ = diag d` with `Q(d r) ≠ 0` for every `r`, the stage equations of `Y' = A₀ Y` with
`h = 1` and `Y₀ = 1` have a solution whose step has determinant `∏ r, R(d r)`. -/
private theorem exists_isStage_diagonal {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ r, T.A.charpolyRev.eval (d r) ≠ 0) :
    ∃ k : Fin s → Fin n → Fin n → ℝ,
      T.IsStage (fun _ Y ↦ of.symm (diagonal d * of Y)) 0 (of.symm 1) 1 k ∧
        (of (of.symm 1 + (1 : ℝ) • ∑ i, T.b i • k i)).det = ∏ r, T.realStab (d r) := by
  -- With stages that are diagonal matrices, the step is diagonal: `Matrix.diagonalLinearMap` is
  -- linear, and `Matrix.ofLinearEquiv` identifies matrices with their entry functions.
  have hstep (β : Fin s → ℝ) (v : Fin s → Fin n → ℝ) :
      of (of.symm 1 + (1 : ℝ) • ∑ j, β j • of.symm (diagonal (v j))) =
        diagonal fun r ↦ 1 + ∑ j, β j * v j r := by
    have h := map_sum (diagonalLinearMap (Fin n) ℝ ℝ) (fun j ↦ β j • v j) Finset.univ
    simp only [map_smul, diagonalLinearMap_apply] at h
    rw [one_smul, ← coe_ofLinearEquiv_symm ℝ, ← coe_ofLinearEquiv ℝ, map_add, map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    rw [← h, ← diagonal_one, diagonal_add]
    congr 1
    ext r
    simp [Finset.sum_apply]
  obtain ⟨u, hu, hR⟩ : ∃ u : Fin n → Fin s → ℝ,
      (∀ r i, u r i = 1 + d r * ∑ j, T.A i j * u r j) ∧
        ∀ r, 1 + d r * ∑ i, T.b i * u r i = T.realStab (d r) :=
    ⟨_, fun r ↦ (T.stage_and_eq_div (hd r)).1, fun r ↦ (T.stage_and_eq_div (hd r)).2⟩
  refine ⟨fun i ↦ of.symm (diagonal fun r ↦ d r * u r i), isStage_iff.mpr fun i ↦ ?_, ?_⟩
  · simp only [hstep, diagonal_mul_diagonal]
    congr 2
    funext r
    rw [hu r i]
    simp only [Finset.mul_sum, mul_left_comm (d r)]
  · rw [hstep, det_diagonal]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← hR r]
    simp only [Finset.mul_sum, mul_left_comm (d r)]

/-- `R(0) = 1`. -/
private theorem realStab_zero : T.realStab 0 = 1 := by
  rw [realStab, eval_zero_realStabNum, Matrix.eval_charpolyRev, div_one]

/-- For `A₀ = diag (a, b, c, 0, …, 0)` of order `m + 3` with `Q(a)`, `Q(b)`, `Q(c)` nonzero, the
stage equations of `Y' = A₀ Y` with `h = 1` and `Y₀ = 1` have a solution whose step has
determinant `R(a) R(b) R(c)`. -/
private theorem exists_isStage_diagonal_cons (m : ℕ) {a b c : ℝ}
    (ha : T.A.charpolyRev.eval a ≠ 0) (hb : T.A.charpolyRev.eval b ≠ 0)
    (hc : T.A.charpolyRev.eval c ≠ 0) :
    ∃ k : Fin s → Fin (m + 3) → Fin (m + 3) → ℝ,
      T.IsStage (fun _ Y ↦ of.symm (diagonal (Fin.cons a (Fin.cons b (Fin.cons c 0))) * of Y))
        0 (of.symm 1) 1 k ∧
        (of (of.symm 1 + (1 : ℝ) • ∑ i, T.b i • k i)).det =
          T.realStab a * T.realStab b * T.realStab c := by
  have hd (r : Fin (m + 3)) :
      T.A.charpolyRev.eval ((Fin.cons a (Fin.cons b (Fin.cons c 0)) : Fin (m + 3) → ℝ) r) ≠ 0 := by
    refine Fin.cases ha (Fin.cases hb (Fin.cases hc fun r ↦ ?_)) r
    simp
  obtain ⟨k, hk, hdet⟩ := T.exists_isStage_diagonal _ hd
  refine ⟨k, hk, hdet.trans ?_⟩
  simp [Fin.prod_univ_succ, realStab_zero, mul_assoc]

/-- `Q` is nonzero and `R` is positive on an interval around `0`. -/
private theorem exists_pos_forall_abs_lt :
    ∃ ε > 0, ∀ x, |x| < ε → T.A.charpolyRev.eval x ≠ 0 ∧ 0 < T.realStab x := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), T.A.charpolyRev.eval x ≠ 0 :=
    (Polynomial.continuous _).continuousAt.eventually_ne (by
      rw [Matrix.eval_charpolyRev]; exact one_ne_zero)
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < T.realStab x :=
    continuousAt_const.eventually_lt T.hasDerivAt_realStab.continuousAt
      (by rw [realStab_zero]; exact one_pos)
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
  have hR := T.hasDerivAt_realStab
  rw [hb] at hR
  obtain ⟨ε, hε, hQ⟩ := T.exists_pos_forall_abs_lt
  have h3 {a b c : ℝ} (habc : a + b + c = 0) (ha : T.A.charpolyRev.eval a ≠ 0)
      (hb : T.A.charpolyRev.eval b ≠ 0) (hc : T.A.charpolyRev.eval c ≠ 0) :
      T.realStab a * T.realStab b * T.realStab c = 1 := by
    obtain ⟨k, hk, hdet⟩ := T.exists_isStage_diagonal_cons m ha hb hc
    have h := H _ (by simp [trace_diagonal, Fin.sum_univ_succ, ← add_assoc, habc]) 1 _ k hk
    rwa [hdet, Equiv.apply_symm_apply, det_one] at h
  have hdouble (t : ℝ) (ht : |t| < ε / 2) : T.realStab (2 * t) = T.realStab t ^ 2 := by
    have h2t : |2 * t| < ε := by rw [abs_mul, abs_two]; linarith
    have hm2t : |-(2 * t)| < ε := by rwa [abs_neg]
    have h1 := h3 (a := t) (b := t) (c := -(2 * t)) (by ring)
      (hQ t (by linarith [abs_nonneg t])).1 (hQ t (by linarith [abs_nonneg t])).1 (hQ _ hm2t).1
    have h2 := h3 (a := 2 * t) (b := -(2 * t)) (c := 0) (by ring)
      (hQ _ h2t).1 (hQ _ hm2t).1 (hQ 0 (by simpa using hε)).1
    rw [realStab_zero, mul_one] at h2
    linear_combination (-T.realStab (2 * t)) * h1 + T.realStab t ^ 2 * h2
  have hlog (t : ℝ) (ht : |t| < ε / 2) : Real.log (T.realStab t) = t := by
    have hd : HasDerivAt (fun x ↦ Real.log (T.realStab x)) 1 0 := by
      simpa [realStab_zero] using hR.log (by rw [realStab_zero]; exact one_ne_zero)
    simpa using hd.hasFDerivAt.eq_of_comp_smul_eq_smul (a := (2 : ℝ)) (by norm_num)
      (r := ε / 2) (fun x hx ↦ by simp [hdouble x hx, Real.log_pow]) (z := t) ht
  have hQ0 : T.A.charpolyRev ≠ 0 := fun h ↦ by simpa [h] using T.A.eval_charpolyRev
  have hP0 : -T.realStabNum ≠ 0 := fun h ↦ by simpa [neg_eq_zero.mp h] using T.eval_zero_realStabNum
  have hfin := finite_setOf_sum_eval_mul_exp_eq_zero (s := Finset.univ) Finset.univ_nonempty
    (γ := ![1, 0]) (by simp [Set.InjOn, Fin.forall_fin_two])
    (p := ![T.A.charpolyRev, -T.realStabNum])
    (by simp [Fin.forall_fin_two, hQ0, hP0])
  refine hfin.not_infinite (infinite_of_mem_nhds 0 (Metric.mem_nhds_iff.mpr
    ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩))
  rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
  have hQt := hQ t (by linarith [abs_nonneg t])
  have hexp : T.realStab t = Real.exp t :=
    (Real.exp_log hQt.2).symm.trans (congrArg Real.exp (hlog t ht))
  rw [realStab, div_eq_iff hQt.1] at hexp
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_neg, one_mul, zero_mul, Real.exp_zero, mul_one, hexp]
  ring

end TauCeti.ButcherTableau
