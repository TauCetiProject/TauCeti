/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ordinary differential operators with constant coefficients

For a complex polynomial `p` and a function `v : ℝ → ℂ`, `Polynomial.polyDerivOp p v` is
`p(D_t) v`, where `D_t = -i d/dt` is the derivative normalised as in Fourier analysis, so that
`D_t e^{iτt} = τ e^{iτt}`:
`p(D_t) v = ∑_k p_k (-i)^k v⁽ᵏ⁾`. With this normalisation the operator obtained by freezing the
coefficients of a linear partial differential operator at a boundary point and Fourier transforming
in the tangential variables is `p(D_t)` for the polynomial `τ ↦ L°(ξ′ + nτ)`, and its
exponential solutions are `e^{iτt}` for the roots `τ` of `p` (`Polynomial.polyDerivOp_cexp`).

On smooth functions `p ↦ p(D_t)` is a homomorphism of algebras: it is additive and homogeneous
in `p` and turns products into composites (`Polynomial.polyDerivOp_mul`). It commutes with
differentiation and with translations.

The smooth solutions of `p(D_t) v = 0` form the subspace `Polynomial.polyDerivOpKer p` of
`ℝ → ℂ`. For `p ≠ 0` a solution is determined by its first `deg p` derivatives at one point
(`Polynomial.eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero`), and the space of
solutions has dimension exactly `deg p` (`Polynomial.finrank_polyDerivOpKer`): factoring off a
root `σ` of `p`, the operator `D_t - σ` maps the solutions of `p(D_t)v = 0` onto those of the
quotient, with the exponential `e^{iσt}` in its kernel.

## Main definitions

* `Polynomial.polyDerivOp p v`: the function `p(D_t) v`.
* `Polynomial.polyDerivOpKer p`: the subspace of smooth solutions of `p(D_t) v = 0`.

## Main results

* `Polynomial.polyDerivOp_mul`: `(pq)(D_t) v = p(D_t)(q(D_t) v)` for smooth `v`.
* `Polynomial.polyDerivOp_cexp`: `p(D_t) e^{iτt} = p(τ) e^{iτt}`.
* `Polynomial.eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero`: uniqueness for the
  initial value problem.
* `Polynomial.finrank_polyDerivOpKer`: the solutions form a space of dimension `deg p`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
-/

public section

noncomputable section

open Complex Set
open scoped ContDiff

namespace Polynomial

/-- `p(D_t) v` for `D_t = -i d/dt`: the function `t ↦ ∑_k p_k (-i)^k v⁽ᵏ⁾(t)`. -/
def polyDerivOp (p : ℂ[X]) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (-I) ^ k * iteratedDeriv k v t

variable {p q : ℂ[X]} {v w : ℝ → ℂ}

theorem polyDerivOp_apply (p : ℂ[X]) (v : ℝ → ℂ) (t : ℝ) :
    polyDerivOp p v t =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (-I) ^ k * iteratedDeriv k v t :=
  (rfl)

theorem polyDerivOp_eq_sum (p : ℂ[X]) (v : ℝ → ℂ) (t : ℝ) :
    polyDerivOp p v t = p.sum fun k a ↦ a * (-I) ^ k * iteratedDeriv k v t := by
  rw [polyDerivOp, sum_over_range]
  simp

/-! ### Linearity in the polynomial -/

@[simp]
theorem polyDerivOp_zero (v : ℝ → ℂ) : polyDerivOp 0 v = 0 := by
  ext t
  simp [polyDerivOp]

@[simp]
theorem polyDerivOp_add (p q : ℂ[X]) (v : ℝ → ℂ) :
    polyDerivOp (p + q) v = polyDerivOp p v + polyDerivOp q v := by
  ext t
  simp only [polyDerivOp_eq_sum, Pi.add_apply]
  exact sum_add_index _ _ _ (by simp) fun k a b ↦ by ring

@[simp]
theorem polyDerivOp_C_mul (a : ℂ) (p : ℂ[X]) (v : ℝ → ℂ) :
    polyDerivOp (C a * p) v = a • polyDerivOp p v := by
  ext t
  simp only [polyDerivOp_eq_sum, ← smul_eq_C_mul, Pi.smul_apply, smul_eq_mul]
  rw [sum_smul_index _ _ _ (by simp), Polynomial.sum, Polynomial.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
theorem polyDerivOp_neg (p : ℂ[X]) (v : ℝ → ℂ) : polyDerivOp (-p) v = -polyDerivOp p v := by
  rw [← neg_one_mul, ← C_1, ← C_neg, polyDerivOp_C_mul, neg_one_smul]

@[simp]
theorem polyDerivOp_sub (p q : ℂ[X]) (v : ℝ → ℂ) :
    polyDerivOp (p - q) v = polyDerivOp p v - polyDerivOp q v := by
  rw [sub_eq_add_neg, polyDerivOp_add, polyDerivOp_neg, sub_eq_add_neg]

theorem polyDerivOp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (v : ℝ → ℂ) :
    polyDerivOp (∑ i ∈ s, f i) v = ∑ i ∈ s, polyDerivOp (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, polyDerivOp_add, ih]

@[simp]
theorem polyDerivOp_monomial (n : ℕ) (a : ℂ) (v : ℝ → ℂ) (t : ℝ) :
    polyDerivOp (monomial n a) v t = a * (-I) ^ n * iteratedDeriv n v t := by
  rw [polyDerivOp_eq_sum, sum_monomial_index]
  simp

@[simp]
theorem polyDerivOp_C (a : ℂ) (v : ℝ → ℂ) : polyDerivOp (C a) v = a • v := by
  ext t
  simp [← monomial_zero_left]

@[simp]
theorem polyDerivOp_one (v : ℝ → ℂ) : polyDerivOp 1 v = v := by
  rw [← C_1, polyDerivOp_C, one_smul]

@[simp]
theorem polyDerivOp_X (v : ℝ → ℂ) (t : ℝ) : polyDerivOp X v t = -I * deriv v t := by
  simp [← monomial_one_one_eq_X]

@[simp]
theorem polyDerivOp_X_pow (n : ℕ) (v : ℝ → ℂ) (t : ℝ) :
    polyDerivOp (X ^ n) v t = (-I) ^ n * iteratedDeriv n v t := by
  simp [← monomial_one_right_eq_X_pow]

theorem polyDerivOp_X_sub_C (σ : ℂ) (v : ℝ → ℂ) (t : ℝ) :
    polyDerivOp (X - C σ) v t = -I * deriv v t - σ * v t := by
  simp

/-! ### Linearity in the function -/

theorem polyDerivOp_add_right (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (p : ℂ[X]) :
    polyDerivOp p (v + w) = polyDerivOp p v + polyDerivOp p w := by
  ext t
  simp only [polyDerivOp, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_add (hv.of_le (by exact_mod_cast le_top)).contDiffAt
    (hw.of_le (by exact_mod_cast le_top)).contDiffAt]

theorem polyDerivOp_smul_right (c : ℂ) (p : ℂ[X]) (v : ℝ → ℂ) :
    polyDerivOp p (c • v) = c • polyDerivOp p v := by
  ext t
  simp only [polyDerivOp, Pi.smul_apply, iteratedDeriv_const_smul_field, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
theorem polyDerivOp_zero_right (p : ℂ[X]) : polyDerivOp p 0 = 0 := by
  simpa using polyDerivOp_smul_right 0 p 0

/-! ### Smoothness, differentiation and translation -/

theorem _root_.ContDiff.polyDerivOp (hv : ContDiff ℝ ∞ v) (p : ℂ[X]) :
    ContDiff ℝ ∞ (polyDerivOp p v) := by
  unfold Polynomial.polyDerivOp
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (hv.iteratedDeriv_right (m := ∞) (i := k) (by simp))

/-- `p(D_t)` commutes with `d/dt` on smooth functions. -/
theorem polyDerivOp_deriv (hv : ContDiff ℝ ∞ v) (p : ℂ[X]) :
    polyDerivOp p (deriv v) = deriv (polyDerivOp p v) := by
  ext t
  have hd : ∀ k, Differentiable ℝ (iteratedDeriv k v) := fun k ↦
    (hv.iteratedDeriv_right (m := ∞) (i := k) (by simp)).differentiable (by simp)
  unfold Polynomial.polyDerivOp
  rw [deriv_fun_sum fun k _ ↦ ((hd k).const_mul _).differentiableAt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_const_mul _ (hd k t), ← iteratedDeriv_succ', iteratedDeriv_succ]

/-- `p(D_t)` commutes with every iterated derivative on smooth functions. -/
theorem polyDerivOp_iteratedDeriv (hv : ContDiff ℝ ∞ v) (p : ℂ[X]) (n : ℕ) :
    polyDerivOp p (iteratedDeriv n v) = iteratedDeriv n (polyDerivOp p v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, polyDerivOp_deriv
      (hv.iteratedDeriv_right (m := ∞) (i := n) (by simp)), ih]

/-- `p(D_t)` commutes with translations. -/
theorem polyDerivOp_comp_add_const (p : ℂ[X]) (v : ℝ → ℂ) (s t : ℝ) :
    polyDerivOp p (fun x ↦ v (x + s)) t = polyDerivOp p v (t + s) := by
  simp only [polyDerivOp, iteratedDeriv_comp_add_const]

/-- `(X p)(D_t) = D_t ∘ p(D_t)` on smooth functions. -/
theorem polyDerivOp_X_mul (hv : ContDiff ℝ ∞ v) (p : ℂ[X]) (t : ℝ) :
    polyDerivOp (X * p) v t = -I * deriv (polyDerivOp p v) t := by
  induction p using Polynomial.induction_on' generalizing t with
  | add p q hp hq =>
    have hdp := ((hv.polyDerivOp p).differentiable (by simp)) t
    have hdq := ((hv.polyDerivOp q).differentiable (by simp)) t
    rw [mul_add, polyDerivOp_add, polyDerivOp_add, Pi.add_apply, hp, hq, deriv_add hdp hdq]
    ring
  | monomial n a =>
    have hd := (hv.iteratedDeriv_right (m := ∞) (i := n) (by simp)).differentiable (by simp)
    rw [X_mul_monomial, polyDerivOp_monomial]
    have : polyDerivOp (monomial n a) v = fun x ↦ a * (-I) ^ n * iteratedDeriv n v x := by
      ext x
      exact polyDerivOp_monomial n a v x
    rw [this, deriv_const_mul _ (hd t), iteratedDeriv_succ]
    ring

/-- On smooth functions `p ↦ p(D_t)` turns products into composites. -/
theorem polyDerivOp_mul (hv : ContDiff ℝ ∞ v) (p q : ℂ[X]) :
    polyDerivOp (p * q) v = polyDerivOp p (polyDerivOp q v) := by
  have hX : ∀ n, polyDerivOp (X ^ n * q) v = polyDerivOp (X ^ n) (polyDerivOp q v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      ext t
      rw [pow_succ', mul_assoc, polyDerivOp_X_mul hv, polyDerivOp_X_mul
        (hv.polyDerivOp q), ih]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [add_mul, polyDerivOp_add, polyDerivOp_add, h₁, h₂]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial, mul_assoc, polyDerivOp_C_mul,
      polyDerivOp_C_mul, hX]

/-! ### Exponential solutions -/

/-- `p(D_t) e^{iτt} = p(τ) e^{iτt}`. -/
theorem polyDerivOp_cexp (p : ℂ[X]) (τ : ℂ) (t : ℝ) :
    polyDerivOp p (fun s : ℝ ↦ exp (I * τ * s)) t = p.eval τ * exp (I * τ * t) := by
  rw [polyDerivOp, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : (-I) ^ k * (I * τ) ^ k = τ ^ k := by rw [← mul_pow, ← mul_assoc]; simp
  rw [TauCeti.iteratedDeriv_cexp_const_mul_ofReal]
  linear_combination (p.coeff k * exp (I * τ * t)) * h

/-! ### First-order equations -/

/-- A differentiable solution of `(D_t - σ) v = 0` is `v(t) = e^{iσ(t - s)} v(s)`. -/
theorem eq_exp_mul_of_polyDerivOp_X_sub_C_eq_zero {σ : ℂ} (hv : Differentiable ℝ v)
    (h : ∀ t, polyDerivOp (X - C σ) v t = 0) (s t : ℝ) :
    v t = exp (I * σ * (t - s)) * v s := by
  have hvx : ∀ x, deriv v x = I * σ * v x := fun x ↦ by
    have hx := h x
    rw [polyDerivOp_X_sub_C] at hx
    linear_combination I * hx + deriv v x * I_sq
  have := isPreconnected_univ.eq_exp_sub_smul_of_hasDerivWithinAt (A := fun x : ℝ ↦ I * σ * x)
    (k := fun _ ↦ I * σ) (f := v)
    (fun x _ ↦ by simpa using (hasDerivAt_id x).ofReal_comp.const_mul (I * σ))
    (fun x _ ↦ by rw [smul_eq_mul, ← hvx]; exact (hv x).hasDerivAt.hasDerivWithinAt)
    (mem_univ s) (mem_univ t)
  rwa [smul_eq_mul, ← mul_sub] at this

/-- The equation `(D_t - σ) u = w` with smooth right-hand side has a smooth solution, namely
`u(t) = i e^{iσt} ∫_0^t e^{-iσs} w(s) ds`. -/
theorem exists_polyDerivOp_X_sub_C_eq (σ : ℂ) (hw : ContDiff ℝ ∞ w) :
    ∃ u, ContDiff ℝ ∞ u ∧ polyDerivOp (X - C σ) u = w := by
  set g : ℝ → ℂ := fun s ↦ exp (-(I * σ * s)) * w s with hg_def
  have hg : ContDiff ℝ ∞ g := ((contDiff_const.mul ofRealCLM.contDiff).neg.cexp).mul hw
  set F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hF : ∀ t, HasDerivAt F (g t) t := fun t ↦
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFs : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hF t).differentiableAt, ?_⟩
    rwa [show deriv F = g from _root_.funext fun t ↦ (hF t).deriv]
  refine ⟨fun t ↦ I * exp (I * σ * t) * F t,
    (contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).cexp).mul hFs, ?_⟩
  ext t
  have hee : exp (I * σ * t) * exp (-(I * σ * t)) = 1 := by
    rw [exp_neg, mul_inv_cancel₀ (exp_ne_zero _)]
  have hu : HasDerivAt (fun x : ℝ ↦ I * exp (I * σ * x) * F x)
      (I * (I * σ * exp (I * σ * t)) * F t + I * exp (I * σ * t) * g t) t :=
    ((hasDerivAt_exp_mul_ofReal (I * σ) t).const_mul I).fun_mul (hF t)
  rw [polyDerivOp_X_sub_C, hu.deriv, hg_def]
  linear_combination (-(I * σ * exp (I * σ * t) * F t) -
    exp (I * σ * t) * exp (-(I * σ * t)) * w t) * I_sq + w t * hee

/-! ### The space of solutions -/

/-- The smooth solutions of `p(D_t) v = 0`, a subspace of `ℝ → ℂ`. -/
def polyDerivOpKer (p : ℂ[X]) : Submodule ℂ (ℝ → ℂ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ ∀ t, polyDerivOp p v t = 0}
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun t ↦ by
    rw [polyDerivOp_add_right hv.1 hw.1, Pi.add_apply, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨contDiff_const, fun t ↦ by simp⟩
  smul_mem' c v hv := ⟨hv.1.const_smul c, fun t ↦ by
    rw [polyDerivOp_smul_right, Pi.smul_apply, hv.2, smul_zero]⟩

@[simp]
theorem mem_polyDerivOpKer : v ∈ polyDerivOpKer p ↔ ContDiff ℝ ∞ v ∧ ∀ t, polyDerivOp p v t = 0 :=
  Iff.rfl

theorem polyDerivOp_eq_zero_of_mem_polyDerivOpKer (hv : v ∈ polyDerivOpKer p) :
    polyDerivOp p v = 0 := by
  ext t
  exact (mem_polyDerivOpKer.mp hv).2 t

/-- The solutions of `q(D_t) v = 0` solve `(pq)(D_t) v = 0`. -/
theorem polyDerivOpKer_le_of_dvd (h : q ∣ p) : polyDerivOpKer q ≤ polyDerivOpKer p := by
  obtain ⟨r, rfl⟩ := h
  intro v hv
  refine ⟨hv.1, fun t ↦ ?_⟩
  rw [mul_comm, polyDerivOp_mul hv.1, polyDerivOp_eq_zero_of_mem_polyDerivOpKer hv]
  simp

/-- On the solutions of `p(D_t) v = 0`, the operator `q(D_t)` only depends on the remainder of `q`
modulo `p`: `(q %ₘ p)(D_t) v = q(D_t) v`. -/
theorem polyDerivOp_modByMonic_of_mem_polyDerivOpKer (hv : v ∈ polyDerivOpKer p) (q : ℂ[X]) :
    polyDerivOp (q %ₘ p) v = polyDerivOp q v := by
  conv_rhs => rw [← modByMonic_add_div q p]
  rw [polyDerivOp_add, mul_comm, polyDerivOp_mul hv.1,
    polyDerivOp_eq_zero_of_mem_polyDerivOpKer hv, polyDerivOp_zero_right, add_zero]

/-- Derivatives of solutions are solutions. -/
theorem deriv_mem_polyDerivOpKer (hv : v ∈ polyDerivOpKer p) : deriv v ∈ polyDerivOpKer p :=
  ⟨(contDiff_infty_iff_deriv.mp hv.1).2, fun t ↦ by
    rw [polyDerivOp_deriv hv.1, polyDerivOp_eq_zero_of_mem_polyDerivOpKer hv]
    exact deriv_const t 0⟩

/-- Iterated derivatives of solutions are solutions. -/
theorem iteratedDeriv_mem_polyDerivOpKer (hv : v ∈ polyDerivOpKer p) (k : ℕ) :
    iteratedDeriv k v ∈ polyDerivOpKer p := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [iteratedDeriv_succ]; exact deriv_mem_polyDerivOpKer ih

/-- Translates of solutions are solutions. -/
theorem comp_add_const_mem_polyDerivOpKer (hv : v ∈ polyDerivOpKer p) (s : ℝ) :
    (fun t ↦ v (t + s)) ∈ polyDerivOpKer p :=
  ⟨hv.1.comp (contDiff_id.add contDiff_const), fun t ↦ by
    rw [polyDerivOp_comp_add_const, hv.2]⟩

/-- `r(D_t)` maps the solutions of `(q r)(D_t) v = 0` to solutions of `q(D_t) w = 0`. -/
theorem polyDerivOp_mem_polyDerivOpKer_of_mul {r : ℂ[X]} (hv : v ∈ polyDerivOpKer (q * r)) :
    polyDerivOp r v ∈ polyDerivOpKer q :=
  ⟨hv.1.polyDerivOp r, fun t ↦ by rw [← polyDerivOp_mul hv.1]; exact hv.2 t⟩

/-- `e^{iσt}` solves `p(D_t) v = 0` for every root `σ` of `p`. -/
theorem cexp_mem_polyDerivOpKer {σ : ℂ} (hσ : p.IsRoot σ) :
    (fun t : ℝ ↦ exp (I * σ * t)) ∈ polyDerivOpKer p :=
  ⟨(contDiff_const.mul ofRealCLM.contDiff).cexp, fun t ↦ by
    rw [polyDerivOp_cexp, hσ.eq_zero, zero_mul]⟩

/-! ### Uniqueness for the initial value problem -/

/-- **Uniqueness for the initial value problem.** A smooth solution of `p(D_t) v = 0`, `p ≠ 0`,
whose derivatives of order less than `deg p` vanish at one point is zero. -/
theorem eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero (hp : p ≠ 0) (hv : ContDiff ℝ ∞ v)
    (h : ∀ t, polyDerivOp p v t = 0) {t₀ : ℝ} (h₀ : ∀ k < p.natDegree, iteratedDeriv k v t₀ = 0) :
    v = 0 := by
  induction hn : p.natDegree generalizing p v with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hn] at h hp
    have hc : p.coeff 0 ≠ 0 := fun h0 ↦ hp (by rw [h0, C_0])
    ext t
    simpa [hc] using h t
  | succ n ih =>
    obtain ⟨σ, q, rfl, hq, hq0⟩ := exists_eq_mul_X_sub_C_of_natDegree_eq_add_one hn
    have hdv := hv.differentiable (by simp)
    -- The function `(D_t - σ) v` solves `q(D_t) y = 0` with vanishing initial data.
    have hy : polyDerivOp (X - C σ) v = 0 := by
      refine ih hq0 (hv.polyDerivOp _)
        (polyDerivOp_mem_polyDerivOpKer_of_mul (r := X - C σ) ⟨hv, h⟩).2 (fun k hk ↦ ?_) hq
      rw [← polyDerivOp_iteratedDeriv hv, polyDerivOp_X_sub_C, ← iteratedDeriv_succ,
        h₀ k (by rw [hn]; omega), h₀ (k + 1) (by rw [hn]; omega)]
      ring
    ext t
    rw [eq_exp_mul_of_polyDerivOp_X_sub_C_eq_zero hdv (fun t ↦ by rw [hy]; rfl) t₀ t,
      ← iteratedDeriv_zero (f := v), h₀ 0 (by rw [hn]; omega), mul_zero, Pi.zero_apply]

/-- The first `n` derivatives at `0` of the solutions of `p(D_t) v = 0`, as a linear map. -/
private def initialData (p : ℂ[X]) (n : ℕ) : polyDerivOpKer p →ₗ[ℂ] Fin n → ℂ where
  toFun v k := iteratedDeriv k (v : ℝ → ℂ) 0
  map_add' v w := by
    ext k
    exact iteratedDeriv_add (v.property.1.of_le (by exact_mod_cast le_top)).contDiffAt
      (w.property.1.of_le (by exact_mod_cast le_top)).contDiffAt
  map_smul' c v := by
    ext k
    exact iteratedDeriv_const_smul_field c _

private theorem initialData_injective (hp : p ≠ 0) :
    Function.Injective (initialData p p.natDegree) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have := eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero hp v.property.1 v.property.2
    (t₀ := 0) fun k hk ↦ congrFun hv ⟨k, hk⟩
  exact Subtype.ext this

/-- For `p ≠ 0` the solutions of `p(D_t) v = 0` form a finite-dimensional space. -/
theorem finiteDimensional_polyDerivOpKer (hp : p ≠ 0) :
    FiniteDimensional ℂ (polyDerivOpKer p) :=
  FiniteDimensional.of_injective _ (initialData_injective hp)

private theorem finrank_polyDerivOpKer_of_ne_zero (hp : p ≠ 0) :
    Module.finrank ℂ (polyDerivOpKer p) = p.natDegree := by
  have hle : Module.finrank ℂ (polyDerivOpKer p) ≤ p.natDegree := by
    have := finiteDimensional_polyDerivOpKer hp
    simpa using LinearMap.finrank_le_finrank_of_injective (initialData_injective hp)
  induction hn : p.natDegree generalizing p with
  | zero => exact Nat.le_zero.mp (hn ▸ hle)
  | succ n ih =>
    obtain ⟨σ, q, rfl, hq, hq0⟩ := exists_eq_mul_X_sub_C_of_natDegree_eq_add_one hn
    have := finiteDimensional_polyDerivOpKer hp
    have := finiteDimensional_polyDerivOpKer hq0
    -- `D_t - σ` maps the solutions for `q (X - σ)` onto those for `q`, killing `e^{iσt}`.
    let L : polyDerivOpKer (q * (X - C σ)) →ₗ[ℂ] polyDerivOpKer q :=
      { toFun v := ⟨polyDerivOp (X - C σ) v, polyDerivOp_mem_polyDerivOpKer_of_mul v.property⟩
        map_add' v w := Subtype.ext (polyDerivOp_add_right v.property.1 w.property.1 _)
        map_smul' c v := Subtype.ext (polyDerivOp_smul_right c _ _) }
    have hsurj : Function.Surjective L := by
      rintro ⟨w, hw⟩
      obtain ⟨u, hu, hLu⟩ := exists_polyDerivOp_X_sub_C_eq σ hw.1
      exact ⟨⟨u, hu, fun t ↦ by rw [polyDerivOp_mul hu, hLu]; exact hw.2 t⟩, Subtype.ext hLu⟩
    have hker : 0 < Module.finrank ℂ (LinearMap.ker L) := by
      have hσ : (q * (X - C σ)).IsRoot σ := by simp
      refine (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr
        ⟨(⟨⟨fun t : ℝ ↦ exp (I * σ * t), cexp_mem_polyDerivOpKer hσ⟩, ?_⟩ : LinearMap.ker L),
          fun h ↦ ?_⟩
      · refine Subtype.ext (_root_.funext fun t ↦ ?_)
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [polyDerivOp_cexp]
        simp
      · have := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
        simp at this
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ih hq0 (by
      simpa using LinearMap.finrank_le_finrank_of_injective (initialData_injective hq0)) hq] at hrn
    rw [hn] at hle
    omega

/-- **Dimension of the space of solutions.** The smooth solutions of `p(D_t) v = 0` form a space
of dimension `deg p`. For `p ≠ 0` this space is finite-dimensional
(`Polynomial.finiteDimensional_polyDerivOpKer`); for `p = 0` it is the infinite-dimensional space
of all smooth functions, whose `finrank` is `0` by convention. -/
theorem finrank_polyDerivOpKer (p : ℂ[X]) :
    Module.finrank ℂ (polyDerivOpKer p) = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- The solutions of `D_t^{n+1} v = 0` already form a space of dimension `n + 1`.
    refine natDegree_zero (R := ℂ) ▸ Module.finrank_of_not_finite fun hfin ↦ ?_
    have := Submodule.finrank_mono
      (polyDerivOpKer_le_of_dvd (dvd_zero (X ^ (Module.finrank ℂ (polyDerivOpKer 0) + 1))))
    rw [finrank_polyDerivOpKer_of_ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at this
    omega
  · exact finrank_polyDerivOpKer_of_ne_zero hp

end Polynomial
