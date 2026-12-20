/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.ScalarLinear.TerminalValue

/-!
# The outer expansion of a two-point boundary value problem

Consider `ε u'' + a u' + b u = f` on `[0, 1]` with `a > 0`, so that the boundary layer sits at `0`.
Away from the layer the solution with `u 1 = β` has the formal expansion `∑ k, ε ^ k * u_k x`, whose
coefficients solve first-order equations with their values prescribed at `1`:

`a u₀' + b u₀ = f`, `u₀ 1 = β`, and `a u_{k+1}' + b u_{k+1} = -u_k''`, `u_{k+1} 1 = 0`.

This file defines the coefficients `TauCeti.outerCoeff a b f β k` by the variation of constants
formula and proves that they solve this recursion. On an open interval containing `1` on which `a`
does not vanish, `u_k` is of class `C^(m + 1)` when `a`, `b`, `f` are of class `C^(m + k)`: each
step of the recursion costs one derivative. In particular all the coefficients are smooth for
smooth data.

Only `a ≠ 0` is used; the sign of `a` decides where the layer sits, not whether the recursion can be
solved.

## Main definitions

* `TauCeti.outerCoeff a b f β k`: the `k`-th outer coefficient.

## Main results

* `TauCeti.contDiffOn_outerCoeff`: the smoothness of the coefficients.
* `TauCeti.mul_deriv_outerCoeff_zero_add`, `TauCeti.mul_deriv_outerCoeff_succ_add`: the first-order
  equations.
* `TauCeti.outerCoeff_zero_apply_one`, `TauCeti.outerCoeff_succ_apply_one`: the values at `1`.
* `TauCeti.outerCoeff_zero_congr`: the leading coefficient on an order-connected set containing `1`
  only depends on the data on that set.
* `TauCeti.outerCoeff_spec`: for smooth data with `a ≠ 0` on `[0, 1]`, all of this on `[0, 1]`.

## References

* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*, Applied
  Mathematical Sciences 89, Springer, 1991, §3A, p. 93.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

/-- The outer coefficients of `ε u'' + a u' + b u = f`, `u 1 = β`, by variation of constants. On
an interval containing `1` on which `a` does not vanish and the data are sufficiently smooth, `u₀`
solves `a u₀' + b u₀ = f` with `u₀ 1 = β`, and `u_{k+1}` solves `a u' + b u = -u_k''` with
`u 1 = 0`. -/
noncomputable def outerCoeff (a b f : ℝ → ℝ) (β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x ↦ Real.exp (∫ s in x..1, b s / a s) * β -
      ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) * (f r / a r)
  | k + 1 => fun x ↦ ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) *
      (iteratedDeriv 2 (outerCoeff a b f β k) r / a r)

variable {a b f : ℝ → ℝ} {β : ℝ}

/-- The leading outer coefficient, as given by variation of constants. -/
theorem outerCoeff_zero_apply (a b f : ℝ → ℝ) (β x : ℝ) :
    outerCoeff a b f β 0 x = Real.exp (∫ s in x..1, b s / a s) * β -
      ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) * (f r / a r) := by
  rw [outerCoeff]

/-- The outer coefficient of order `k + 1`, from the second derivative of the previous one. -/
theorem outerCoeff_succ_apply (a b f : ℝ → ℝ) (β : ℝ) (k : ℕ) (x : ℝ) :
    outerCoeff a b f β (k + 1) x = ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) *
      (iteratedDeriv 2 (outerCoeff a b f β k) r / a r) := by
  rw [outerCoeff]

/-- The leading outer coefficient takes the prescribed value at `1`. -/
@[simp]
theorem outerCoeff_zero_apply_one (a b f : ℝ → ℝ) (β : ℝ) : outerCoeff a b f β 0 1 = β := by
  simp [outerCoeff_zero_apply]

/-- The higher outer coefficients vanish at `1`. -/
@[simp]
theorem outerCoeff_succ_apply_one (a b f : ℝ → ℝ) (β : ℝ) (k : ℕ) :
    outerCoeff a b f β (k + 1) 1 = 0 := by
  simp [outerCoeff_succ_apply]

/-- On an order-connected set containing `1`, the leading outer coefficient only depends on the
values of the data on that set. -/
theorem outerCoeff_zero_congr {a' b' f' : ℝ → ℝ} {J : Set ℝ} (hJc : J.OrdConnected)
    (h1 : (1 : ℝ) ∈ J) (ha : EqOn a a' J) (hb : EqOn b b' J) (hf : EqOn f f' J) (β : ℝ) :
    EqOn (outerCoeff a b f β 0) (outerCoeff a' b' f' β 0) J := by
  intro x hx
  have hsub {y : ℝ} (hy : y ∈ J) : uIcc x y ⊆ J := hJc.uIcc_subset hx hy
  have hint {y : ℝ} (hy : y ∈ J) : ∫ s in x..y, b s / a s = ∫ s in x..y, b' s / a' s :=
    intervalIntegral.integral_congr fun s hs ↦ by simp only [ha (hsub hy hs), hb (hsub hy hs)]
  rw [outerCoeff_zero_apply, outerCoeff_zero_apply, hint h1]
  congr 1
  exact intervalIntegral.integral_congr fun r hr ↦ by
    simp only [hint (hsub h1 hr), ha (hsub h1 hr), hf (hsub h1 hr)]

/-- The leading outer coefficient in the form of the variation of constants formula. -/
private theorem outerCoeff_zero_eq (a b f : ℝ → ℝ) (β : ℝ) :
    outerCoeff a b f β 0 = fun x ↦ Real.exp (∫ s in x..1, b s / a s) • β -
      ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) • (f r / a r) := by
  funext x
  simp only [outerCoeff_zero_apply, smul_eq_mul]

/-- The outer coefficient of order `k + 1` in the form of the variation of constants formula with
right-hand side `-u_k'' / a` and the value `0` at `1`. -/
private theorem outerCoeff_succ_eq (a b f : ℝ → ℝ) (β : ℝ) (k : ℕ) :
    outerCoeff a b f β (k + 1) = fun x ↦ Real.exp (∫ s in x..1, b s / a s) • (0 : ℝ) -
      ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) •
        (-iteratedDeriv 2 (outerCoeff a b f β k) r / a r) := by
  funext x
  simp only [outerCoeff_succ_apply, smul_eq_mul, mul_zero, neg_div, mul_neg,
    intervalIntegral.integral_neg, sub_neg_eq_add, zero_add]

section OpenInterval

variable {J : Set ℝ}

/-- **Smoothness of the outer coefficients.** Let `J` be an open interval containing `1` on which
`a` does not vanish. If `a`, `b`, `f` are of class `C^(m + k)` on `J`, then the `k`-th outer
coefficient is of class `C^(m + 1)` on `J`. The order `m` may be infinite. -/
theorem contDiffOn_outerCoeff (hJ : IsOpen J) (hJc : J.OrdConnected) (h1 : (1 : ℝ) ∈ J)
    (ha0 : ∀ x ∈ J, a x ≠ 0) {m : ℕ∞} {k : ℕ} (ha : ContDiffOn ℝ (m + k) a J)
    (hb : ContDiffOn ℝ (m + k) b J) (hf : ContDiffOn ℝ (m + k) f J) :
    ContDiffOn ℝ (m + 1) (outerCoeff a b f β k) J := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ha hb hf
    rw [outerCoeff_zero_eq]
    exact contDiffOn_exp_integral_smul_sub_integral hJ hJc (hb.fun_div ha ha0)
      (hf.fun_div ha ha0) h1 β
  | succ k ih =>
    have hm : (m : WithTop ℕ∞) + (k + 1 : ℕ) = (m + 1 : ℕ∞) + k := by
      push_cast
      ring
    have hle : (m : WithTop ℕ∞) ≤ m + (k + 1 : ℕ) := le_self_add
    have hu : ContDiffOn ℝ m (iteratedDeriv 2 (outerCoeff a b f β k)) J :=
      ContDiffOn.iteratedDeriv_of_isOpen (by
        -- the order `m + 2` as `(m + 1) + 1`, the smoothness order of `outerCoeff` at `m + 1`
        rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc]
        exact_mod_cast ih (hm ▸ ha) (hm ▸ hb) (hm ▸ hf)) hJ
    rw [outerCoeff_succ_eq]
    exact contDiffOn_exp_integral_smul_sub_integral hJ hJc
      ((hb.of_le hle).fun_div (ha.of_le hle) ha0) (hu.neg.fun_div (ha.of_le hle) ha0) h1 0

/-- The variation of constants formula with coefficient `b / a` and right-hand side `g / a` solves
`a u' + b u = g`. -/
private theorem mul_deriv_add_of_eq (hJc : J.OrdConnected) (h1 : (1 : ℝ) ∈ J)
    (ha0 : ∀ x ∈ J, a x ≠ 0) (ha : ContinuousOn a J) (hb : ContinuousOn b J) {g u : ℝ → ℝ}
    (hg : ContinuousOn g J) (hu : u = fun x ↦ Real.exp (∫ s in x..1, b s / a s) • β -
      ∫ r in x..1, Real.exp (∫ s in x..r, b s / a s) • (g r / a r)) {x : ℝ} (hx : J ∈ nhds x) :
    a x * deriv u x + b x * u x = g x := by
  have h : HasDerivAt u (g x / a x - (b x / a x) • u x) x := by
    rw [hu]
    exact hasDerivAt_exp_integral_smul_sub_integral hJc (hb.div ha ha0) (hg.div ha ha0) h1
      β hx
  have := ha0 x (mem_of_mem_nhds hx)
  rw [h.deriv, smul_eq_mul]
  field_simp
  ring

/-- **The leading outer equation** `a u₀' + b u₀ = f`, on an order-connected neighbourhood `J` of
`x` containing `1` on which `a`, `b`, `f` are continuous and `a` does not vanish. -/
theorem mul_deriv_outerCoeff_zero_add (hJc : J.OrdConnected) (h1 : (1 : ℝ) ∈ J)
    (ha0 : ∀ x ∈ J, a x ≠ 0) (ha : ContinuousOn a J) (hb : ContinuousOn b J)
    (hf : ContinuousOn f J) {x : ℝ} (hx : J ∈ nhds x) :
    a x * deriv (outerCoeff a b f β 0) x + b x * outerCoeff a b f β 0 x = f x :=
  mul_deriv_add_of_eq hJc h1 ha0 ha hb hf (outerCoeff_zero_eq a b f β) hx

/-- **The outer recursion** `a u_{k+1}' + b u_{k+1} = -u_k''` on an open interval `J` containing `1`
on which `a`, `b`, `f` are of class `C^(k + 1)` and `a` does not vanish. -/
theorem mul_deriv_outerCoeff_succ_add (hJ : IsOpen J) (hJc : J.OrdConnected) (h1 : (1 : ℝ) ∈ J)
    (ha0 : ∀ x ∈ J, a x ≠ 0) {k : ℕ} (ha : ContDiffOn ℝ (k + 1) a J)
    (hb : ContDiffOn ℝ (k + 1) b J) (hf : ContDiffOn ℝ (k + 1) f J) {x : ℝ} (hx : x ∈ J) :
    a x * deriv (outerCoeff a b f β (k + 1)) x + b x * outerCoeff a b f β (k + 1) x =
      -iteratedDeriv 2 (outerCoeff a b f β k) x := by
  have hu : ContDiffOn ℝ 0 (iteratedDeriv 2 (outerCoeff a b f β k)) J :=
    ContDiffOn.iteratedDeriv_of_isOpen (by
      rw [add_comm] at ha hb hf
      -- the order `0 + 2` as `2`, the smoothness order of `outerCoeff` at `1 + 1`
      rw [Nat.cast_ofNat, zero_add]
      exact_mod_cast contDiffOn_outerCoeff (β := β) (m := 1) hJ hJc h1 ha0 ha hb hf) hJ
  exact mul_deriv_add_of_eq hJc h1 ha0 ha.continuousOn hb.continuousOn hu.continuousOn.fun_neg
    (outerCoeff_succ_eq a b f β k) (hJ.mem_nhds hx)

end OpenInterval

/-- **The outer expansion on `[0, 1]`.** Let `a`, `b`, `f` be smooth with `a ≠ 0` on `[0, 1]`. Each
outer coefficient `u_k` is smooth on `[0, 1]`; `a u₀' + b u₀ = f` and `a u_k' + b u_k = -u_{k-1}''`
for `k ≥ 1`, at every point of `[0, 1]`, with two-sided derivatives at the endpoints as well; and
`u₀ 1 = β`, `u_k 1 = 0` for `k ≥ 1`. -/
theorem outerCoeff_spec (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (ha0 : ∀ x ∈ Icc (0 : ℝ) 1, a x ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (outerCoeff a b f β k) (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, a x * deriv (outerCoeff a b f β k) x + b x * outerCoeff a b f β k x =
        if k = 0 then f x else -iteratedDeriv 2 (outerCoeff a b f β (k - 1)) x) ∧
      outerCoeff a b f β k 1 = if k = 0 then β else 0 := by
  -- An open interval containing `[0, 1]` on which `a` does not vanish.
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hU : IsOpen {x | a x ≠ 0} := isOpen_ne_fun ha.continuous continuous_const
  set J := connectedComponentIn {x | a x ≠ 0} 1
  have hJ : IsOpen J := hU.connectedComponentIn
  have hJc : J.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hIJ : Icc 0 1 ⊆ J := isPreconnected_Icc.subset_connectedComponentIn h1 ha0
  have haJ : ∀ x ∈ J, a x ≠ 0 := fun x hx ↦ connectedComponentIn_subset _ _ hx
  refine ⟨?_, fun x hx ↦ ?_, ?_⟩
  · have h := contDiffOn_outerCoeff (β := β) (m := ⊤) (k := k) hJ hJc (hIJ h1) haJ
      (ha.contDiffOn.of_le (by simp)) (hb.contDiffOn.of_le (by simp))
      (hf.contDiffOn.of_le (by simp))
    exact (h.of_le le_self_add).mono hIJ
  · cases k with
    | zero =>
      simpa using mul_deriv_outerCoeff_zero_add hJc (hIJ h1) haJ ha.continuous.continuousOn
        hb.continuous.continuousOn hf.continuous.continuousOn (hJ.mem_nhds (hIJ hx))
    | succ k =>
      have hk : ((k : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
      simpa using mul_deriv_outerCoeff_succ_add hJ hJc (hIJ h1) haJ (ha.of_le hk).contDiffOn
        (hb.of_le hk).contDiffOn (hf.of_le hk).contDiffOn (hIJ hx)
  · cases k <;> simp

end TauCeti
