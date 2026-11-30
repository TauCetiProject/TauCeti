/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Formal Taylor power series at zero for complex functions

For `f : ℂ → ℂ`, `TauCeti.taylorAtZero f : PowerSeries ℂ` is the formal power series whose `n`-th
coefficient is `iteratedDeriv n f 0 / n !`.

For functions analytic at `0`, `taylorAtZero` is a `ℂ`-algebra homomorphism: it respects constants,
sums, products, powers, and polynomial evaluation (`taylorAtZero_const`, `taylorAtZero_add`,
`taylorAtZero_mul`, `taylorAtZero_pow`, `taylorAtZero_eval`). Rescaling the argument by `a : ℂ`
rescales the formal power series (`taylorAtZero_comp_mul`, without assuming analyticity), and an
entire function is determined by its Taylor series at `0` (`eq_of_taylorAtZero_eq`).

## Main definitions and results

* `TauCeti.taylorAtZero`: formal power series `∑ (iteratedDeriv n f 0 / n !) X ^ n`.
* `TauCeti.coeff_taylorAtZero`, `TauCeti.constantCoeff_taylorAtZero`: coefficient and constant
  term formulas.
* `TauCeti.taylorAtZero_const`, `TauCeti.taylorAtZero_comp_mul`: constants and argument rescaling.
* `TauCeti.eq_of_taylorAtZero_eq`: two entire functions with the same Taylor series at `0` agree.
* `TauCeti.taylorAtZero_add`, `TauCeti.taylorAtZero_mul`, `TauCeti.taylorAtZero_eval`,
  `TauCeti.taylorAtZero_pow`: algebra rules for functions analytic at `0`.

## Provenance

Adapted from `New.taylorAtZero` and `New.coeff_taylorAtZero` through `New.taylorAtZero_pow` in
`grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

open PowerSeries Finset Nat AnalyticAt Complex

/-- The formal Taylor power series of `f : ℂ → ℂ` at `0`, whose `n`-th coefficient is
`iteratedDeriv n f 0 / n !`. -/
noncomputable def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n !

/-- The `n`-th coefficient of `taylorAtZero f` is `iteratedDeriv n f 0 / n !`. -/
@[simp]
theorem coeff_taylorAtZero {f : ℂ → ℂ} (n : ℕ) :
    coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! :=
  coeff_mk n _

/-- The constant coefficient of `taylorAtZero f` is `f 0`. -/
@[simp]
theorem constantCoeff_taylorAtZero {f : ℂ → ℂ} : constantCoeff (taylorAtZero f) = f 0 := by
  simp [← coeff_zero_eq_constantCoeff]

/-- The Taylor series at `0` of a constant function `c` is the constant power series `C c`. -/
@[simp]
theorem taylorAtZero_const (c : ℂ) : (taylorAtZero fun _ : ℂ ↦ c) = C c := by
  ext ⟨_ | n⟩ <;> simp [iteratedDeriv_const]

/-- The Taylor series at `0` of `z ↦ f (a * z)` is `PowerSeries.rescale a (taylorAtZero f)`.
No analyticity hypothesis is needed. -/
@[simp]
theorem taylorAtZero_comp_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z : ℂ ↦ f (a * z)) = rescale a (taylorAtZero f) := by
  have h_deriv (n : ℕ) : iteratedDeriv n (fun z : ℂ ↦ f (a * z)) =
      fun z : ℂ ↦ a ^ n * iteratedDeriv n f (a * z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      ext z
      simp [iteratedDeriv_succ, ih, deriv_comp_mul_left, _root_.pow_succ, mul_assoc]
  ext n
  simp [h_deriv, mul_div_assoc]

/-- Two entire functions with the same Taylor series at `0` are equal. -/
theorem eq_of_taylorAtZero_eq {f g : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : taylorAtZero f = taylorAtZero g) : f = g := by
  ext z
  rw [← taylorSeries_eq_of_entire' 0 z hf_diff, ← taylorSeries_eq_of_entire' 0 z hg_diff]
  simp [inv_mul_eq_div, ← coeff_taylorAtZero, h_eq]

/-- The Taylor series at `0` of a sum of two functions analytic at `0` is the sum of their Taylor
series. -/
@[simp]
theorem taylorAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z + g z) = taylorAtZero f + taylorAtZero g := by
  ext n
  simp [iteratedDeriv_fun_add, hf.contDiffAt, hg.contDiffAt, add_div]

/-- The Taylor series at `0` of a product of two functions analytic at `0` is the product of their
Taylor series. -/
@[simp]
theorem taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z * g z) = taylorAtZero f * taylorAtZero g := by
  ext n
  simp only [coeff_mul, coeff_taylorAtZero, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    sum_div, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [cast_choose ℂ (mem_range_succ_iff.1 hi)]
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- For `f` analytic at `0` and a polynomial `P : Polynomial ℂ`, the Taylor series at `0` of
`P ∘ f` is `Polynomial.aeval (taylorAtZero f) P`. -/
@[simp]
theorem taylorAtZero_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : Polynomial ℂ) :
    taylorAtZero (fun z : ℂ ↦ P.eval (f z)) = Polynomial.aeval (taylorAtZero f) P := by
  have h_ana (Q : Polynomial ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ Q.eval (f z)) 0 := by
    induction Q using Polynomial.recOnHorner with
    | M0 => simpa using analyticAt_const
    | MC Q c _ _ ih =>
      simpa only [Polynomial.eval_add, Polynomial.eval_C] using ih.fun_add analyticAt_const
    | MX Q _ ih =>
      simpa only [Polynomial.eval_mul, Polynomial.eval_X] using ih.fun_mul hf
  induction P using Polynomial.recOnHorner with
  | M0 => simp
  | MC P c _ _ ih =>
    simp only [Polynomial.eval_add, Polynomial.eval_C, map_add, Polynomial.aeval_C,
      taylorAtZero_add (h_ana P) analyticAt_const, ih, taylorAtZero_const]
    rfl
  | MX P _ ih =>
    simp only [Polynomial.eval_mul, Polynomial.eval_X, map_mul, Polynomial.aeval_X,
      taylorAtZero_mul (h_ana P) hf, ih]

/-- The Taylor series at `0` of `f ^ n` is `(taylorAtZero f) ^ n` for `f` analytic at `0`. -/
@[simp]
theorem taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorAtZero (fun z : ℂ ↦ f z ^ n) = taylorAtZero f ^ n := by
  simpa using taylorAtZero_eval hf (Polynomial.X ^ n)

end TauCeti
