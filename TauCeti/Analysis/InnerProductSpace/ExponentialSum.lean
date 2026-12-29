/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Exponential sums on an inner product space

Let `E` be a real inner product space, `θ : ι → E` a family of frequencies and `c : ι →₀ ℂ` a
finitely supported family of coefficients. The *exponential sum* `x ↦ ∑ₙ cₙ exp (i ⟪x, θₙ⟫)` is the
linear combination `Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c` of Mathlib's
bounded continuous plane waves `BoundedContinuousFunction.innerProbChar`. It is smooth, and bounded
by `∑ₙ ‖cₙ‖`. The frequencies need not lie in a lattice, so the sum need not be periodic.

If the index set carries a negation with `θ₋ₙ = -θₙ` and `c₋ₙ` is the conjugate of `cₙ`, then the
sum is real. Both hypotheses are needed: see
`TauCeti.Examples.Analysis.PDE.Schrodinger.QuasiPeriodic`.

## Main results

* `TauCeti.linearCombination_innerProbChar_apply`: the value `∑ₙ cₙ exp (i ⟪x, θₙ⟫)` at `x`.
* `TauCeti.norm_linearCombination_innerProbChar_le`: the bound by `∑ₙ ‖cₙ‖`.
* `TauCeti.contDiff_linearCombination_innerProbChar`: exponential sums are smooth.
* `TauCeti.conj_linearCombination_innerProbChar`: exponential sums with `θ₋ₙ = -θₙ` and
  conjugate symmetric coefficients are real.
-/

public section

namespace TauCeti

open BoundedContinuousFunction Complex Finset
open scoped ComplexConjugate RealInnerProductSpace

variable {ι E : Type*}

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The value of an exponential sum at a point. -/
theorem linearCombination_innerProbChar_apply (θ : ι → E) (c : ι →₀ ℂ) (x : E) :
    Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c x =
      c.sum fun n a ↦ a * exp (⟪x, θ n⟫ * I) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, innerProbChar_apply]

/-- An exponential sum is bounded by the sum of the norms of its coefficients. -/
theorem norm_linearCombination_innerProbChar_le (θ : ι → E) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c‖ ≤ ∑ n ∈ c.support, ‖c n‖ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine norm_sum_le_of_le _ fun n _ ↦ (norm_smul_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_le zero_le_one).2 fun x ↦ ?_)
  rw [innerProbChar_apply, norm_exp_ofReal_mul_I]

/-- **Exponential sums with `θ₋ₙ = -θₙ` and conjugate symmetric coefficients are real**: if
`θ₋ₙ = -θₙ` and `c₋ₙ` is the conjugate of `cₙ`, then the exponential sum equals its conjugate. -/
theorem conj_linearCombination_innerProbChar [InvolutiveNeg ι] {θ : ι → E} {c : ι →₀ ℂ}
    (hθ : ∀ n, θ (-n) = -θ n) (hc : ∀ n, c (-n) = conj (c n)) (x : E) :
    conj (Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c x) =
      Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c x := by
  simp only [linearCombination_innerProbChar_apply, Finsupp.sum, map_sum]
  refine sum_nbij' (-·) (-·) ?_ ?_ (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) fun n _ ↦ ?_
  · simp [hc]
  · simp [hc]
  · rw [map_mul, conj_exp_inner_mul_I, hc, hθ]

end Seminormed

/-- **Exponential sums are smooth**, and in fact analytic. -/
theorem contDiff_linearCombination_innerProbChar [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : ι → E) (c : ι →₀ ℂ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (Finsupp.linearCombination ℂ (fun n ↦ innerProbChar (θ n)) c) := by
  rw [funext (linearCombination_innerProbChar_apply θ c)]
  refine ContDiff.sum fun n _ ↦ contDiff_const.mul (ContDiff.cexp ?_)
  exact (ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).mul contDiff_const

end TauCeti
