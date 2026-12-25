/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential sums on an inner product space

Let `E` be a real inner product space, `θ : ι → E` a family of frequencies and `c : ι →₀ ℂ` a
finitely supported family of coefficients. The *exponential sum*
`x ↦ ∑ₙ cₙ exp (i ⟪θₙ, x⟫)` is smooth, and bounded by `∑ₙ ‖cₙ‖`. The frequencies need not lie in a
lattice, so the sum need not be periodic.

If the index set carries a negation with `θ₋ₙ = -θₙ` and `c₋ₙ` is the conjugate of `cₙ`, then the
sum is real. Both hypotheses are needed: see
`TauCeti.Examples.Analysis.PDE.Schrodinger.QuasiPeriodic`.

## Main definitions

* `TauCeti.exponentialSum θ c`: the function `x ↦ ∑ₙ cₙ exp (i ⟪θₙ, x⟫)`.

## Main results

* `TauCeti.norm_exponentialSum_le`: the bound by `∑ₙ ‖cₙ‖`.
* `TauCeti.contDiff_exponentialSum`: exponential sums are smooth.
* `TauCeti.conj_exponentialSum`: exponential sums with conjugate symmetric coefficients are real.
-/

public section

noncomputable section

namespace TauCeti

open Complex Finset
open scoped ComplexConjugate RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **exponential sum** `x ↦ ∑ₙ cₙ exp (i ⟪θₙ, x⟫)` with frequencies `θ` and finitely
supported coefficients `c`. -/
def exponentialSum (θ : ι → E) (c : ι →₀ ℂ) (x : E) : ℂ :=
  c.sum fun n a ↦ a * exp (⟪θ n, x⟫ * I)

theorem exponentialSum_apply (θ : ι → E) (c : ι →₀ ℂ) (x : E) :
    exponentialSum θ c x = ∑ n ∈ c.support, c n * exp (⟪θ n, x⟫ * I) :=
  (rfl)

/-- An exponential sum may be taken over any finite set containing the support of the
coefficients. -/
theorem exponentialSum_apply_of_support_subset (θ : ι → E) {c : ι →₀ ℂ} {s : Finset ι}
    (hs : c.support ⊆ s) (x : E) :
    exponentialSum θ c x = ∑ n ∈ s, c n * exp (⟪θ n, x⟫ * I) :=
  c.sum_of_support_subset hs _ fun _ _ ↦ zero_mul _

@[simp]
theorem exponentialSum_zero (θ : ι → E) : exponentialSum θ 0 = 0 :=
  funext fun _ ↦ Finsupp.sum_zero_index

@[simp]
theorem exponentialSum_single (θ : ι → E) (n : ι) (a : ℂ) (x : E) :
    exponentialSum θ (.single n a) x = a * exp (⟪θ n, x⟫ * I) :=
  Finsupp.sum_single_index (zero_mul _)

@[simp]
theorem exponentialSum_add (θ : ι → E) (c d : ι →₀ ℂ) :
    exponentialSum θ (c + d) = exponentialSum θ c + exponentialSum θ d := by
  classical
  exact funext fun _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

@[simp]
theorem exponentialSum_smul (θ : ι → E) (a : ℂ) (c : ι →₀ ℂ) :
    exponentialSum θ (a • c) = a • exponentialSum θ c :=
  funext fun _ ↦ (Finsupp.sum_smul_index fun _ ↦ zero_mul _).trans <| by
    simp only [mul_assoc, Pi.smul_apply, smul_eq_mul, exponentialSum, Finsupp.sum, mul_sum]

/-- An exponential sum is bounded by the sum of the norms of its coefficients. -/
theorem norm_exponentialSum_le (θ : ι → E) (c : ι →₀ ℂ) (x : E) :
    ‖exponentialSum θ c x‖ ≤ ∑ n ∈ c.support, ‖c n‖ := by
  rw [exponentialSum_apply]
  exact norm_sum_le_of_le _ fun n _ ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- **Exponential sums are smooth**, and in fact analytic. -/
@[fun_prop]
theorem contDiff_exponentialSum (θ : ι → E) (c : ι →₀ ℂ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (exponentialSum θ c) := by
  refine ContDiff.sum fun n _ ↦ contDiff_const.mul (ContDiff.cexp ?_)
  exact (ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)).mul contDiff_const

@[fun_prop]
theorem continuous_exponentialSum (θ : ι → E) (c : ι →₀ ℂ) : Continuous (exponentialSum θ c) :=
  (contDiff_exponentialSum θ c (m := 0)).continuous

/-- **Exponential sums with conjugate symmetric coefficients are real**: if `θ₋ₙ = -θₙ` and `c₋ₙ`
is the conjugate of `cₙ`, then the exponential sum equals its conjugate. -/
theorem conj_exponentialSum [InvolutiveNeg ι] {θ : ι → E} {c : ι →₀ ℂ}
    (hθ : ∀ n, θ (-n) = -θ n) (hc : ∀ n, c (-n) = conj (c n)) (x : E) :
    conj (exponentialSum θ c x) = exponentialSum θ c x := by
  rw [exponentialSum_apply, map_sum]
  refine sum_nbij' (-·) (-·) ?_ ?_ (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) fun n _ ↦ ?_
  · simp [hc]
  · simp [hc]
  · simp [hc, hθ, ← exp_conj]

end TauCeti
