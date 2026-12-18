/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Combinatorics.Enumerative.Stirling.Sum

/-!
# Euler differentiation and its Stirling expansion

For a complex function `f`, the Euler derivative is `q ↦ q * deriv f q`. This file proves that
Euler differentiation preserves analyticity and expands every Euler iterate as a finite linear
combination of ordinary derivatives with Stirling-number coefficients.
-/

public noncomputable section

open scoped BigOperators

namespace TauCeti

/-- The Euler derivative `q d/dq` of a complex function. -/
def eulerDeriv (f : ℂ → ℂ) : ℂ → ℂ := fun q => q * deriv f q

/-- Evaluation of the Euler derivative. -/
@[simp] theorem eulerDeriv_apply (f : ℂ → ℂ) (q : ℂ) :
    eulerDeriv f q = q * deriv f q := (rfl)

end TauCeti

open TauCeti

/-- Euler differentiation preserves analyticity at a point. -/
theorem AnalyticAt.eulerDeriv {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (TauCeti.eulerDeriv f) q :=
  analyticAt_id.mul hf.deriv

/-- Every Euler iterate is analytic at an analytic point. -/
theorem AnalyticAt.eulerDeriv_iterate {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q) (j : ℕ) :
    AnalyticAt ℂ ((TauCeti.eulerDeriv^[j]) f) q := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.eulerDeriv

namespace TauCeti

private lemma deriv_stirling_term {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q)
    (j l : ℕ) :
    deriv (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z) q =
      (Nat.stirlingSecond j l : ℂ) *
        ((l : ℂ) * q ^ (l - 1) * iteratedDeriv l f q +
          q ^ l * iteratedDeriv (l + 1) f q) := by
  have hp := (hasDerivAt_id q).pow l
  have hd : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f q) q := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
    rw [Function.iterate_succ_apply']
    exact (hf.iterated_deriv l).differentiableAt.hasDerivAt
  have hfun :
      (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z) =
        (fun z => (Nat.stirlingSecond j l : ℂ) * z ^ l) * iteratedDeriv l f := by
    funext z
    rfl
  rw [hfun]
  convert ((hp.const_mul (Nat.stirlingSecond j l : ℂ)).mul hd).deriv using 1 <;>
    simp only [id_eq, Pi.pow_apply]
  ring

/-- Euler iterates are linear combinations of ordinary derivatives with Stirling coefficients. -/
theorem eulerDeriv_iterate_eq_stirling {f : ℂ → ℂ} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    ∀ j, (eulerDeriv^[j]) f q =
      ∑ l ∈ Finset.range (j + 1), (Nat.stirlingSecond j l : ℂ) * q ^ l * iteratedDeriv l f q := by
  intro j
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [eulerDeriv_apply]
      have hev : (eulerDeriv^[j]) f =ᶠ[nhds q] fun z =>
          ∑ l ∈ Finset.range (j + 1),
            (Nat.stirlingSecond j l : ℂ) * z ^ l * iteratedDeriv l f z := by
        filter_upwards [hf.eventually_analyticAt] with z hz
        exact ih hz
      rw [hev.deriv_eq]
      rw [deriv_fun_sum]
      · simp_rw [deriv_stirling_term hf j]
        rw [Finset.mul_sum]
        have hmul (l : ℕ) :
            q * ((Nat.stirlingSecond j l : ℂ) *
              ((l : ℂ) * q ^ (l - 1) * iteratedDeriv l f q +
                q ^ l * iteratedDeriv (l + 1) f q)) =
              (Nat.stirlingSecond j l : ℂ) *
                ((l : ℂ) * (q ^ l * iteratedDeriv l f q) +
                  q ^ (l + 1) * iteratedDeriv (l + 1) f q) := by
          cases l <;> simp [pow_succ] <;> ring
        simp_rw [hmul]
        simpa [mul_assoc] using
          Nat.sum_stirlingSecond_mul_add_shift
            (fun l => q ^ l * iteratedDeriv l f q) j
      · intro l _
        rw [iteratedDeriv_eq_iterate]
        have hc : AnalyticAt ℂ (fun _ : ℂ => (Nat.stirlingSecond j l : ℂ)) q :=
          analyticAt_const
        have ha := ((hc.mul (analyticAt_id.pow l)).mul
          (hf.iterated_deriv l)).differentiableAt
        convert ha using 1
        funext z
        simp only [Pi.mul_apply, Pi.pow_apply, id_eq]

end TauCeti
