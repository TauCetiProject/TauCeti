/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic

/-!
# Adding a coordinate to a Steinhaus sum

A zero coordinate leaves every Steinhaus moment unchanged. For exponents at least one,
adding an arbitrary coordinate can only increase the moment. These facts allow an independently
randomized initial value to be suppressed in upper martingale estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Prepending a zero vector leaves the Steinhaus moment unchanged at every real exponent. -/
@[simp]
theorem steinhausMoment_fin_cons_zero (p : ℝ) {n : ℕ} (x : Fin n → E) :
    steinhausMoment p (Fin.cons 0 x) = steinhausMoment p x := by
  have hr := independentPhases_addCircle (ι := Fin (n + 1))
  have hfull := hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment
    (Equiv.refl _) (Fin.cons 0 x) p
  have htail := (hr.precomp (Fin.succ_injective n)).eLpNorm_sum_smul_eq_ofReal_steinhausMoment
    (Equiv.refl _) x p
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] at hfull htail
  exact (ENNReal.ofReal_eq_ofReal_iff (steinhausMoment_nonneg _) (steinhausMoment_nonneg _)).mp
    (hfull.symm.trans htail)

/-- Suppressing one independently randomized coordinate costs no factor for `1 ≤ p`. -/
theorem steinhausMoment_le_fin_cons {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → E) (y : E) :
    steinhausMoment p x ≤ steinhausMoment p (Fin.cons y x) := by
  let c : Fin (n + 1) → ℂ := Fin.cons 0 (fun _ ↦ 1)
  have h := steinhausMoment_smul_le hp c
    (fun i ↦ by refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [c]) (Fin.cons y x)
  have heq : (fun i ↦ c i • (Fin.cons y x : Fin (n + 1) → E) i) = Fin.cons 0 x := by
    funext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [c]
  simpa only [heq, steinhausMoment_fin_cons_zero] using h

end TauCeti
