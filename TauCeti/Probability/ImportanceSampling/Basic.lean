/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Importance weights

`Measure.importanceWeight` is the real-valued Radon–Nikodym weight for a target and a proposal.
`Measure.integral_mul_importanceWeight` uses the Lebesgue decomposition to identify the part
of the target integral recovered by weighting the proposal.
-/

public section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The importance weight of a target measure `p` relative to a proposal measure `q` is the
real value of their Radon–Nikodym derivative. -/
noncomputable def MeasureTheory.Measure.importanceWeight (p q : Measure α) (x : α) : ℝ :=
  (p.rnDeriv q x).toReal

/-- Evaluating the importance weight at `x` gives the real Radon–Nikodym derivative there. -/
-- Not `@[simp]`: unfolding would erase the named weight from downstream formulas.
theorem MeasureTheory.Measure.importanceWeight_apply (p q : Measure α) (x : α) :
    p.importanceWeight q x = (p.rnDeriv q x).toReal := by
  rw [Measure.importanceWeight]

/-- The importance weight is measurable as a function of its sample point. -/
@[fun_prop] theorem MeasureTheory.Measure.measurable_importanceWeight (p q : Measure α) :
    Measurable (p.importanceWeight q) := by
  exact (p.measurable_rnDeriv q).ennreal_toReal

/-- The importance weight is nonnegative at every sample point. -/
@[simp] theorem MeasureTheory.Measure.importanceWeight_nonneg (p q : Measure α) (x : α) :
    0 ≤ p.importanceWeight q x := by
  rw [Measure.importanceWeight_apply]
  exact ENNReal.toReal_nonneg

/-- If the target `p` admits a Lebesgue decomposition relative to the proposal `q`, the
weighted proposal integral of a `p`-integrable function omits exactly the integral against
the singular part of `p`. This is the density identity in Owen, *Monte Carlo theory, methods
and examples*, §9.1, with the singular contribution made explicit. -/
theorem MeasureTheory.Measure.integral_mul_importanceWeight {p : Measure α} (q : Measure α)
    [p.HaveLebesgueDecomposition q] {f : α → ℝ} (hf : Integrable f p) :
    ∫ x, f x * p.importanceWeight q x ∂q = (∫ x, f x ∂p) - ∫ x, f x ∂(p.singularPart q) := by
  have hd : Integrable f (q.withDensity (p.rnDeriv q)) :=
    hf.mono_measure (Measure.withDensity_rnDeriv_le p q)
  have hs : Integrable f (p.singularPart q) :=
    hf.mono_measure (Measure.singularPart_le p q)
  have hsplit : (∫ x, f x ∂p) =
      (∫ x, f x ∂(q.withDensity (p.rnDeriv q))) + ∫ x, f x ∂(p.singularPart q) := by
    calc
      _ = ∫ x, f x ∂(q.withDensity (p.rnDeriv q) + p.singularPart q) :=
        congrArg (fun μ : Measure α ↦ ∫ x, f x ∂μ) (p.rnDeriv_add_singularPart q).symm
      _ = _ := integral_add_measure hd hs
  have hweighted : (∫ x, f x ∂(q.withDensity (p.rnDeriv q))) =
      ∫ x, f x * p.importanceWeight q x ∂q := by
    rw [hd.integral_withDensity_eq_integral_toReal_smul (p.measurable_rnDeriv q).aemeasurable]
    refine integral_congr_ae (ae_of_all q fun x ↦ ?_)
    simp only [MeasureTheory.Measure.importanceWeight_apply, smul_eq_mul, mul_comm]
  rw [← hweighted, hsplit, add_sub_cancel_right]
