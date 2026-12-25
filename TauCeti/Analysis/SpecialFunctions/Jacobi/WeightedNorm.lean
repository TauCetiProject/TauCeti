/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Squared norms for Jacobi measures

`TauCeti.weightedNormSq` takes extended nonnegative real values so that finiteness
characterizes square integrability for almost everywhere strongly measurable functions.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal

namespace TauCeti

section NormSq

variable {E : Type*} {α β : ℝ}

/-- The squared weighted norm `∫ ‖g‖² (1 - x) ^ α (1 + x) ^ β dx` over `(-1, 1)`, as an extended
nonnegative real. -/
def weightedNormSq [ENorm E] (α β : ℝ) (g : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ x, ‖g x‖ₑ ^ 2 ∂jacobiMeasure α β

/-- The squared weighted norm, unfolded. -/
theorem weightedNormSq_def [ENorm E] (α β : ℝ) (g : ℝ → E) :
    weightedNormSq α β g = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂jacobiMeasure α β :=
  (rfl)

/-- The squared weighted norm depends only on the values of the function on `(-1, 1)`. -/
theorem weightedNormSq_congr [ENorm E] {g h : ℝ → E} (H : EqOn g h (Ioo (-1) 1)) :
    weightedNormSq α β g = weightedNormSq α β h :=
  lintegral_congr_ae ((ae_mem_Ioo_jacobiMeasure α β).mono fun x hx ↦ by simp only [H hx])

/-- For a square integrable function the squared weighted norm is the integral of `‖g‖²`. -/
theorem weightedNormSq_eq_ofReal_integral [SeminormedAddGroup E] {g : ℝ → E}
    (hg : MemLp g 2 (jacobiMeasure α β)) :
    weightedNormSq α β g = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂jacobiMeasure α β) :=
  hg.ofReal_integral_norm_sq_eq_lintegral_enorm.symm

/-- The squared weighted norm of an almost everywhere strongly measurable function is finite
exactly when the function is square integrable for the Jacobi measure. -/
theorem weightedNormSq_lt_top_iff [TopologicalSpace E] [ENorm E] {g : ℝ → E}
    (hg : AEStronglyMeasurable g (jacobiMeasure α β)) :
    weightedNormSq α β g < ⊤ ↔ MemLp g 2 (jacobiMeasure α β) :=
  hg.memLp_two_iff_lintegral_enorm_sq_lt_top.symm

end NormSq

end TauCeti
