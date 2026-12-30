/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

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

/-- The squared weighted norm depends only on the almost-everywhere class. -/
theorem weightedNormSq_congr [ENorm E] {g h : ℝ → E} (H : g =ᵐ[jacobiMeasure α β] h) :
    weightedNormSq α β g = weightedNormSq α β h :=
  lintegral_congr_ae (H.mono fun x hx ↦ by simp only [hx])

/-- Only values on the open interval contribute to the squared weighted norm. -/
theorem weightedNormSq_congr_of_eqOn [ENorm E] {g h : ℝ → E} (H : EqOn g h (Ioo (-1) 1)) :
    weightedNormSq α β g = weightedNormSq α β h :=
  weightedNormSq_congr ((ae_mem_Ioo_jacobiMeasure α β).mono fun _ hx ↦ H hx)

/-- The zero function has zero squared weighted norm. -/
@[simp] theorem weightedNormSq_zero [TopologicalSpace E] [ESeminormedAddMonoid E] :
    weightedNormSq α β (0 : ℝ → E) = 0 := by
  simp [weightedNormSq]

/-- The squared weighted norm of a function with a.e. measurable norm vanishes
exactly
when the function vanishes almost everywhere for the Jacobi measure. -/
theorem weightedNormSq_eq_zero_iff [TopologicalSpace E] [ENormedAddMonoid E] {g : ℝ → E}
    (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) (jacobiMeasure α β)) :
    weightedNormSq α β g = 0 ↔ g =ᵐ[jacobiMeasure α β] 0 := by
  rw [weightedNormSq, lintegral_eq_zero_iff' (hg.pow_const 2)]
  simp [Filter.EventuallyEq]

/-- Negation preserves the squared weighted norm. -/
@[simp] theorem weightedNormSq_neg [SeminormedAddGroup E] (g : ℝ → E) :
    weightedNormSq α β (-g) = weightedNormSq α β g := by
  simp [weightedNormSq]

/-- Squared weighted distance is symmetric. -/
theorem weightedNormSq_sub_comm [SeminormedAddGroup E] (g h : ℝ → E) :
    weightedNormSq α β (g - h) = weightedNormSq α β (h - g) := by
  rw [← neg_sub, weightedNormSq_neg]

/-- Scaling a function scales its squared weighted norm by the squared scalar norm. -/
theorem weightedNormSq_const_smul {𝕜 : Type*} [NNNorm 𝕜] [ENorm E] [SMul 𝕜 E]
    [ENormSMulClass 𝕜 E] (c : 𝕜) (g : ℝ → E) :
    weightedNormSq α β (c • g) = ‖c‖ₑ ^ 2 * weightedNormSq α β g := by
  simp only [weightedNormSq, Pi.smul_apply, eNorm_smul, mul_pow]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- If the first extended norm is a.e. measurable, the squared weighted norm of a sum
 is at most twice the sum of the squared norms. -/
theorem weightedNormSq_add_le [TopologicalSpace E] [ESeminormedAddMonoid E] {g : ℝ → E}
    (hg : AEMeasurable (fun x ↦ ‖g x‖ₑ) (jacobiMeasure α β)) (h : ℝ → E) :
    weightedNormSq α β (g + h) ≤ 2 * (weightedNormSq α β g + weightedNormSq α β h) :=
  lintegral_enorm_add_sq_le_two_mul (f := g) (g := h) (hg.pow_const 2)

/-- For an almost everywhere strongly measurable function, the squared weighted norm
agrees with the square of the standard `L²` seminorm. -/
theorem weightedNormSq_eq_eLpNorm_sq [TopologicalSpace E] [ENorm E] {g : ℝ → E}
    (hg : AEStronglyMeasurable g (jacobiMeasure α β)) :
    weightedNormSq α β g = eLpNorm g 2 (jacobiMeasure α β) ^ 2 :=
  (eLpNorm_two_sq_eq_lintegral hg).symm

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
