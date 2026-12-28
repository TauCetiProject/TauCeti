/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.SDE.StrongSolution.Stability

/-!
# Pathwise uniqueness for stochastic differential equations with Lipschitz coefficients

Two strong solutions of `dX = b(t, X) dt + σ(t, X) dW`, driven by the same filtered pre-Brownian
motion and with the same initial value, are indistinguishable when `b` and `σ` are Lipschitz in
space, uniformly over almost all times of each finite horizon. The Lipschitz constant may depend on
the horizon, no growth condition is needed, and the initial value need not have any moments. This is
the case of equal initial values in the stability estimate
`TauCeti.Probability.IsStrongSolution.lintegral_iSup_eNorm_sub_sq_le`.

## Main results

* `TauCeti.Probability.IsStrongSolution.indist_of_lipschitz`: pathwise uniqueness of strong
  solutions driven by a filtered pre-Brownian motion, for coefficients Lipschitz in space uniformly
  over almost all times of each finite horizon.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.2.B, Theorem 2.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X Y : ℝ≥0 → Ω → ℝ} {b σ : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ}

/-- **Pathwise uniqueness.** If on every finite horizon the coefficients `b t` and `σ t` are
Lipschitz with a common constant for almost every time `t`, then two strong solutions driven by the
same filtered pre-Brownian motion and with the same initial value are indistinguishable. -/
theorem IsStrongSolution.indist_of_lipschitz (hW : IsFilteredPreBrownianReal ℱ W P)
    (hLip : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ᵐ t ∂timeMeasure T, ∀ x y,
      |b t x - b t y| + |σ t x - σ t y| ≤ L * |x - y|)
    (hX : IsStrongSolution ℱ P W b σ ξ X) (hY : IsStrongSolution ℱ P W b σ ξ Y) :
    X ≡ᵐ[P] Y := by
  refine indist_of_forall_ae_eq hX.ae_continuous hY.ae_continuous fun T ↦ ?_
  obtain ⟨L, hL⟩ := hLip T
  have h := hX.lintegral_iSup_eNorm_sub_sq_le (T := T) (L₁ := L) (L₂ := L) hW
    (hL.mono fun t ht ↦ .of_dist_le_mul fun x y ↦
      (le_add_of_nonneg_right (abs_nonneg _)).trans (ht x y))
    (hL.mono fun t ht ↦ .of_dist_le_mul fun x y ↦
      (le_add_of_nonneg_left (abs_nonneg _)).trans (ht x y)) hY
  have h0 : ∫⁻ ω, ‖X T ω - Y T ω‖ₑ ^ 2 ∂P = 0 := by
    refine le_antisymm ((lintegral_mono fun ω ↦ ?_).trans (h.trans (by simp))) zero_le
    gcongr
    exact le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖X t ω - Y t ω‖ₑ) T le_rfl
  have hm : Measurable fun ω ↦ ‖X T ω - Y T ω‖ₑ ^ 2 :=
    (((hX.stronglyAdapted T).sub (hY.stronglyAdapted T)).mono (ℱ.le T)).eNorm.pow_const 2
  exact (TauCeti.ae_eq_iff_lintegral_enorm_sub_sq_eq_zero hm.aemeasurable).2 h0

end TauCeti.Probability
