/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Gronwall

/-!
# Pathwise uniqueness for stochastic differential equations with Lipschitz coefficients

Two strong solutions of `dX = b(t, X) dt + σ(t, X) dW`, driven by the same filtered pre-Brownian
motion and with the same initial value, are indistinguishable when `b` and `σ` are Lipschitz in
space, uniformly over each finite time horizon. The Lipschitz constant may depend on the horizon, no
growth condition is needed, and the initial value need not have any moments.

## Main results

* `TauCeti.Probability.IsStrongSolution.indist_of_lipschitz`: pathwise uniqueness of strong
  solutions driven by a filtered pre-Brownian motion, for coefficients Lipschitz in space uniformly
  on finite horizons.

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

/-- **Pathwise uniqueness.** If on every finite horizon the coefficients `b` and `σ` are Lipschitz
in space, uniformly in time, then two strong solutions driven by the same filtered pre-Brownian
motion and with the same initial value are indistinguishable. -/
theorem IsStrongSolution.indist_of_lipschitz (hW : IsFilteredPreBrownianReal ℱ W P)
    (hLip : ∀ T : ℝ≥0, ∃ L : ℝ≥0, ∀ t ≤ T, ∀ x y,
      |b t x - b t y| + |σ t x - σ t y| ≤ L * |x - y|)
    (hX : IsStrongSolution ℱ P W b σ ξ X) (hY : IsStrongSolution ℱ P W b σ ξ Y) :
    X ≡ᵐ[P] Y := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨H, I, hI, hH, hXeq⟩ := hX.exists_isItoIntegral
  obtain ⟨K, J, hJ, hK, hYeq⟩ := hY.exists_isItoIntegral
  have key : ∀ᵐ ω ∂P, ∀ t, (X - Y) t ω = 0 := by
    refine (hI.sub hJ).indist_zero_of_abs_le (β := fun s ω ↦ b s (X s ω) - b s (Y s ω)) hW
      ?_ (fun T ↦ ?_) fun T ↦ ?_
    · filter_upwards [hXeq, hYeq, hX.ae_integrable_drift, hY.ae_integrable_drift]
        with ω h₁ h₂ i₁ i₂ t
      rw [integral_sub (i₁ t) (i₂ t), Pi.sub_apply, Pi.sub_apply, h₁, h₂, Pi.sub_apply,
        Pi.sub_apply]
      ring
    · obtain ⟨L, hL⟩ := hLip T
      exact ⟨L, .of_forall fun ω ↦ (ae_mem_Ioc_timeMeasure T).mono fun s hs ↦
        (le_add_of_nonneg_right (abs_nonneg _)).trans (hL s hs.2 _ _)⟩
    · obtain ⟨L, hL⟩ := hLip T
      refine ⟨L, ?_⟩
      filter_upwards [hH T, hK T, ae_mem_Ioc_timeMeasure_prod P T] with p h₁ h₂ hp
      simp only [Function.uncurry] at h₁ h₂
      rw [Pi.sub_apply, Pi.sub_apply, ← h₁, ← h₂]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hL p.1 hp.2 _ _)
  filter_upwards [key] with ω hω t using sub_eq_zero.1 (hω t)

end TauCeti.Probability
