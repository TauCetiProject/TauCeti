/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.BallCutoff
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# The pairing with `T1` is locally a continuous functional

Let `K` be a standard kernel on a second countable real normed space with measurable open sets, let
`μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`, let `η` be `1` on `ball x₀ (2 * r)`, and let `B η` be
continuous on the Schwartz space. Then there is a continuous linear functional on the Schwartz
space that is equal to `pairingOne B K μ x₀ η` on the functions that vanish outside `ball x₀ r`
(`TauCeti.IsStandardKernel.exists_clm_apply_eq_pairingOne_of_support_subset`). In finite dimension
every ball has a cutoff `η` with these properties, which gives a cutoff and a functional together
(`TauCeti.IsStandardKernel.exists_cutoff_clm_apply_eq_pairingOne`).

In the proof of the `T(1)` theorem the paraproduct with symbol `T1` is built from the functions
`b_j x = ⟨T1, ψ_j (· - x)⟩`. The functional of this file replaces `T1` in two steps there. It is
applied under the integral sign, `∫ b_j x (θ_j ⋆ g) x dx = ⟨T1, ψ_j ⋆ (θ_j ⋆ g)⟩`, and it passes
to the limit, `⟨T1, Φ_{2 ^ J} ⋆ g⟩ → ⟨T1, g⟩` as `J → ∞`. Together these show that the paraproduct
takes `1` to `T1`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
-/

public section

open Function (support support_subset_iff')
open MeasureTheory Metric SchwartzMap Set
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
  {K : V → V → ℂ} {μ : Measure V} {n δ r : ℝ} {C A : ℝ≥0} {x₀ : V} {η : 𝓢(V, ℂ)}

/-- **The pairing with `T1` is continuous on functions that vanish outside a ball.** Let `K` be a
standard kernel on a second countable real normed space with measurable open sets, let `B η` be
continuous on the Schwartz space, let `μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`, and let `η` be
`1` on `ball x₀ (2 * r)`. Then there is a continuous linear functional on the Schwartz space that
is equal to `pairingOne B K μ x₀ η g` at every `g` with `support g ⊆ ball x₀ r`. -/
theorem IsStandardKernel.exists_clm_apply_eq_pairingOne_of_support_subset
    (hK : IsStandardKernel K n C δ) (hB : Continuous (B η))
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) :
    ∃ u : 𝓢(V, ℂ) →L[ℂ] ℂ,
      ∀ g : 𝓢(V, ℂ), support g ⊆ ball x₀ r → u g = pairingOne B K μ x₀ η g := by
  have : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨closedBall x₀ (dist x x₀ + 1),
    closedBall_mem_nhds_of_mem (mem_ball.2 (lt_add_one _)),
    (hμ _ (by positivity)).trans_lt (by finiteness)⟩⟩
  have hr : μ (ball x₀ r) < ⊤ := by
    have hsub : ball x₀ r ⊆ closedBall x₀ (|r| + 1) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [le_abs_self r]))
    exact ((measure_mono hsub).trans (hμ _ (by positivity))).trans_lt (by finiteness)
  -- On `ball x₀ r` the inner integral is an integrable function of the outer variable.
  obtain ⟨χ, hχ1, hχ0, hχi⟩ : ∃ χ : V → ℂ, (∀ x ∈ ball x₀ r, χ x = 1) ∧
      (∀ x ∉ ball x₀ r, χ x = 0) ∧ Integrable χ μ :=
    ⟨(ball x₀ r).indicator fun _ ↦ 1, fun x hx ↦ indicator_of_mem hx _,
      fun x hx ↦ indicator_of_notMem hx _,
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hr.ne)⟩
  have hF : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * χ p.1)
      (μ.prod μ) :=
    hK.integrable_prod_sub_left_mul_mul (w := fun y ↦ 1 - η y) hμ (by fun_prop)
      (.of_forall fun y ↦ (norm_sub_le _ _).trans (add_le_add_right (η.norm_le_seminorm ℝ y) _))
      (.of_forall fun y hy ↦ by simp [hη y hy]) hχi (.of_forall hχ0)
  obtain ⟨v, hv⟩ : ∃ v : 𝓢(V, ℂ) →L[ℂ] ℂ, ∀ g, v g = B η g :=
    ⟨⟨B η, hB⟩, congrFun (ContinuousLinearMap.coe_mk' (B η) hB)⟩
  let M : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := (ContinuousLinearMap.lsmul ℂ ℂ).flip
  refine ⟨v + (M.boundedContinuousFunctionIntegralCLM hF.integral_prod_left).comp
    (toBoundedContinuousFunctionCLM ℂ V ℂ), fun g hg ↦ ?_⟩
  rw [add_apply, hv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.boundedContinuousFunctionIntegralCLM_apply, pairingOne_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hχ : χ x * g x = g x := by
    by_cases hx : x ∈ ball x₀ r
    · rw [hχ1 x hx, one_mul]
    · rw [support_subset_iff'.1 hg x hx, mul_zero]
  simp only [M, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    toBoundedContinuousFunctionCLM_apply, smul_eq_mul]
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [mul_assoc, hχ]

omit [SecondCountableTopology V] in
/-- **A cutoff and a continuous functional for the pairing with `T1` on a ball.** Let `V` have
finite dimension, let `K` be a standard kernel, let `B` be continuous in the second variable, and
let `μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`. Then for every `R` there are a compactly supported
Schwartz function `η` that is `1` on `ball x₀ (2 * R)` and a continuous linear functional on the
Schwartz space that is equal to `pairingOne B K μ x₀ η g` at every `g` with
`tsupport g ⊆ ball x₀ R`. -/
theorem IsStandardKernel.exists_cutoff_clm_apply_eq_pairingOne [FiniteDimensional ℝ V]
    (hK : IsStandardKernel K n C δ) (hB : ∀ f, Continuous (B f))
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n)) (R : ℝ) :
    ∃ (η : 𝓢(V, ℂ)) (u : 𝓢(V, ℂ) →L[ℂ] ℂ), HasCompactSupport η ∧
      (∀ y ∈ ball x₀ (2 * R), η y = 1) ∧
      ∀ g : 𝓢(V, ℂ), tsupport g ⊆ ball x₀ R → u g = pairingOne B K μ x₀ η g := by
  obtain ⟨η, hηc, -, hη⟩ :=
    SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball x₀ (2 * R)
  obtain ⟨u, hu⟩ := hK.exists_clm_apply_eq_pairingOne_of_support_subset (hB η) hμ hη
  exact ⟨η, u, hηc, hη, fun g hg ↦ hu g ((subset_tsupport g).trans hg)⟩

end TauCeti
