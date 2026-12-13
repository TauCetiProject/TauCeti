/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.VariationOfConstants
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Exponential bounds under bounded perturbations

Let `A` be a bounded operator on a Banach space whose flow decays exponentially,
`‖exp (σ A)‖ ≤ C e^{-γ σ}` for `σ ≥ 0`. A perturbation of size at most `δ` reduces the decay
rate by at most `C δ`, with the same constant `C`:

* `TauCeti.norm_propagator_add_le`: if `‖D r‖ ≤ δ` for almost every `r ∈ [s, t]`, the
  propagator of `z' = (A + D(r)) z` satisfies `‖N(t, s)‖ ≤ C e^{(-γ + C δ) (t - s)}`;
* `TauCeti.norm_exp_add_le`: for a constant perturbation `D`,
  `‖exp (s (A + D))‖ ≤ C e^{(-γ + C ‖D‖) s}` for `s ≥ 0`.

When `C δ < γ` the perturbed system is still exponentially stable, with an explicit rate and
constant. The time-dependent form applies to a linear equation `z' = (A + D(r)) z` whose
coefficient stays within `δ` of a fixed exponentially stable operator `A`, as for the
linearisation along a trajectory that stays near a stable equilibrium.

The proof is by variation of constants: Duhamel's formula
(`TauCeti.propagator_sub_propagator_eq_integral`) writes
`N(t, s) = exp ((t - s) A) + ∫ₛᵗ exp ((t - r) A) D(r) N(r, s) dr`, so
`φ r = e^{γ (r - s)} ‖N(r, s)‖` satisfies `φ r ≤ C + C δ ∫ₛʳ φ`, and Grönwall's inequality
(`TauCeti.le_mul_exp_of_le_add_mul_integral`) gives `φ t ≤ C e^{C δ (t - s)}`.

For a constant perturbation of the generator of a strongly continuous semigroup, the same growth
bound is part of the bounded perturbation theorem
(`TauCeti.Semigroups.StronglyContinuousSemigroup.exists_generator_eq_vadd`); the estimate here
also covers time-dependent perturbations, which do not generate semigroups.

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Theorem III.1.3, for the constant case.
-/

public section

open MeasureTheory Set intervalIntegral Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E]

variable {A : E →L[𝕜] E} {D : ℝ → E →L[𝕜] E} {C γ δ s t : ℝ}

/-- The exponential weights `e^{γ x}` and `e^{-γ x}` cancel. -/
private theorem exp_mul_mul_exp_neg_mul (γ x : ℝ) : exp (γ * x) * exp (-γ * x) = 1 := by
  rw [← exp_add]
  simp

/-- The weighted norm `r ↦ e^{γ (r - s)} ‖N(r, s)‖` of the perturbed propagator is continuous
on `[s, t]`. -/
private theorem continuousOn_exp_mul_norm_propagator_add (hD : IntegrableOn D (Icc s t))
    (hst : s ≤ t) :
    ContinuousOn (fun r ↦ exp (γ * (r - s)) * ‖propagator (fun u ↦ A + D u) r s‖) (Icc s t) :=
  (by fun_prop : Continuous fun u : ℝ ↦ exp (γ * (u - s))).continuousOn.mul
    (continuousOn_propagator_left (continuousOn_const.integrableOn_Icc.add hD)
      ⟨le_rfl, hst⟩).norm

/-- The weighted norm `φ r = e^{γ (r - s)} ‖N(r, s)‖` of the perturbed propagator satisfies the
integral inequality `φ r ≤ C + C δ ∫ₛʳ φ` on `[s, t]`, by Duhamel's formula
`N(r, s) = exp ((r - s) A) + ∫ₛʳ exp ((r - u) A) D(u) N(u, s) du`. -/
private theorem exp_mul_norm_propagator_add_le
    (hA : ∀ σ ∈ Icc 0 (t - s), ‖NormedSpace.exp (σ • A)‖ ≤ C * exp (-γ * σ))
    (hD : IntegrableOn D (Icc s t)) (hδ : ∀ᵐ r ∂volume.restrict (Icc s t), ‖D r‖ ≤ δ)
    {r : ℝ} (hr : r ∈ Icc s t) :
    exp (γ * (r - s)) * ‖propagator (fun u ↦ A + D u) r s‖ ≤
      C + C * δ * ∫ u in s..r, exp (γ * (u - s)) * ‖propagator (fun u ↦ A + D u) u s‖ := by
  set N : ℝ → E →L[𝕜] E := fun u ↦ propagator (fun u ↦ A + D u) u s
  set φ : ℝ → ℝ := fun u ↦ exp (γ * (u - s)) * ‖N u‖
  have hsr : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
  have hφ : ContinuousOn φ (Icc s t) :=
    continuousOn_exp_mul_norm_propagator_add hD (hr.1.trans hr.2)
  -- Duhamel's formula, comparing the perturbed propagator with the flow of `A`.
  have hduh : N r - NormedSpace.exp ((r - s) • A) =
      ∫ u in s..r, NormedSpace.exp ((r - u) • A) ∘L D u ∘L N u := by
    simpa only [propagator_const, add_sub_cancel_left, ← RCLike.real_smul_eq_coe_smul] using
      propagator_sub_propagator_eq_integral (P := fun _ ↦ A) (P' := fun u ↦ A + D u)
        continuousOn_const.integrableOn_Icc (continuousOn_const.integrableOn_Icc.add hD)
        ⟨le_rfl, hr.1.trans hr.2⟩ hr
  -- The integrand of Duhamel's formula is at most `e^{-γ (r - s)} C δ φ u`.
  have hbound : ∀ᵐ u ∂volume.restrict (Ioc s r),
      ‖NormedSpace.exp ((r - u) • A) ∘L D u ∘L N u‖ ≤ exp (-γ * (r - s)) * (C * δ * φ u) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsr) hδ,
      ae_restrict_mem measurableSet_Ioc] with u hu humem
    have hexp := hA (r - u) ⟨sub_nonneg.2 humem.2, by linarith [humem.1, hr.2]⟩
    calc ‖NormedSpace.exp ((r - u) • A) ∘L D u ∘L N u‖
        ≤ ‖NormedSpace.exp ((r - u) • A)‖ * (‖D u‖ * ‖N u‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ C * exp (-γ * (r - u)) * (δ * ‖N u‖) := by
          gcongr
          exact (norm_nonneg _).trans hexp
      _ = exp (-γ * (r - s)) * (C * δ * φ u) := by
          simp only [φ]
          rw [show -γ * (r - u) = -γ * (r - s) + γ * (u - s) by ring, exp_add]
          ring
  have hint := norm_integral_le_of_norm_le hr.1 ((ae_restrict_iff' measurableSet_Ioc).1 hbound)
    (((hφ.mono hsr).intervalIntegrable_of_Icc hr.1).const_mul (C * δ) |>.const_mul _)
  rw [← hduh, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hNr : ‖N r‖ ≤ C * exp (-γ * (r - s)) + exp (-γ * (r - s)) * (C * δ * ∫ u in s..r, φ u) := by
    rw [← add_sub_cancel (NormedSpace.exp ((r - s) • A)) (N r)]
    exact (norm_add_le _ _).trans
      (add_le_add (hA (r - s) ⟨sub_nonneg.2 hr.1, by linarith [hr.2]⟩) hint)
  calc exp (γ * (r - s)) * ‖N r‖
      ≤ exp (γ * (r - s)) *
          (C * exp (-γ * (r - s)) + exp (-γ * (r - s)) * (C * δ * ∫ u in s..r, φ u)) := by
        gcongr
    _ = C + C * δ * ∫ u in s..r, φ u := by
        linear_combination (C + C * δ * ∫ u in s..r, φ u) * exp_mul_mul_exp_neg_mul γ (r - s)

/-- **Exponential bounds survive bounded time-dependent perturbations.** Let
`‖exp (σ A)‖ ≤ C e^{-γ σ}` for `σ ∈ [0, t - s]`, and let `D` be integrable on `[s, t]` with
`‖D r‖ ≤ δ` for almost every `r` there. Then the propagator of `z' = (A + D(r)) z` satisfies
`‖N(t, s)‖ ≤ C e^{(-γ + C δ) (t - s)}`. -/
theorem norm_propagator_add_le (hst : s ≤ t)
    (hA : ∀ σ ∈ Icc 0 (t - s), ‖NormedSpace.exp (σ • A)‖ ≤ C * exp (-γ * σ))
    (hD : IntegrableOn D (Icc s t)) (hδ : ∀ᵐ r ∂volume.restrict (Icc s t), ‖D r‖ ≤ δ) :
    ‖propagator (fun r ↦ A + D r) t s‖ ≤ C * exp ((-γ + C * δ) * (t - s)) := by
  set N : ℝ → E →L[𝕜] E := fun r ↦ propagator (fun r ↦ A + D r) r s
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hA 0 ⟨le_rfl, sub_nonneg.2 hst⟩)) (exp_pos _)
  rcases hst.eq_or_lt with rfl | hlt
  · simpa [propagator_self] using hA 0 ⟨le_rfl, (sub_self s).ge⟩
  -- `δ ≥ 0`, since the bound holds somewhere on the nondegenerate interval `[s, t]`.
  have hδ₀ : 0 ≤ δ := by
    have : (ae (volume.restrict (Icc s t))).NeBot :=
      ae_restrict_neBot.2 (by simp [Real.volume_Icc, hlt])
    obtain ⟨r, hr⟩ := hδ.exists
    exact (norm_nonneg _).trans hr
  -- Grönwall's inequality for the weighted norm `φ r = e^{γ (r - s)} ‖N(r, s)‖`.
  have hgr := le_mul_exp_of_le_add_mul_integral
    (continuousOn_exp_mul_norm_propagator_add hD hlt.le).integrableOn_Icc (mul_nonneg hC hδ₀)
    (ae_restrict_of_forall_mem measurableSet_Icc
      fun r hr ↦ exp_mul_norm_propagator_add_le hA hD hδ hr)
    ⟨hlt.le, le_rfl⟩ (exp_mul_norm_propagator_add_le hA hD hδ ⟨hlt.le, le_rfl⟩)
  -- Undo the weight: `‖N(t, s)‖ = e^{-γ (t - s)} φ t`.
  calc ‖N t‖ = exp (-γ * (t - s)) * (exp (γ * (t - s)) * ‖N t‖) := by
        linear_combination -‖N t‖ * exp_mul_mul_exp_neg_mul γ (t - s)
    _ ≤ exp (-γ * (t - s)) * (C * exp (C * δ * (t - s))) := by gcongr
    _ = C * exp ((-γ + C * δ) * (t - s)) := by
        rw [mul_left_comm, ← exp_add, ← add_mul]

/-- **Exponential bounds survive bounded perturbations.** If `‖exp (σ A)‖ ≤ C e^{-γ σ}` for all
`σ ≥ 0`, then `‖exp (s (A + D))‖ ≤ C e^{(-γ + C ‖D‖) s}` for `s ≥ 0`. In particular the
perturbed flow still decays when `C ‖D‖ < γ`. -/
theorem norm_exp_add_le {D : E →L[𝕜] E}
    (hA : ∀ σ : ℝ, 0 ≤ σ → ‖NormedSpace.exp (σ • A)‖ ≤ C * exp (-γ * σ))
    (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • (A + D))‖ ≤ C * exp ((-γ + C * ‖D‖) * s) := by
  have h := norm_propagator_add_le (D := fun _ ↦ D) (δ := ‖D‖) hs
    (fun σ hσ ↦ hA σ hσ.1) continuousOn_const.integrableOn_Icc (.of_forall fun _ ↦ le_rfl)
  simp only [propagator_const, sub_zero] at h
  rwa [← RCLike.real_smul_eq_coe_smul] at h

end TauCeti
