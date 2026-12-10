/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.ODE.VariationOfConstants

/-!
# Slowly varying fast systems

Let `A t` be a family of bounded operators on a Banach space `F`, defined for `t ∈ [a, b]`, each
of which is exponentially stable with the same constants, `‖exp (s A t)‖ ≤ C e^{-2 γ s}` for
`s ≥ 0`, and which varies slowly in `t`: `‖A t - A t'‖ ≤ q |t - t'|`. For a small parameter
`ε > 0`, solutions of the fast system

`ε z' = A t z + r t`

with a forcing `‖r t‖ ≤ ρ` decay on the fast time scale `t / ε`, at rate `γ / ε`, up to a term
of the size of the forcing, as soon as `ε C q ≤ γ² / 2`:

* `TauCeti.norm_le_of_slowlyVarying`: for `a ≤ s ≤ t ≤ b`,
  `‖z t‖ ≤ 2 C e^{-γ (t - s) / ε} ‖z s‖ + 2 C ρ / γ`.

This is the linear estimate behind the theory of singularly perturbed systems
`x' = f (x, y, ε)`, `ε y' = g (x, y, ε)`: along a slow trajectory `x t` the linearisation of the
fast equation at the critical manifold is such a slowly varying system, with `A t` the fast
Jacobian at `x t`. The pointwise exponential stability of each `A t` does not suffice by itself
(the Markus–Yamabe family is stable at every time but has growing solutions); it is the
smallness of `ε` relative to the variation `q` that makes the frozen-time decay persist.

## Proof

Freeze the coefficient at the final time `τ`. By variation of constants
(`TauCeti.eq_propagator_apply_add_integral`) for the constant operator `A τ`,

`z τ = exp (((τ - s) / ε) A τ) z s + ∫ₛ^τ exp (((τ - σ) / ε) A τ) ε⁻¹ ((A σ - A τ) z σ + r σ) dσ`.

If `‖z σ‖ ≤ M e^{-γ (σ - s) / ε} + 2 C ρ / γ` on `[s, τ]`, the kernel bounds
`C e^{-2 γ (τ - σ) / ε} q (τ - σ)` and `C e^{-2 γ (τ - σ) / ε}`, together with
`∫₀^∞ u e^{-γ u / ε} du = ε² / γ²` and `∫₀^∞ e^{-γ u / ε} du = ε / γ`, give
`‖z τ‖ ≤ (C ‖z s‖ + M / 2) e^{-γ (τ - s) / ε} + 2 C ρ / γ`. Taking for `M` the maximum over
`[s, t]` of `max (‖z σ‖ - 2 C ρ / γ) 0 · e^{γ (σ - s) / ε}` and applying this at a point where
the maximum is attained gives `M ≤ C ‖z s‖ + M / 2`, that is `M ≤ 2 C ‖z s‖`.

## References

* E. Shchepakina, V. Sobolev, M. P. Mortell, *Singular Perturbations: Introduction to System
  Order Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014,
  §9.2, Lemma 2 (a propagator bound `K e^{-γ (t - s) / ε}` for small `ε`, here with explicit
  constants and a forcing term).
-/

public section

open MeasureTheory Set intervalIntegral Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `∫ₛ^τ e^{-κ (τ - σ)} dσ ≤ 1 / κ` for `κ > 0`. -/
private theorem integral_exp_neg_mul_sub_le {κ : ℝ} (hκ : 0 < κ) (s τ : ℝ) :
    ∫ σ in s..τ, exp (-κ * (τ - σ)) ≤ 1 / κ := by
  have hderiv (σ : ℝ) : HasDerivAt (fun σ ↦ exp (-κ * (τ - σ)) / κ) (exp (-κ * (τ - σ))) σ := by
    refine ((((hasDerivAt_id' σ).const_sub τ).const_mul (-κ)).exp.div_const κ).congr_deriv ?_
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ)
    ((by fun_prop : Continuous fun σ ↦ exp (-κ * (τ - σ))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, exp_zero]
  have : 0 ≤ exp (-κ * (τ - s)) / κ := by positivity
  linarith

/-- `∫ₛ^τ (τ - σ) e^{-κ (τ - σ)} dσ ≤ 1 / κ²` for `κ > 0`. -/
private theorem integral_sub_mul_exp_neg_mul_sub_le {κ : ℝ} (hκ : 0 < κ) {s τ : ℝ}
    (hsτ : s ≤ τ) :
    ∫ σ in s..τ, (τ - σ) * exp (-κ * (τ - σ)) ≤ 1 / κ ^ 2 := by
  have hderiv (σ : ℝ) : HasDerivAt (fun σ ↦ (1 + κ * (τ - σ)) * exp (-κ * (τ - σ)) / κ ^ 2)
      ((τ - σ) * exp (-κ * (τ - σ))) σ := by
    have h₁ := ((hasDerivAt_id' σ).const_sub τ).const_mul κ |>.const_add 1
    have h₂ := (((hasDerivAt_id' σ).const_sub τ).const_mul (-κ)).exp
    refine ((h₁.mul h₂).div_const (κ ^ 2)).congr_deriv ?_
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ)
    ((by fun_prop : Continuous fun σ ↦ (τ - σ) * exp (-κ * (τ - σ))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, add_zero, exp_zero, one_mul]
  have : 0 ≤ (1 + κ * (τ - s)) * exp (-κ * (τ - s)) / κ ^ 2 := by
    have : 0 ≤ τ - s := sub_nonneg.2 hsτ
    positivity
  linarith

/-- **Freezing the coefficient.** A solution of `ε z' = A σ z + r σ` on `[s, τ]` satisfies the
variation of constants formula for the constant operator `B`, with `(A σ - B) z σ + r σ` as
forcing. -/
private theorem eq_exp_smul_apply_add_integral {A : ℝ → F →L[ℝ] F} {r z : ℝ → F} {ε s τ : ℝ}
    (B : F →L[ℝ] F) (hsτ : s ≤ τ) (hA : ContinuousOn A (Icc s τ))
    (hr : ContinuousOn r (Icc s τ))
    (hz : ∀ σ ∈ Icc s τ, HasDerivWithinAt z (ε⁻¹ • (A σ (z σ) + r σ)) (Icc s τ) σ) :
    z τ = NormedSpace.exp (((τ - s) / ε) • B) (z s) +
      ∫ σ in s..τ, NormedSpace.exp (((τ - σ) / ε) • B) (ε⁻¹ • ((A σ - B) (z σ) + r σ)) := by
  have hzc : ContinuousOn z (Icc s τ) := fun σ hσ ↦ (hz σ hσ).continuousWithinAt
  have hz' : ContinuousOn (fun σ ↦ ε⁻¹ • (A σ (z σ) + r σ)) (Icc s τ) :=
    ((hA.clm_apply hzc).add hr).const_smul _
  have hF : ContinuousOn (fun σ ↦ ε⁻¹ • ((A σ - B) (z σ) + r σ)) (Icc s τ) :=
    (((hA.sub continuousOn_const).clm_apply hzc).add hr).const_smul _
  -- `z` solves the integral equation of `z' = ε⁻¹ B z + ε⁻¹ ((A σ - B) z + r σ)`.
  have hint : ∀ u ∈ Icc s τ, z u = z s + ∫ v in s..u,
      ((fun _ ↦ ε⁻¹ • B) v (z v) + ε⁻¹ • ((A v - B) (z v) + r v)) := by
    intro u hu
    have hsub : Icc s u ⊆ Icc s τ := Icc_subset_Icc_right hu.2
    rw [integral_congr (g := fun v ↦ ε⁻¹ • (A v (z v) + r v)) fun v _ ↦ by
        simp only [smul_apply, sub_apply, smul_add, smul_sub]
        abel,
      integral_eq_sub_of_hasDeriv_right_of_le hu.1 (hzc.mono hsub)
        (fun v hv ↦ ((hz v (Ioo_subset_Icc_self ⟨hv.1, hv.2.trans_le hu.2⟩)).hasDerivAt
          (Icc_mem_nhds hv.1 (hv.2.trans_le hu.2))).hasDerivWithinAt)
        ((hz'.mono hsub).intervalIntegrable_of_Icc hu.1)]
    abel
  have h := eq_propagator_apply_add_integral (𝕜 := ℝ) (P := fun _ ↦ ε⁻¹ • B)
    continuousOn_const.integrableOn_Icc hF.integrableOn_Icc ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hzc hint
  simpa only [propagator_const, RCLike.ofReal_real_eq_id, id, smul_smul, div_eq_mul_inv] using h

omit [CompleteSpace F] in
/-- The integrand of the frozen variation of constants formula. Write `κ = γ / ε`. If
`‖z σ‖ ≤ M e^{-κ (σ - s)} + Q`, then the kernel `exp (((τ - σ) / ε) A τ)` applied to
`ε⁻¹ ((A σ - A τ) z σ + r σ)` is at most
`ε⁻¹ C ((q M e^{-κ (τ - s)} + q Q) (τ - σ) e^{-κ (τ - σ)} + ρ e^{-κ (τ - σ)})`. -/
private theorem norm_exp_smul_apply_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ σ M Q : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hσ : σ ∈ Icc s τ)
    (hA : ‖NormedSpace.exp (((τ - σ) / ε) • A τ)‖ ≤ C * exp (-2 * γ * ((τ - σ) / ε)))
    (hq : ‖A σ - A τ‖ ≤ q * (τ - σ)) (hρ : ‖r σ‖ ≤ ρ) (hQ : 0 ≤ Q)
    (hzM : ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + Q) :
    ‖NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      ε⁻¹ * C * ((q * M * exp (-(γ / ε) * (τ - s)) + q * Q) *
        ((τ - σ) * exp (-(γ / ε) * (τ - σ))) + ρ * exp (-(γ / ε) * (τ - σ))) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hA) (exp_pos _)
  have hqu : 0 ≤ q * (τ - σ) := (norm_nonneg _).trans hq
  have hv : ‖ε⁻¹ • ((A σ - A τ) (z σ) + r σ)‖ ≤
      ε⁻¹ * (q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    gcongr
    calc ‖(A σ - A τ) (z σ) + r σ‖ ≤ ‖A σ - A τ‖ * ‖z σ‖ + ‖r σ‖ :=
          (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.le_opNorm _ _) _)
      _ ≤ q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ := by gcongr
  -- The decay of the kernel absorbs the growth of the weight `e^{κ (σ - s)}`.
  have hexp : exp (-2 * γ * ((τ - σ) / ε)) * exp (-(γ / ε) * (σ - s)) =
      exp (-(γ / ε) * (τ - s)) * exp (-(γ / ε) * (τ - σ)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have hexp' : exp (-2 * γ * ((τ - σ) / ε)) ≤ exp (-(γ / ε) * (τ - σ)) := by
    have h₁ : 0 ≤ γ / ε * (τ - σ) := mul_nonneg (by positivity) (sub_nonneg.2 hσ.2)
    have h₂ : -2 * γ * ((τ - σ) / ε) = -(γ / ε) * (τ - σ) - γ / ε * (τ - σ) := by ring
    exact exp_le_exp.2 (by linarith)
  calc _ ≤ ‖NormedSpace.exp (((τ - σ) / ε) • A τ)‖ * ‖ε⁻¹ • ((A σ - A τ) (z σ) + r σ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * exp (-2 * γ * ((τ - σ) / ε)) *
          (ε⁻¹ * (q * (τ - σ) * (M * exp (-(γ / ε) * (σ - s)) + Q) + ρ)) :=
        mul_le_mul hA hv (norm_nonneg _) (by positivity)
    _ = ε⁻¹ * C * (q * M * (τ - σ) * (exp (-2 * γ * ((τ - σ) / ε)) * exp (-(γ / ε) * (σ - s))) +
          (q * (τ - σ) * Q + ρ) * exp (-2 * γ * ((τ - σ) / ε))) := by ring
    _ ≤ ε⁻¹ * C * (q * M * (τ - σ) * (exp (-(γ / ε) * (τ - s)) * exp (-(γ / ε) * (τ - σ))) +
          (q * (τ - σ) * Q + ρ) * exp (-(γ / ε) * (τ - σ))) := by
        rw [hexp]
        have : 0 ≤ q * (τ - σ) * Q + ρ := add_nonneg (mul_nonneg hqu hQ) ((norm_nonneg _).trans hρ)
        gcongr
    _ = _ := by ring

omit [CompleteSpace F] in
/-- The integral term of the frozen variation of constants formula. Write `κ = γ / ε` and
`Q = 2 C ρ / γ`. If `‖z σ‖ ≤ M e^{-κ (σ - s)} + Q` on `[s, τ]` and `ε C q ≤ γ² / 2`, then
`‖∫ₛ^τ exp (((τ - σ) / ε) A τ) ε⁻¹ ((A σ - A τ) z σ + r σ) dσ‖ ≤ (M / 2) e^{-κ (τ - s)} + Q`. -/
private theorem norm_integral_exp_smul_apply_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hsτ : s ≤ τ)
    (hA : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp (u • A τ)‖ ≤ C * exp (-2 * γ * u))
    (hq0 : 0 ≤ q) (hq : ∀ σ ∈ Icc s τ, ‖A σ - A τ‖ ≤ q * (τ - σ))
    (hsmall : ε * C * q ≤ γ ^ 2 / 2) (hρ : ∀ σ ∈ Icc s τ, ‖r σ‖ ≤ ρ) (hM : 0 ≤ M)
    (hzM : ∀ σ ∈ Icc s τ, ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + 2 * C * ρ / γ) :
    ‖∫ σ in s..τ, NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      M / 2 * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 0 le_rfl)) (exp_pos _)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ s ⟨le_rfl, hsτ⟩)
  have hκ : 0 < γ / ε := div_pos hγ hε
  set Q := 2 * C * ρ / γ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set E₀ := exp (-(γ / ε) * (τ - s))
  set K : ℝ := ε⁻¹ * C * (q * M * E₀ + q * Q) with hK
  set I₁ := ∫ σ in s..τ, (τ - σ) * exp (-(γ / ε) * (τ - σ))
  set I₀ := ∫ σ in s..τ, exp (-(γ / ε) * (τ - σ))
  have hc₁ : Continuous fun σ ↦ (τ - σ) * exp (-(γ / ε) * (τ - σ)) := by fun_prop
  have hc₀ : Continuous fun σ ↦ exp (-(γ / ε) * (τ - σ)) := by fun_prop
  -- Integrate the pointwise bound on the integrand.
  have hint : ‖∫ σ in s..τ,
      NormedSpace.exp (((τ - σ) / ε) • A τ) (ε⁻¹ • ((A σ - A τ) (z σ) + r σ))‖ ≤
      K * I₁ + ε⁻¹ * C * ρ * I₀ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add ((hc₁.const_mul K).intervalIntegrable _ _)
        ((hc₀.const_mul (ε⁻¹ * C * ρ)).intervalIntegrable _ _)]
    refine norm_integral_le_of_norm_le hsτ (.of_forall fun σ hσ ↦ ?_)
      (((hc₁.const_mul K).add (hc₀.const_mul (ε⁻¹ * C * ρ))).intervalIntegrable _ _)
    have hσ' := Ioc_subset_Icc_self hσ
    refine (norm_exp_smul_apply_le hγ.le hε hσ' (hA _ (div_nonneg (sub_nonneg.2 hσ'.2) hε.le))
      (hq σ hσ') (hρ σ hσ') hQ0 (hzM σ hσ')).trans_eq ?_
    ring
  have hsmall' : ε * C * q / γ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- `I₁ ≤ (ε / γ)²` and `I₀ ≤ ε / γ`.
  calc _ ≤ K * I₁ + ε⁻¹ * C * ρ * I₀ := hint
    _ ≤ K * (1 / (γ / ε) ^ 2) + ε⁻¹ * C * ρ * (1 / (γ / ε)) := by
        gcongr
        · exact integral_sub_mul_exp_neg_mul_sub_le hκ hsτ
        · exact integral_exp_neg_mul_sub_le hκ s τ
    _ = ε * C * q / γ ^ 2 * (M * E₀ + Q) + Q / 2 := by
        simp only [hK, hQ]
        field_simp
    _ ≤ 1 / 2 * (M * E₀ + Q) + Q / 2 := by gcongr
    _ = M / 2 * E₀ + Q := by ring

/-- One step of the bootstrap. Write `κ = γ / ε`. If `‖z σ‖ ≤ M e^{-κ (σ - s)} + 2 C ρ / γ` on
`[s, τ]`, then at the final time the bound improves to
`(C ‖z s‖ + M / 2) e^{-κ (τ - s)} + 2 C ρ / γ`. -/
private theorem norm_le_of_slowlyVarying_of_le {A : ℝ → F →L[ℝ] F} {r z : ℝ → F}
    {C γ q ρ ε s τ M : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hsτ : s ≤ τ)
    (hA : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp (u • A τ)‖ ≤ C * exp (-2 * γ * u))
    (hq0 : 0 ≤ q) (hq : ∀ σ ∈ Icc s τ, ‖A σ - A τ‖ ≤ q * (τ - σ))
    (hsmall : ε * C * q ≤ γ ^ 2 / 2) (hAc : ContinuousOn A (Icc s τ))
    (hr : ContinuousOn r (Icc s τ)) (hρ : ∀ σ ∈ Icc s τ, ‖r σ‖ ≤ ρ)
    (hz : ∀ σ ∈ Icc s τ, HasDerivWithinAt z (ε⁻¹ • (A σ (z σ) + r σ)) (Icc s τ) σ)
    (hM : 0 ≤ M) (hzM : ∀ σ ∈ Icc s τ, ‖z σ‖ ≤ M * exp (-(γ / ε) * (σ - s)) + 2 * C * ρ / γ) :
    ‖z τ‖ ≤ (C * ‖z s‖ + M / 2) * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 0 le_rfl)) (exp_pos _)
  -- The free term: `‖exp (((τ - s) / ε) A τ) z s‖ ≤ C e^{-2 κ (τ - s)} ‖z s‖`.
  have h₀ : ‖NormedSpace.exp (((τ - s) / ε) • A τ) (z s)‖ ≤
      C * exp (-(γ / ε) * (τ - s)) * ‖z s‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hA _ (div_nonneg (sub_nonneg.2 hsτ) hε.le)).trans ?_) (norm_nonneg _))
    have h₁ : 0 ≤ γ / ε * (τ - s) := mul_nonneg (div_pos hγ hε).le (sub_nonneg.2 hsτ)
    have h₂ : -2 * γ * ((τ - s) / ε) = -(γ / ε) * (τ - s) - γ / ε * (τ - s) := by ring
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC
  rw [eq_exp_smul_apply_add_integral (A τ) hsτ hAc hr hz]
  calc _ ≤ C * exp (-(γ / ε) * (τ - s)) * ‖z s‖ +
        (M / 2 * exp (-(γ / ε) * (τ - s)) + 2 * C * ρ / γ) := (norm_add_le _ _).trans
        (add_le_add h₀ (norm_integral_exp_smul_apply_le hγ hε hsτ hA hq0 hq hsmall hρ hM hzM))
    _ = _ := by ring

/-- The bootstrap closing `TauCeti.norm_le_of_slowlyVarying`. Let `φ` be continuous on `[s, t]`
and `P ≥ 0`. Suppose that whenever `φ σ ≤ M e^{-c (σ - s)} + Q` on `[s, τ]`, with `M ≥ 0` and
`τ ∈ [s, t]`, the bound improves at `τ` to `φ τ ≤ (P + M / 2) e^{-c (τ - s)} + Q`. Then
`φ t ≤ 2 P e^{-c (t - s)} + Q`. -/
private theorem le_two_mul_exp_add_of_forall_le {φ : ℝ → ℝ} {c P Q s t : ℝ} (hst : s ≤ t)
    (hφ : ContinuousOn φ (Icc s t)) (hP : 0 ≤ P)
    (h : ∀ τ ∈ Icc s t, ∀ M, 0 ≤ M → (∀ σ ∈ Icc s τ, φ σ ≤ M * exp (-c * (σ - s)) + Q) →
      φ τ ≤ (P + M / 2) * exp (-c * (τ - s)) + Q) :
    φ t ≤ 2 * P * exp (-c * (t - s)) + Q := by
  set w : ℝ → ℝ := fun σ ↦ max (φ σ - Q) 0 * exp (c * (σ - s)) with hw
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := w) (nonempty_Icc.2 hst)
    (((hφ.sub continuousOn_const).sup continuousOn_const).mul
      (by fun_prop : Continuous fun σ ↦ exp (c * (σ - s))).continuousOn)
  have hcancel (σ : ℝ) : exp (c * (σ - s)) * exp (-c * (σ - s)) = 1 := by
    rw [← exp_add, show c * (σ - s) + -c * (σ - s) = 0 by ring, exp_zero]
  have hM : 0 ≤ w τ := mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hφM : ∀ σ ∈ Icc s t, φ σ ≤ w τ * exp (-c * (σ - s)) + Q := by
    intro σ hσ
    have h₁ : φ σ - Q ≤ w σ * exp (-c * (σ - s)) := by
      rw [hw, mul_assoc, hcancel, mul_one]
      exact le_max_left _ _
    have h₂ : w σ ≤ w τ := hmax hσ
    linarith [mul_le_mul_of_nonneg_right h₂ (exp_pos (-c * (σ - s))).le]
  have key := h τ hτ (w τ) hM fun σ hσ ↦ hφM σ ⟨hσ.1, hσ.2.trans hτ.2⟩
  -- `M = w τ` is the maximum of `max (φ σ - Q) 0 e^{c (σ - s)}` on `[s, t]`; at the point `τ`
  -- where it is attained, `key` gives `M ≤ P + M / 2`.
  have hMle : w τ ≤ P + w τ / 2 := by
    have hwτ : w τ = max (φ τ - Q) 0 * exp (c * (τ - s)) := rfl
    rcases le_total (φ τ - Q) 0 with h | h
    · rw [hwτ, max_eq_right h, zero_mul]
      positivity
    · calc w τ = (φ τ - Q) * exp (c * (τ - s)) := by rw [hwτ, max_eq_left h]
        _ ≤ (P + w τ / 2) * exp (-c * (τ - s)) * exp (c * (τ - s)) := by
            gcongr
            linarith
        _ = P + w τ / 2 := by rw [mul_assoc, mul_comm (exp _), hcancel, mul_one]
  calc φ t ≤ w τ * exp (-c * (t - s)) + Q := hφM t ⟨hst, le_rfl⟩
    _ ≤ 2 * P * exp (-c * (t - s)) + Q := by gcongr; linarith

/-- **Decay for slowly varying fast systems.** Let `A t` be exponentially stable with the uniform
bound `‖exp (σ A t)‖ ≤ C e^{-2 γ σ}` for `σ ≥ 0` and `t ∈ [a, b]`, let `A` be `q`-Lipschitz on
`[a, b]`, and let `ε > 0` be small, `ε C q ≤ γ² / 2`. If `r` is continuous with `‖r t‖ ≤ ρ`,
every solution of `ε z' = A t z + r t` on `[a, b]` satisfies, for `a ≤ s ≤ t ≤ b`,
`‖z t‖ ≤ 2 C e^{-γ (t - s) / ε} ‖z s‖ + 2 C ρ / γ`. -/
theorem norm_le_of_slowlyVarying {A : ℝ → F →L[ℝ] F} {r z : ℝ → F} {C γ q ρ ε a b : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε)
    (hA : ∀ t ∈ Icc a b, ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A t)‖ ≤ C * exp (-2 * γ * s))
    (hq : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ‖A t - A t'‖ ≤ q * |t - t'|)
    (hsmall : ε * C * q ≤ γ ^ 2 / 2)
    (hr : ContinuousOn r (Icc a b)) (hρ : ∀ t ∈ Icc a b, ‖r t‖ ≤ ρ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (ε⁻¹ • (A t (z t) + r t)) (Icc a b) t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      ‖z t‖ ≤ 2 * C * exp (-γ * (t - s) / ε) * ‖z s‖ + 2 * C * ρ / γ := by
  intro s hs t ht
  have hst : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA s hs 0 le_rfl)) (exp_pos _)
  -- Replace `q` by `max q 0`, so that the Lipschitz constant is nonnegative.
  have hq' : ∀ σ ∈ Icc a b, ∀ τ ∈ Icc a b, ‖A σ - A τ‖ ≤ max q 0 * |σ - τ| := fun σ hσ τ hτ ↦
    (hq σ hσ τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hsmall' : ε * C * max q 0 ≤ γ ^ 2 / 2 := by
    rcases le_total 0 q with h | h
    · rwa [max_eq_left h]
    · rw [max_eq_right h, mul_zero]
      positivity
  have hAc : ContinuousOn A (Icc a b) :=
    (LipschitzOnWith.of_dist_le' (K := max q 0) fun x hx y hy ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hq' x hx y hy).continuousOn
  have hzc : ContinuousOn z (Icc a b) := fun σ hσ ↦ (hz σ hσ).continuousWithinAt
  rw [show -γ * (t - s) / ε = -(γ / ε) * (t - s) by ring, mul_right_comm, mul_assoc 2 C]
  refine le_two_mul_exp_add_of_forall_le (P := C * ‖z s‖) ht.1 (hzc.mono hst).norm (by positivity)
    fun τ hτ M hM hzM ↦ ?_
  have hτsub : Icc s τ ⊆ Icc a b := (Icc_subset_Icc_right hτ.2).trans hst
  exact norm_le_of_slowlyVarying_of_le hγ hε hτ.1 (hA τ (hst hτ)) (le_max_right q 0)
    (fun σ hσ ↦ (hq' σ (hτsub hσ) τ (hst hτ)).trans_eq (by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hσ.2)])) hsmall' (hAc.mono hτsub)
    (hr.mono hτsub) (fun σ hσ ↦ hρ σ (hτsub hσ)) (fun σ hσ ↦ (hz σ (hτsub hσ)).mono hτsub) hM
    hzM

end TauCeti
