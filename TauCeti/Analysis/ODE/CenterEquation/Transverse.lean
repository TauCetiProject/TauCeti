/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
public import Mathlib.Analysis.Normed.Algebra.Exponential
-- Private: the subexponential growth criterion and the weighted Green-integral estimates are used
-- only inside the proofs below.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.Deriv.LogGrowth
import TauCeti.Analysis.ODE.GreenIntegral.Weighted

/-!
# The transverse estimate at a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space with a degenerate end at `+∞`,
with velocity `γ = u_s`, and let `σ = TauCeti.tailWeight γ c a` be the weight of the end, equal to
`‖γ‖⁻¹` on `[a + 1, ∞)`. The weighted spaces `W_u` and `L_u` of the end
(`TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`) measure
a section `ξ` through `‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q}` and a longitudinal term, and its
image `η` through `‖σ^{1/2} η‖_{L^q}` and a longitudinal term.

The linearized operator `ξ ↦ ξ' + B(s) ξ` converges at the degenerate end to `ξ' + B ξ`, where the
limit `B` has a one-dimensional kernel, which the velocity approaches along the tail. Sections
along the velocity are controlled by the amplitude estimates of
`TauCeti.eLpNorm_longitudinal_tailWeight_le`. On a closed complement `X` of the kernel the limit
operator is hyperbolic: classically, `exp (-t B)` has an exponential dichotomy on `X` when `B` is
symmetric with a spectral gap around `0`. This file proves the
corresponding *transverse* estimate in the weights of the end: for `A = -B` with a dichotomy on a
Banach space `X`, there are constants `C` and `δ > 0` such that

`‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} ≤ C ‖σ^{1/2} (ξ' - A ξ - r)‖_{L^q}`

for every compactly supported `C¹` section `ξ : ℝ → X` and every `r` with `‖r‖ ≤ δ ‖ξ‖` pointwise
(`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy`). The
perturbation `r` absorbs `(B(s) - B) ξ` on a tail where `‖B(s) - B‖ ≤ δ`. So the transverse part
of `ξ` costs only the `σ^{1/2}`-weighted term of the `L_u` norm of its image.

The weight `σ^{1/2}` grows like `s` (`TauCeti.isTheta_sqrt_tailWeight`), so it is not bounded and
the estimate is not the unweighted one of
`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_of_dichotomy`.
But it grows subexponentially: its logarithmic derivative tends to `0` at both ends
(`TauCeti.tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact`), so for every `β > 0`,
`σ^{1/2}(t) ≤ C exp (β |t - s|) σ^{1/2}(s)`
(`TauCeti.exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul`). With `β` below the rate of
the dichotomy, the Green integral of the dichotomy is bounded in the weighted norms
(`TauCeti.eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy`).

## Main results

* `TauCeti.exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul`: the square root of the tail
  weight grows subexponentially.
* `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy`: the
  transverse estimate in the weights of a degenerate end.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics **629**,
  Springer (1978) (exponential dichotomies and the Green function of `u' = A u + g`).
-/

public section

open Filter MeasureTheory NormedSpace
open scoped NNReal ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → E} {c a : ℝ}

/-- **The square root of the tail weight grows subexponentially.** If `γ` is `C¹` and does not
vanish on `[a, ∞)`, `c > 0`, `s⁻² = O(‖γ s‖)` and `γ' = O(s⁻³)` as `s → ∞`, then for every
`β > 0` there is `C` with `σ^{1/2}(t) ≤ C exp (β |t - s|) σ^{1/2}(s)` for all `t`, `s`. -/
theorem exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ s ≥ a, γ s ≠ 0) (hc : 0 < c) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) {β : ℝ} (hβ : 0 < β) :
    ∃ C, ∀ t s, √(tailWeight γ c a t) ≤ C * Real.exp (β * |t - s|) * √(tailWeight γ c a s) := by
  have hpos (s : ℝ) : 0 < √(tailWeight γ c a s) :=
    Real.sqrt_pos.2 (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s)
  exact exists_forall_le_mul_exp_mul_abs_sub_mul
    (((contDiff_tailWeight hγ hne).sqrt fun s ↦ (Real.sqrt_pos.1 (hpos s)).ne').differentiable
      one_ne_zero) hpos
    (tendsto_deriv_sqrt_tailWeight_div_sqrt_cocompact
      (Eventually.of_forall fun s ↦ hγ.differentiable one_ne_zero s) hfold hfold') hβ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {A P : X →L[ℝ] X} {K α : ℝ≥0} {p : ℝ≥0∞}

/-- **The transverse estimate at a degenerate end.** Let `σ = TauCeti.tailWeight γ c a` be the
weight of a degenerate end, for `γ` `C¹` and nonvanishing on `[a, ∞)`, `c > 0`, `s⁻² = O(‖γ s‖)`
and `γ' = O(s⁻³)` as `s → ∞`. Let `exp (t A)` have an exponential dichotomy on a Banach space `X`
with constant `K`, rate `α > 0` and a projection commuting with `A`. Then for `1 ≤ p` there are
constants `C` and `δ > 0` such that every compactly supported `C¹` section `ξ : ℝ → X` and every
`r` with `‖r‖ ≤ δ ‖ξ‖` pointwise satisfy

`‖σ^{1/2} ξ‖_{Lᵖ} + ‖(σ^{1/2} ξ)'‖_{Lᵖ} ≤ C ‖σ^{1/2} (ξ' - A ξ - r)‖_{Lᵖ}`. -/
theorem exists_forall_eLpNorm_sqrt_tailWeight_smul_add_eLpNorm_deriv_le_of_dichotomy
    (hγ : ContDiff ℝ 1 γ) (hne : ∀ s ≥ a, γ s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) (hAP : Commute A P) (hp : 1 ≤ p) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ ξ r : ℝ → X, ContDiff ℝ 1 ξ → HasCompactSupport ξ →
      AEStronglyMeasurable r → (∀ t, ‖r t‖ ≤ δ * ‖ξ t‖) →
      eLpNorm (fun t ↦ √(tailWeight γ c a t) • ξ t) p volume +
          eLpNorm (deriv fun t ↦ √(tailWeight γ c a t) • ξ t) p volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun t ↦ √(tailWeight γ c a t) • (deriv ξ t - A (ξ t) - r t)) p volume := by
  have hpos (s : ℝ) : 0 < √(tailWeight γ c a s) :=
    Real.sqrt_pos.2 (tailWeight_pos hc (fun s hs ↦ hne s hs.le) s)
  have hρd : Differentiable ℝ fun s ↦ √(tailWeight γ c a s) :=
    ((contDiff_tailWeight hγ hne).sqrt fun s ↦ (Real.sqrt_pos.1 (hpos s)).ne').differentiable
      one_ne_zero
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  -- the weight grows at most like `exp (α |t - s| / 2)`, and varies slowly
  obtain ⟨C₀, hC₀⟩ := exists_forall_sqrt_tailWeight_le_mul_exp_mul_abs_sub_mul hγ hne hc hfold
    hfold' (half_pos hα')
  obtain ⟨K₀, hK₀⟩ := exists_forall_abs_deriv_sqrt_tailWeight_le hγ hne hc hfold hfold'
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0 0
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    nlinarith [hpos 0]
  have hK₀0 : 0 ≤ K₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK₀ 0)) (hpos 0)
  set κ : ℝ := 2 * (K * C₀) / (α - α / 2) with hκ_def
  have hκ : 0 ≤ κ := div_nonneg (by positivity) (by linarith)
  set δ : ℝ := (2 * (κ + 1))⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ : κ * δ ≤ 2⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨1 + 2 * κ * (1 + K₀ + ‖A‖ + δ), δ, hδ0, fun ξ r hξ hξc hr hrδ ↦ ?_⟩
  -- pass to `ℝ≥0`-valued constants and back
  have hCe : (C₀.toNNReal : ℝ) = C₀ := Real.coe_toNNReal _ hC₀0
  have hKe : (K₀.toNNReal : ℝ) = K₀ := Real.coe_toNNReal _ hK₀0
  have hδe : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal _ hδ0.le
  have key := eLpNorm_smul_add_eLpNorm_deriv_smul_le_of_dichotomy (C := C₀.toNNReal)
    (K' := K₀.toNNReal) (δ := δ.toNNReal) hs hu hAP (half_lt_self hα') hρd
    (fun s ↦ (hpos s).le) (by rwa [hCe]) (by rwa [hKe]) hξ hξc hr (by rwa [hδe])
    (by rwa [hCe, hδe, ← hκ_def]) hp
  rwa [hCe, hKe, hδe, ← hκ_def] at key

end TauCeti
