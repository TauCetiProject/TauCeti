/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.MeanValue
public import TauCeti.Analysis.InnerProductSpace.Polar.NewtonSchulz

/-!
# Steepest descent under the operator norm

Let `E`, `F` be finite-dimensional real inner product spaces and let `f` be a real function on
`E →L[ℝ] F`, which carries its operator norm. Its gradient at `W` for the trace pairing
`LinearMap.traceInner`, which over `ℝ` is `⟪G, Z⟫ = tr (G† Z)`, is a map `G : E →ₗ[ℝ] F` with
`fderiv ℝ f W Z = ⟪G, Z⟫` for every `Z`. The dual norm of the derivative
is then the nuclear seminorm `‖G‖₁` (`TauCeti.norm_fderiv_eq_nuclear`, from the general
`TauCeti.UnitarilyInvariantSeminorm.norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp`), and
the steepest-descent direction is the canonical polar factor `U_G`, which is a contraction with
`⟪G, U_G⟫ = ‖G‖₁`.

This file combines that duality with the descent lemma `TauCeti.le_add_fderiv_add_of_lipschitz`.
If the derivative of `f` is `L`-Lipschitz, with `L ≥ 0`, along the segment from `W` to `W - η D`,
then any step `D` with operator norm at most `ρ` that captures a fraction `κ` of the nuclear
seminorm, `κ ‖G‖₁ ≤ ⟪G, D⟫`, decreases `f` by the explicit amount

`f (W - η D) ≤ f W - η κ ‖G‖₁ + (L / 2) η² ρ²`

for every step size `η ≥ 0` (`TauCeti.spectral_descent`). For the polar factor, `κ = ρ = 1`
(`TauCeti.spectral_descent_polarFactor`), and for `L > 0` the step size `η = ‖G‖₁ / L` gives a
decrease of at least `‖G‖₁² / (2 L)` (`TauCeti.spectral_descent_polarFactor_nuclear_div`).
Approximations of the polar factor enter `TauCeti.spectral_descent` through their constants `κ`
and `ρ`. For the five-step direction `TauCeti.muonDirection 5 G` of the Muon optimizer, when every
nonzero singular value of `G` is at least `‖G‖_F / 270`, these are `κ = 17/25` and `ρ = 5/4`
(`TauCeti.spectral_descent_muonDirection_five`).

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Proposition 5.
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, for the Muon direction.
-/

public section

open TauCeti.UnitarilyInvariantSeminorm

namespace TauCeti

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : (E →L[ℝ] F) → ℝ} {W : E →L[ℝ] F} {G : E →ₗ[ℝ] F} {L η : ℝ}

/-- **The dual norm of the derivative is the nuclear seminorm.** If `G` is the gradient of `f` at
`W` for the trace pairing, `fderiv ℝ f W Z = ⟪G, Z⟫`, then `‖fderiv ℝ f W‖ = ‖G‖₁`. -/
theorem norm_fderiv_eq_nuclear
    (hG : ∀ Z : E →L[ℝ] F, fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F)) :
    ‖fderiv ℝ f W‖ = nuclear ℝ E F G :=
  norm_eq_nuclear_of_forall_apply_eq_trace_adjoint_comp fun Z ↦ by
    rw [hG, LinearMap.traceInner_def, RCLike.re_to_real]

/-- **Spectral steepest descent.** Let `G` be the gradient of `f` at `W` for the trace pairing,
`fderiv ℝ f W Z = ⟪G, Z⟫`, and let the derivative of `f` be `L`-Lipschitz, with `L ≥ 0`,
along the segment from `W` to `W - η D`, for a step size `η ≥ 0`. If `‖D‖ ≤ ρ` and
`κ ‖G‖₁ ≤ ⟪G, D⟫`, then `f (W - η D) ≤ f W - η κ ‖G‖₁ + (L / 2) η² ρ²`. -/
theorem spectral_descent {D : E →ₗ[ℝ] F} {κ ρ : ℝ} (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hD : opNorm ℝ E F D ≤ ρ)
    (hκ : κ * nuclear ℝ E F G ≤ LinearMap.traceInner G D)
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap D),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap D),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap D) ≤
      f W - η * κ * nuclear ℝ E F G + L / 2 * η ^ 2 * ρ ^ 2 := by
  rw [sub_eq_add_neg] at hf hL ⊢
  refine (le_add_fderiv_add_of_lipschitz hf hL).trans ?_
  have hderiv : fderiv ℝ f W (-(η • LinearMap.toContinuousLinearMap D)) =
      -(η * LinearMap.traceInner G D) := by
    rw [map_neg, map_smul, hG, LinearMap.coe_toContinuousLinearMap, smul_eq_mul]
  have hnorm : ‖-(η • LinearMap.toContinuousLinearMap D)‖ ≤ η * ρ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη, ← opNorm_apply]
    exact mul_le_mul_of_nonneg_left hD hη
  have hsq : ‖-(η • LinearMap.toContinuousLinearMap D)‖ ^ 2 ≤ η ^ 2 * ρ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hderiv]
  have h₁ : η * (κ * nuclear ℝ E F G) ≤ η * LinearMap.traceInner G D :=
    mul_le_mul_of_nonneg_left hκ hη
  have h₂ := mul_le_mul_of_nonneg_left hsq (div_nonneg hL₀ zero_le_two)
  linarith

/-- **Steepest descent along the polar factor.** Let `G` be the gradient of `f` at `W` for the
trace pairing, and let the derivative of `f` be `L`-Lipschitz, with `L ≥ 0`, along the segment
from `W` to `W - η U_G`, for a step size `η ≥ 0`. Then `f (W - η U_G) ≤ f W - η ‖G‖₁ + (L / 2) η²`.
-/
theorem spectral_descent_polarFactor (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap G.polarFactor),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap G.polarFactor) ≤
      f W - η * nuclear ℝ E F G + L / 2 * η ^ 2 := by
  have hκ : 1 * nuclear ℝ E F G ≤ LinearMap.traceInner G G.polarFactor := by
    rw [one_mul, G.traceInner_polarFactor]
  simpa using spectral_descent hη hL₀ hG G.opNorm_polarFactor_le_one hκ hf hL

/-- **Steepest descent with step size `‖G‖₁ / L`.** Let `G` be the gradient of `f` at `W` for the
trace pairing, let `L > 0`, and let the derivative of `f` be `L`-Lipschitz along the segment from
`W` to `W - (‖G‖₁ / L) U_G`. Then this step decreases `f` by at least `‖G‖₁² / (2 L)`. -/
theorem spectral_descent_polarFactor_nuclear_div (hL₀ : 0 < L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hf : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W
        (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - (nuclear ℝ E F G / L) • LinearMap.toContinuousLinearMap G.polarFactor) ≤
      f W - nuclear ℝ E F G ^ 2 / (2 * L) := by
  have h := spectral_descent_polarFactor (div_nonneg (apply_nonneg _ G) hL₀.le) hL₀.le hG hf hL
  have hcalc : f W - nuclear ℝ E F G / L * nuclear ℝ E F G + L / 2 * (nuclear ℝ E F G / L) ^ 2 =
      f W - nuclear ℝ E F G ^ 2 / (2 * L) := by
    field_simp
    ring
  exact h.trans hcalc.le

/-- **Steepest descent along the five-step Muon direction.** Let `G` be the gradient of `f` at `W`
for the trace pairing, with every nonzero singular value of `G` at least `‖G‖_F / 270`, and let
the derivative of `f` be `L`-Lipschitz, with `L ≥ 0`, along the segment from `W` to `W - η D`,
where `D = muonDirection 5 G` and `η ≥ 0`. Then
`f (W - η D) ≤ f W - (17/25) η ‖G‖₁ + (L / 2) η² (5/4)²`. -/
theorem spectral_descent_muonDirection_five (hη : 0 ≤ η) (hL₀ : 0 ≤ L)
    (hG : ∀ Z : E →L[ℝ] F,
      fderiv ℝ f W Z = LinearMap.traceInner G (Z : E →ₗ[ℝ] F))
    (hσ : ∀ i, G.singularValues i ≠ 0 → frobenius ℝ E F G / 270 ≤ G.singularValues i)
    (hf : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)),
      DifferentiableAt ℝ f y)
    (hL : ∀ y ∈ segment ℝ W (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)),
      ‖fderiv ℝ f y - fderiv ℝ f W‖ ≤ L * ‖y - W‖) :
    f (W - η • LinearMap.toContinuousLinearMap (muonDirection 5 G)) ≤
      f W - η * (17 / 25) * nuclear ℝ E F G + L / 2 * η ^ 2 * (5 / 4) ^ 2 :=
  spectral_descent hη hL₀ hG (opNorm_muonDirection_le 5 G)
    (mul_nuclear_le_traceInner_muonDirection_five hσ) hf hL

end TauCeti
