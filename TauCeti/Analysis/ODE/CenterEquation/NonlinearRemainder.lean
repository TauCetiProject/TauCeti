/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.LpSection

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Sobolev.Morrey.Line

/-!
# The quadratic remainder at a degenerate end

Let `u` be a trajectory with a degenerate end, `σ` the weight of that end and `P` the family of
longitudinal projections, and let `W_u` and `L_u` be the weighted spaces of that end, the
completions of the test functions `ξ : ℝ → E` in the norms

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{W^{1,q}} + ‖σ ∇_s (P ξ)‖_{L^q}`,
`‖η‖_{L_u} = ‖σ^{1/2} η‖_{L^q} + ‖σ P η‖_{L^q}`

(`TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`). In an
affine chart `u_ref + ξ` around a reference germ, the gradient-flow section
`n(u_ref + ξ) = n(u_ref) + dn(u_ref) ξ + N(ξ)` splits into its value at the reference germ, its
linearization and a nonlinear remainder `N`. This file proves the quadratic estimate of the
remainder on test functions, in the two weighted `L^q` norms that define `L_u`:

`‖σ^{1/2} (N(ξ₁) - N(ξ₂))‖_{L^q} + ‖σ P (N(ξ₁) - N(ξ₂))‖_{L^q} ≤ (L' / 2) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖ξ₁ - ξ₂‖_{W_u}`

for the test functions `ξ₁, ξ₂` in a ball of `W_u`, which form a dense subset of that ball. When
`N s 0 = 0`, the remainder `s ↦ N s (ξ s)` of such a test function is an element of `L_u`, and the
estimate is a quadratic estimate for the remainder as a map from these test functions into `L_u`.
This file does not extend `N` to a map on the whole ball of `W_u`, as a quadratic correction
argument (`TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic`) requires; the estimate here
is the analytic input for that extension.

The weights make this a genuine estimate. The weight of `L_u` on the longitudinal component is `σ`,
which grows like `s²` along a degenerate tail, while `W_u` only controls `σ^{1/2} ξ`. A quadratic
term supplies the missing factor `σ^{1/2}`: `W_u` controls `σ^{1/2} ξ` uniformly, not only in
`L^q`.

* **The supremum bound.** `σ(s)^{1/2} ‖ξ(s)‖ ≤ ‖ξ‖_{W_u}` for every `s`
  (`TauCeti.DegenerateEndWeight.sqrt_weight_mul_norm_le_norm_toWeightedSobolev`), from the
  one-dimensional Sobolev bound `‖f(s)‖ ≤ ‖f‖_{L^q} + ‖f'‖_{L^q}` applied to `f = σ^{1/2} ξ`
  (`TauCeti.enorm_le_eLpNorm_add_eLpNorm_deriv`). If `σ ≥ σ₀ > 0`, then
  `‖ξ(s)‖ ≤ σ₀^{-1/2} ‖ξ‖_{W_u}`
  (`TauCeti.DegenerateEndWeight.norm_le_inv_sqrt_mul_norm_toWeightedSobolev`).
* **The product estimate.** If `‖g(s)‖ ≤ K (‖ξ₁(s)‖ + ‖ξ₂(s)‖) ‖η(s)‖` pointwise, `σ ≥ σ₀ > 0`
  and `‖P‖ ≤ M`, then `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}` is at most
  `K (σ₀^{-1/2} + M) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖η‖_{W_u}`
  (`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le`). The term
  `σ P g` is bounded by `M K (σ^{1/2} ‖ξ₁‖ + σ^{1/2} ‖ξ₂‖) σ^{1/2} ‖η‖`, and the term `σ^{1/2} g` by
  `K (‖ξ₁‖ + ‖ξ₂‖) σ^{1/2} ‖η‖`; in both the first factors are bounded uniformly by the supremum
  bound.
* **The quadratic remainder.** A family of maps `N s` with
  `‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for `‖x‖, ‖y‖ ≤ r` satisfies the quadratic
  estimate above with `L' = L (σ₀^{-1/2} + M)` for the test functions in the ball of radius
  `σ₀^{1/2} r` of `W_u`
  (`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`).
  This applies to the nonlinear part `N s x = n(u s + x) - n(u s) - dn(u s) x` of a map `n` along a
  continuous curve `u` whose derivative is `L`-Lipschitz at the points of `u` on balls of radius `r`
  (`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_remainder_sub_le`),
  by the quadratic mean value inequality
  (`Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le`).
* **The remainder in `L_u`.** If moreover `N s 0 = 0` and `E` is complete, the quadratic estimate
  against `0` puts `σ^{1/2} N(ξ)` and `σ P N(ξ)` in `L^q`
  (`TauCeti.DegenerateEndWeight.memLp_sqrt_weight_smul_apply`,
  `TauCeti.DegenerateEndWeight.memLp_weight_smul_proj_apply`), so `N(ξ)` is an element of `L_u`
  (`TauCeti.DegenerateEndWeight.ofMemLp`), and
  `‖N(ξ₁) - N(ξ₂)‖_{L_u} ≤ (L' / 2) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖ξ₁ - ξ₂‖_{W_u}`
  (`TauCeti.DegenerateEndWeight.norm_ofMemLp_apply_sub_ofMemLp_apply_le`).

The model is that of `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace`: sections are maps from
the line into a fixed space `E`, and the remainder acts on values, so it is measured by the two
weighted `L^q` norms that define `L_u`, applied to the function `s ↦ N s (ξ s)`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Distributions Metric Set
open scoped ENNReal

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-! ### The supremum bound of `W_u` -/

/-- **The supremum bound of `W_u`.** For a test function `ξ` and every `s`,
`σ(s)^{1/2} ‖ξ(s)‖ ≤ ‖ξ‖_{W_u}`. -/
theorem sqrt_weight_mul_norm_le_norm_toWeightedSobolev (ξ : 𝓓ℝ) (s : ℝ) :
    √(w.weight s) * ‖ξ s‖ ≤ ‖w.toWeightedSobolev q ξ‖ := by
  set φ := w.sqrtWeightSMul ξ
  have hφ : ⇑φ = fun s ↦ √(w.weight s) • ξ s := w.coe_sqrtWeightSMul ξ
  have hφ' : deriv φ = ⇑(LineDeriv.lineDerivOp (1 : ℝ) φ) :=
    funext fun s ↦ (TestFunction.lineDerivOp_one_apply_eq_deriv φ s).symm
  have h₀ := (φ.continuous.memLp_of_hasCompactSupport (p := q) (μ := volume)
    φ.hasCompactSupport).eLpNorm_ne_top
  have h₁ : eLpNorm (deriv φ) q volume ≠ ∞ := by
    rw [hφ']
    exact ((LineDeriv.lineDerivOp (1 : ℝ) φ).continuous.memLp_of_hasCompactSupport
      (LineDeriv.lineDerivOp (1 : ℝ) φ).hasCompactSupport).eLpNorm_ne_top
  have key := enorm_le_eLpNorm_add_eLpNorm_deriv (φ.contDiff.of_le (by simp)).contDiffOn
    (t := s) (Fact.out : 1 ≤ q)
  have hs : √(w.weight s) * ‖ξ s‖ = ‖φ s‖ := by
    rw [hφ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_toWeightedSobolev, norm_weightedSobolevEmbedding, hs, ← hφ, ← toReal_eNorm]
  calc ‖φ s‖ₑ.toReal ≤ (eLpNorm φ q volume).toReal + (eLpNorm (deriv φ) q volume).toReal := by
        rw [← ENNReal.toReal_add h₀ h₁]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₀, h₁⟩) key
    _ ≤ _ := le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **The unweighted supremum bound of `W_u`.** If the weight is at least `σ₀ > 0`, then
`‖ξ(s)‖ ≤ σ₀^{-1/2} ‖ξ‖_{W_u}` for a test function `ξ` and every `s`. -/
theorem norm_le_inv_sqrt_mul_norm_toWeightedSobolev {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) (ξ : 𝓓ℝ) (s : ℝ) :
    ‖ξ s‖ ≤ (√σ₀)⁻¹ * ‖w.toWeightedSobolev q ξ‖ := by
  have hσ₀' : 0 < √σ₀ := Real.sqrt_pos.2 hσ₀
  rw [le_inv_mul_iff₀ hσ₀']
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hσ s)) (norm_nonneg _)).trans
    (w.sqrt_weight_mul_norm_le_norm_toWeightedSobolev q ξ s)

/-! ### The product estimate -/

/-- The first norm of `L_u`, of a test function, is at most its norm in `W_u`. -/
private theorem eLpNorm_sqrt_weight_smul_le (η : 𝓓ℝ) :
    eLpNorm (fun s ↦ √(w.weight s) • η s) q volume ≤
      ENNReal.ofReal ‖w.toWeightedSobolev q η‖ := by
  have h₀ : eLpNorm (fun s ↦ √(w.weight s) • η s) q volume ≠ ∞ := by
    rw [← w.coe_sqrtWeightSMul η]
    exact ((w.sqrtWeightSMul η).continuous.memLp_of_hasCompactSupport
      (w.sqrtWeightSMul η).hasCompactSupport).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal h₀, norm_toWeightedSobolev, norm_weightedSobolevEmbedding]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- The pointwise bound behind the first norm of `L_u` in the product estimate: if
`‖x‖ ≤ K (‖ξ₁(s)‖ + ‖ξ₂(s)‖) ‖η(s)‖`, then
`σ(s)^{1/2} ‖x‖ ≤ K σ₀^{-1/2} (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) σ(s)^{1/2} ‖η(s)‖`. -/
private theorem norm_sqrt_weight_smul_le {σ₀ K : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    (hK : 0 ≤ K) {ξ₁ ξ₂ η : 𝓓ℝ} {s : ℝ} {x : E} (hx : ‖x‖ ≤ K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖) :
    ‖√(w.weight s) • x‖ ≤ K * (√σ₀)⁻¹ *
      (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) * ‖√(w.weight s) • η s‖ := by
  have hu (ξ : 𝓓ℝ) := w.norm_le_inv_sqrt_mul_norm_toWeightedSobolev q hσ₀ hσ ξ s
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(w.weight s) * ‖x‖ ≤ √(w.weight s) * (K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖) := by gcongr
    _ = K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * (√(w.weight s) * ‖η s‖) := by ring
    _ ≤ K * ((√σ₀)⁻¹ * ‖w.toWeightedSobolev q ξ₁‖ + (√σ₀)⁻¹ * ‖w.toWeightedSobolev q ξ₂‖) *
          (√(w.weight s) * ‖η s‖) := by
        gcongr
        exacts [hu ξ₁, hu ξ₂]
    _ = _ := by ring

/-- The pointwise bound behind the second norm of `L_u` in the product estimate: if
`‖P s‖ ≤ M` and `‖x‖ ≤ K (‖ξ₁(s)‖ + ‖ξ₂(s)‖) ‖η(s)‖`, then
`σ(s) ‖P s x‖ ≤ K M (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) σ(s)^{1/2} ‖η(s)‖`, since
`σ(s) ‖ξᵢ(s)‖ ‖η(s)‖ = σ(s)^{1/2} ‖ξᵢ(s)‖ σ(s)^{1/2} ‖η(s)‖`. -/
private theorem norm_weight_smul_proj_le {M K : ℝ} (hP : ∀ s, ‖w.proj s‖ ≤ M) (hK : 0 ≤ K)
    {ξ₁ ξ₂ η : 𝓓ℝ} {s : ℝ} {x : E} (hx : ‖x‖ ≤ K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖) :
    ‖w.weight s • w.proj s x‖ ≤ K * M *
      (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) * ‖√(w.weight s) • η s‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  have hW (ξ : 𝓓ℝ) := w.sqrt_weight_mul_norm_le_norm_toWeightedSobolev q ξ s
  have hσs : w.weight s = √(w.weight s) * √(w.weight s) :=
    (Real.mul_self_sqrt (w.weight_pos s).le).symm
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (w.weight_pos s).le]
  calc w.weight s * ‖w.proj s x‖ ≤ w.weight s * (M * (K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖)) :=
        mul_le_mul_of_nonneg_left (((w.proj s).le_opNorm _).trans
          (mul_le_mul (hP s) hx (norm_nonneg _) hM)) (w.weight_pos s).le
    _ = K * M * (√(w.weight s) * ‖ξ₁ s‖ + √(w.weight s) * ‖ξ₂ s‖) *
          (√(w.weight s) * ‖η s‖) := by
        linear_combination (M * (K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖)) * hσs
    _ ≤ K * M * (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) *
          (√(w.weight s) * ‖η s‖) := by
        gcongr
        exacts [hW ξ₁, hW ξ₂]

/-- **The product estimate in `L_u`.** If the weight is at least `σ₀ > 0`, the operators `P s` have
norm at most `M`, and `‖g(s)‖ ≤ K (‖ξ₁(s)‖ + ‖ξ₂(s)‖) ‖η(s)‖` for test functions `ξ₁, ξ₂, η`, then
the weighted `L^q` expression `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}`, which defines the norm of `L_u`
on test functions, is at most
`K (σ₀^{-1/2} + M) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖η‖_{W_u}`. -/
theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le {σ₀ M K : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M) {g : ℝ → E}
    (hg : AEStronglyMeasurable g volume) {ξ₁ ξ₂ η : 𝓓ℝ}
    (hgle : ∀ s, ‖g s‖ ≤ K * (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖η s‖) :
    eLpNorm (fun s ↦ √(w.weight s) • g s) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s (g s)) q volume ≤
      ENNReal.ofReal (K * ((√σ₀)⁻¹ + M) *
        (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) * ‖w.toWeightedSobolev q η‖) := by
  set W₁ := ‖w.toWeightedSobolev q ξ₁‖
  set W₂ := ‖w.toWeightedSobolev q ξ₂‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  rcases lt_or_ge K 0 with hK | hK
  · -- A negative constant forces `g = 0`.
    have hg0 : g = 0 := funext fun s ↦ norm_le_zero_iff.1 <| (hgle s).trans <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK.le (by positivity))
        (norm_nonneg _)
    simp [hg0]
  have h₁ (s : ℝ) := w.norm_sqrt_weight_smul_le q hσ₀ hσ hK (hgle s)
  have h₂ (s : ℝ) := w.norm_weight_smul_proj_le q hP hK (hgle s)
  have hsq : AEStronglyMeasurable (fun s ↦ √(w.weight s)) volume :=
    w.contDiff_sqrt_weight.continuous.aestronglyMeasurable
  have hm₁ : AEStronglyMeasurable (fun s ↦ √(w.weight s) • g s) volume := hsq.smul hg
  have hm₂ : AEStronglyMeasurable (fun s ↦ w.weight s • w.proj s (g s)) volume :=
    w.contDiff_weight.continuous.aestronglyMeasurable.smul <| by
      simpa using (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        w.contDiff_proj.continuous.aestronglyMeasurable hg
  have hη := w.eLpNorm_sqrt_weight_smul_le q η
  have hc₁ : 0 ≤ K * (√σ₀)⁻¹ * (W₁ + W₂) := by positivity
  have hc₂ : 0 ≤ K * M * (W₁ + W₂) := by positivity
  calc _ ≤ ENNReal.ofReal (K * (√σ₀)⁻¹ * (W₁ + W₂)) *
          eLpNorm (fun s ↦ √(w.weight s) • η s) q volume +
        ENNReal.ofReal (K * M * (W₁ + W₂)) * eLpNorm (fun s ↦ √(w.weight s) • η s) q volume :=
        add_le_add (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm₁ (ae_of_all _ h₁) q)
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm₂ (ae_of_all _ h₂) q)
    _ ≤ ENNReal.ofReal (K * (√σ₀)⁻¹ * (W₁ + W₂)) * ENNReal.ofReal ‖w.toWeightedSobolev q η‖ +
        ENNReal.ofReal (K * M * (W₁ + W₂)) * ENNReal.ofReal ‖w.toWeightedSobolev q η‖ := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ### The quadratic remainder -/

/-- A test function in the ball of radius `σ₀^{1/2} r` of `W_u` takes values in the ball of
radius `r`. -/
private theorem norm_apply_le_of_norm_toWeightedSobolev_le {σ₀ r : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) (s : ℝ) :
    ‖ξ s‖ ≤ r :=
  (w.norm_le_inv_sqrt_mul_norm_toWeightedSobolev q hσ₀ hσ ξ s).trans <| by
    rwa [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ₀)]

/-- For `N` jointly continuous on `ℝ × closedBall 0 r` and a test function `ξ` in the ball of
radius `σ₀^{1/2} r` of `W_u`, the section `s ↦ N s (ξ s)` is continuous. -/
private theorem continuous_apply_apply {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    {N : ℝ → E → E} (hNc : ContinuousOn (Function.uncurry N) (univ ×ˢ closedBall 0 r)) {ξ : 𝓓ℝ}
    (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) : Continuous fun s ↦ N s (ξ s) :=
  hNc.comp_continuous (continuous_id.prodMk ξ.continuous) fun s ↦
    ⟨mem_univ _,
      mem_closedBall_zero_iff.2 (w.norm_apply_le_of_norm_toWeightedSobolev_le q hσ₀ hσ hξ s)⟩

/-- **The quadratic remainder estimate on test functions of `W_u`, in the weighted norms of
`L_u`.** Let the weight be at least `σ₀ > 0`
and the operators `P s` have norm at most `M`, and let `N s` be a family of maps, jointly continuous
on `ℝ × closedBall 0 r`, with `‖N s x - N s y‖ ≤ (L / 2) (‖x‖ + ‖y‖) ‖x - y‖` for
`‖x‖, ‖y‖ ≤ r`. Then for test functions `ξ₁, ξ₂` in the ball of radius `σ₀^{1/2} r` of `W_u`, the
weighted `L^q` expression `‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q}` that defines the norm of `L_u` on test
functions, applied to `g s = N s (ξ₁ s) - N s (ξ₂ s)`, is at most
`(L (σ₀^{-1/2} + M) / 2) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖ξ₁ - ξ₂‖_{W_u}`. -/
theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le {σ₀ M L r : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M) {N : ℝ → E → E}
    (hNc : ContinuousOn (Function.uncurry N) (univ ×ˢ closedBall 0 r))
    (hN : ∀ s x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N s x - N s y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
    {ξ₁ ξ₂ : 𝓓ℝ} (hξ₁ : ‖w.toWeightedSobolev q ξ₁‖ ≤ √σ₀ * r)
    (hξ₂ : ‖w.toWeightedSobolev q ξ₂‖ ≤ √σ₀ * r) :
    eLpNorm (fun s ↦ √(w.weight s) • (N s (ξ₁ s) - N s (ξ₂ s))) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s (N s (ξ₁ s) - N s (ξ₂ s))) q volume ≤
      ENNReal.ofReal (L * ((√σ₀)⁻¹ + M) / 2 *
        (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) *
          ‖w.toWeightedSobolev q (ξ₁ - ξ₂)‖) := by
  have hr {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) :=
    w.norm_apply_le_of_norm_toWeightedSobolev_le q hσ₀ hσ hξ
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_le q hσ₀ hσ hP
    ((w.continuous_apply_apply q hσ₀ hσ hNc hξ₁).sub
      (w.continuous_apply_apply q hσ₀ hσ hNc hξ₂)).aestronglyMeasurable (ξ₁ := ξ₁) (ξ₂ := ξ₂)
    (η := ξ₁ - ξ₂) (K := L / 2) fun s ↦ by
      simpa using hN s (ξ₁ s) (ξ₂ s) (hr hξ₁ s) (hr hξ₂ s)
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  ring

/-- **The quadratic remainder of a map along a curve, on test functions of `W_u`, in the weighted
norms of `L_u`.** Let `u` be a continuous
curve in `E` and `n : E → E` a map that is differentiable on the closed balls of radius `r` about
the points of `u`, with `‖dn(z) - dn(u s)‖ ≤ L ‖z - u s‖` there. Let the weight be at least
`σ₀ > 0` and the operators `P s` have norm at most `M`. Then the nonlinear part
`N s x = n(u s + x) - n(u s) - dn(u s) x` of `n` along `u` satisfies, for test functions `ξ₁, ξ₂`
in the ball of radius `σ₀^{1/2} r` of `W_u`, the quadratic estimate
`‖σ^{1/2} g‖_{L^q} + ‖σ P g‖_{L^q} ≤ (L (σ₀^{-1/2} + M) / 2) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖ξ₁ - ξ₂‖_{W_u}`
for `g s = N s (ξ₁ s) - N s (ξ₂ s)`, in the weighted `L^q` norms that define `L_u` on test
functions. -/
theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_remainder_sub_le {σ₀ M L r : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M) {n : E → E}
    {u : ℝ → E} (hu : Continuous u) (hn : ∀ s, ∀ z ∈ closedBall (u s) r, DifferentiableAt ℝ n z)
    (hn' : ∀ s, ∀ z ∈ closedBall (u s) r, ‖fderiv ℝ n z - fderiv ℝ n (u s)‖ ≤ L * ‖z - u s‖)
    {ξ₁ ξ₂ : 𝓓ℝ} (hξ₁ : ‖w.toWeightedSobolev q ξ₁‖ ≤ √σ₀ * r)
    (hξ₂ : ‖w.toWeightedSobolev q ξ₂‖ ≤ √σ₀ * r) :
    eLpNorm (fun s ↦ √(w.weight s) • ((n (u s + ξ₁ s) - n (u s) - fderiv ℝ n (u s) (ξ₁ s)) -
          (n (u s + ξ₂ s) - n (u s) - fderiv ℝ n (u s) (ξ₂ s)))) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s ((n (u s + ξ₁ s) - n (u s) -
          fderiv ℝ n (u s) (ξ₁ s)) - (n (u s + ξ₂ s) - n (u s) - fderiv ℝ n (u s) (ξ₂ s)))) q
          volume ≤
      ENNReal.ofReal (L * ((√σ₀)⁻¹ + M) / 2 *
        (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) *
          ‖w.toWeightedSobolev q (ξ₁ - ξ₂)‖) := by
  rcases le_or_gt r 0 with hr | hr
  · -- For `r ≤ 0` both test functions vanish.
    have h0 {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) : ξ = 0 :=
      w.toWeightedSobolev_injective q <| by
        rw [map_zero, ← norm_le_zero_iff]
        exact hξ.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hr)
    simp [h0 hξ₁, h0 hξ₂]
  -- The derivative of `n` is continuous along `u`.
  have hfu : Continuous fun s ↦ fderiv ℝ n (u s) :=
    continuous_iff_continuousAt.2 fun s ↦ ContinuousAt.comp
      (continuousAt_of_locally_lipschitz hr L fun z hz ↦ by
        simpa only [dist_eq_norm] using hn' s z (mem_closedBall.2 hz.le)) hu.continuousAt
  refine w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le q hσ₀ hσ hP
    (N := fun s x ↦ n (u s + x) - n (u s) - fderiv ℝ n (u s) x) ?_ (fun s x y hx hy ↦ ?_) hξ₁ hξ₂
  · -- Joint continuity of the remainder.
    rintro ⟨s, x⟩ ⟨-, hx⟩
    have hx' : u s + x ∈ closedBall (u s) r := by
      simpa [dist_eq_norm] using hx
    refine ContinuousAt.continuousWithinAt ?_
    have h₁ : ContinuousAt (fun p : ℝ × E ↦ n (u p.1 + p.2)) (s, x) :=
      (hn s _ hx').continuousAt.comp (f := fun p : ℝ × E ↦ u p.1 + p.2) (by fun_prop)
    have h₂ : ContinuousAt (fun p : ℝ × E ↦ n (u p.1)) (s, x) :=
      (hn s _ (mem_closedBall_self hr.le)).continuousAt.comp (f := fun p : ℝ × E ↦ u p.1)
        (by fun_prop)
    exact (h₁.sub h₂).sub ((hfu.comp continuous_fst).clm_apply continuous_snd).continuousAt
  · -- The quadratic mean value inequality on the ball about `u s`.
    have hmem {v : E} (hv : ‖v‖ ≤ r) : u s + v ∈ closedBall (u s) r := by
      simpa [dist_eq_norm] using hv
    have key := (convex_closedBall (u s) r).norm_image_sub_sub_le_of_norm_fderiv_sub_le
      (hn s) (hn' s) (hmem hy) (hmem hx)
    simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at key
    calc ‖n (u s + x) - n (u s) - fderiv ℝ n (u s) x -
          (n (u s + y) - n (u s) - fderiv ℝ n (u s) y)‖ =
          ‖n (u s + x) - n (u s + y) - fderiv ℝ n (u s) (x - y)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ L / 2 * (‖y‖ + ‖x‖) * ‖x - y‖ := key
      _ = L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by rw [add_comm ‖y‖]

/-! ### The remainder as a map into `L_u` -/

section Target

variable {σ₀ M L r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s) (hP : ∀ s, ‖w.proj s‖ ≤ M)
  {N : ℝ → E → E} (hNc : ContinuousOn (Function.uncurry N) (univ ×ˢ closedBall 0 r))
  (hN : ∀ s x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖N s x - N s y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖)
  (hN0 : ∀ s, N s 0 = 0)
include hσ₀ hσ hP hNc hN hN0

/-- The weighted `L^q` expression of the norm of `L_u` is finite on the remainder `N s (ξ s)` of a
test function `ξ` in the ball of radius `σ₀^{1/2} r` of `W_u`, when `N s 0 = 0`: this is the
quadratic estimate against `0`. -/
private theorem eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top {ξ : 𝓓ℝ}
    (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) :
    eLpNorm (fun s ↦ √(w.weight s) • N s (ξ s)) q volume +
      eLpNorm (fun s ↦ w.weight s • w.proj s (N s (ξ s))) q volume ≠ ⊤ := by
  have h0 : ‖w.toWeightedSobolev q 0‖ ≤ √σ₀ * r := by
    rw [map_zero, norm_zero]
    exact (norm_nonneg _).trans hξ
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le q hσ₀ hσ hP hNc hN hξ h0
  simp only [FunLike.coe_zero, Pi.zero_apply, hN0, sub_zero] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- **The transverse component of the remainder lies in `L^q`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`, if
moreover `N s 0 = 0`, then `σ^{1/2} N(ξ)` lies in `L^q` for every test function `ξ` in the ball of
radius `σ₀^{1/2} r` of `W_u`. -/
theorem memLp_sqrt_weight_smul_apply {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) :
    MemLp (fun s ↦ √(w.weight s) • N s (ξ s)) q volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <| lt_top_iff_ne_top.2
    (ENNReal.add_ne_top.1 (w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top q
      hσ₀ hσ hP hNc hN hN0 hξ)).1

/-- **The longitudinal component of the remainder lies in `L^q`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`, if
moreover `N s 0 = 0`, then `σ P N(ξ)` lies in `L^q` for every test function `ξ` in the ball of
radius `σ₀^{1/2} r` of `W_u`. -/
theorem memLp_weight_smul_proj_apply {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) :
    MemLp (fun s ↦ w.weight s • w.proj s (N s (ξ s))) q volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <| lt_top_iff_ne_top.2
    (ENNReal.add_ne_top.1 (w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_apply_ne_top q
      hσ₀ hσ hP hNc hN hN0 hξ)).2

/-- **The remainder is quadratic as a map into `L_u`.** Let `E` be complete and `q < ∞`. Under the
hypotheses of
`TauCeti.DegenerateEndWeight.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le`, if
moreover `N s 0 = 0`, then the remainders `N(ξ₁)` and `N(ξ₂)` of test functions `ξ₁, ξ₂` in the
ball of radius `σ₀^{1/2} r` of `W_u` are elements of `L_u`
(`TauCeti.DegenerateEndWeight.ofMemLp`), and
`‖N(ξ₁) - N(ξ₂)‖_{L_u} ≤ (L (σ₀^{-1/2} + M) / 2) (‖ξ₁‖_{W_u} + ‖ξ₂‖_{W_u}) ‖ξ₁ - ξ₂‖_{W_u}`. -/
theorem norm_ofMemLp_apply_sub_ofMemLp_apply_le [CompleteSpace E] (hq : q ≠ ⊤) {ξ₁ ξ₂ : 𝓓ℝ}
    (hξ₁ : ‖w.toWeightedSobolev q ξ₁‖ ≤ √σ₀ * r) (hξ₂ : ‖w.toWeightedSobolev q ξ₂‖ ≤ √σ₀ * r) :
    ‖w.ofMemLp q hq (w.memLp_sqrt_weight_smul_apply q hσ₀ hσ hP hNc hN hN0 hξ₁)
        (w.memLp_weight_smul_proj_apply q hσ₀ hσ hP hNc hN hN0 hξ₁) -
      w.ofMemLp q hq (w.memLp_sqrt_weight_smul_apply q hσ₀ hσ hP hNc hN hN0 hξ₂)
        (w.memLp_weight_smul_proj_apply q hσ₀ hσ hP hNc hN hN0 hξ₂)‖ ≤
      L * ((√σ₀)⁻¹ + M) / 2 * (‖w.toWeightedSobolev q ξ₁‖ + ‖w.toWeightedSobolev q ξ₂‖) *
        ‖w.toWeightedSobolev q (ξ₁ - ξ₂)‖ := by
  have h := w.eLpNorm_sqrt_weight_smul_add_eLpNorm_weight_smul_proj_sub_le q hσ₀ hσ hP hNc hN hξ₁
    hξ₂
  rw [norm_ofMemLp_sub, ← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_add_right le_rfl |>.trans h)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_add_left le_rfl |>.trans h))]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ?_)
  -- The bound is nonnegative: it vanishes if `ξ₁ = ξ₂`, and otherwise `L ≥ 0`.
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP 0)
  by_cases h₁₂ : ξ₁ = ξ₂
  · simp [h₁₂]
  obtain ⟨s, hs⟩ : ∃ s, ξ₁ s ≠ ξ₂ s := by
    by_contra! h'
    exact h₁₂ (TestFunction.ext h')
  have hr {ξ : 𝓓ℝ} (hξ : ‖w.toWeightedSobolev q ξ‖ ≤ √σ₀ * r) :=
    w.norm_apply_le_of_norm_toWeightedSobolev_le q hσ₀ hσ hξ s
  have hpos : 0 < (‖ξ₁ s‖ + ‖ξ₂ s‖) * ‖ξ₁ s - ξ₂ s‖ := by
    have h₁ : 0 < ‖ξ₁ s - ξ₂ s‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
    have h₂ : 0 < ‖ξ₁ s‖ + ‖ξ₂ s‖ := lt_of_lt_of_le h₁ (norm_sub_le _ _)
    positivity
  have hL : 0 ≤ L := by
    have h' := (norm_nonneg _).trans (hN s (ξ₁ s) (ξ₂ s) (hr hξ₁) (hr hξ₂))
    rw [mul_assoc] at h'
    have := nonneg_of_mul_nonneg_left h' hpos
    linarith
  positivity

end Target

end DegenerateEndWeight

end TauCeti
