/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Pairing `H¹` functions with a divergence-free field

Let `σ` be an essentially bounded vector field on `Ω` whose weak divergence vanishes when tested
against `H¹₀(Ω)`: `∫_Ω ⟪σ, ∇ψ⟫ = 0` for every `ψ ∈ H¹₀(Ω)`. Then for `w ∈ H¹(Ω)` and
`φ ∈ H¹₀(Ω)`,

`∫_Ω w ⟪σ, ∇φ⟫ + ∫_Ω ⟪σ, ∇w⟫ φ = 0`

(in the namespace `TauCeti.W1p`,
`setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero`), which is
`∫_Ω ⟪σ, ∇(w φ)⟫ = 0` although `w φ` need not lie in `H¹₀(Ω)`. Such fields arise from a change of
unknown that absorbs a flux term `div (e u)` into the principal part of a divergence-form equation.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Gradient Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- **Pairing with a divergence-free field.** Let `σ` be an essentially bounded vector field on
`Ω` with weak divergence zero, tested against `H¹₀(Ω)`: `∫_Ω ⟪σ, ∇ψ⟫ = 0` for every
`ψ ∈ H¹₀(Ω)`. Then for every `w ∈ H¹(Ω)` and `φ ∈ H¹₀(Ω)`,
`∫_Ω w ⟪σ, ∇φ⟫ + ∫_Ω ⟪σ, ∇w⟫ φ = 0`, which is `∫_Ω ⟪σ, ∇(w φ)⟫ = 0` although `w φ` need not lie
in `H¹₀(Ω)`. -/
theorem W1p.setIntegral_value_mul_inner_gradient_add_setIntegral_inner_gradient_mul_value_eq_zero
    {σ : E → E} (hσ : MemLp σ ⊤ (mu.restrict Omega))
    (hdiv : ∀ ψ : W1p0 mu Omega 2,
      ∫ x in Omega, ⟪σ x, W1p.gradient (ψ : W1p mu Omega 2) x⟫_ℝ ∂mu = 0)
    (w : W1p mu Omega 2) (φ : W1p0 mu Omega 2) :
    ∫ x in Omega, W1p.value w x * ⟪σ x, W1p.gradient (φ : W1p mu Omega 2) x⟫_ℝ ∂mu +
      ∫ x in Omega, ⟪σ x, W1p.gradient w x⟫_ℝ * W1p.value (φ : W1p mu Omega 2) x ∂mu = 0 := by
  -- The pairing `⟪σ, ∇v⟫` is square integrable for every `v ∈ H¹(Ω)`.
  have hσg : ∀ v : W1p mu Omega 2,
      MemLp (fun x => ⟪σ x, W1p.gradient v x⟫_ℝ) 2 (mu.restrict Omega) := fun v =>
    hσ.of_bilin (inner ℝ) 1 (Lp.memLp _) continuous_inner
      (.of_forall fun x => by simpa using nnNorm_inner_le_nnNorm (σ x) (W1p.gradient v x))
  have hF : MemLp (fun x => W1p.value w x • σ x) 2 (mu.restrict Omega) :=
    (Lp.memLp (W1p.value w)).smul hσ
  -- Both sides are continuous in `φ ∈ H¹(Ω)`, so it suffices to take `φ` a test function, for which
  -- the product `w φ` does lie in `H¹₀(Ω)`.
  set L : W1p mu Omega 2 →L[ℝ] ℝ := (innerSL ℝ (hF.toLp _)).comp W1p.gradientL +
    (innerSL ℝ ((hσg w).toLp _)).comp W1p.valueL
  have hL : ∀ φ : W1p mu Omega 2, L φ =
      ∫ x in Omega, W1p.value w x * ⟪σ x, W1p.gradient φ x⟫_ℝ ∂mu +
        ∫ x in Omega, ⟪σ x, W1p.gradient w x⟫_ℝ * W1p.value φ x ∂mu := by
    intro φ
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, inner_smul_left, RCLike.conj_to_real]
    · refine integral_congr_ae ?_
      filter_upwards [(hσg w).coeFn_toLp] with x hx
      rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
        mul_comm]
  suffices hzero : (w1p0Submodule mu Omega 2 : Set (W1p mu Omega 2)) ⊆ {φ | L φ = 0} by
    rw [← hL]
    exact hzero φ.property
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun ψ => ?_
  simp only [mem_ofPred_eq, hL]
  -- The product `ψ w` of the test function `ψ` with `w` lies in `H¹₀(Ω)`.
  have hN : ∀ t : ℝ, ‖deriv id t‖₊ ≤ 1 := fun t => by simp
  have hP := hdiv ⟨_, W1p.testFunctionSMulComp_mem_w1p0Submodule ENNReal.ofNat_ne_top ψ
    contDiff_id hN w⟩
  have h1 : Integrable (fun x => W1p.value w x *
      ⟪σ x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) x⟫_ℝ) (mu.restrict Omega) :=
    (Lp.memLp _).integrable_mul (hσg _)
  have h2 : Integrable (fun x => ⟪σ x, W1p.gradient w x⟫_ℝ *
      W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ) x) (mu.restrict Omega) :=
    (hσg w).integrable_mul (Lp.memLp _)
  rw [← integral_add h1 h2, ← hP]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_testFunctionSMulComp_ae ENNReal.ofNat_ne_top ψ contDiff_id hN w,
    W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) ψ,
    gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx hv hg
  rw [hx, W1p.gradient_ofTestFunctionₗ, hg, hv, inner_add_right, inner_smul_right,
    inner_smul_right]
  simp only [deriv_id, mul_one, id]
  ring

end TauCeti
