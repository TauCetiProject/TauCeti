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

The simplest such field is a constant one: on a domain of finite measure `∫_Ω ⟪e, ∇v⟫ = 0` for every
`v ∈ W^{1,p}_0(Ω)` (`TauCeti.W1p.setIntegral_inner_const_gradient_eq_zero`). So the datum `G` of an
equation with right-hand side `div G` matters only up to an additive constant.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Gradient Distributions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- **A constant field is divergence free**, tested against `W^{1,p}_0(Ω)`: on a domain of finite
measure, `∫_Ω ⟪e, ∇v⟫ = 0` for every `v ∈ W^{1,p}_0(Ω)` and every vector `e`. No regularity of the
frontier of `Ω` is needed. -/
theorem W1p.setIntegral_inner_const_gradient_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] {v : W1p mu Omega p}
    (hv : v ∈ w1p0Submodule mu Omega p) (e : E) :
    ∫ x in Omega, ⟪e, W1p.gradient v x⟫_ℝ ∂mu = 0 := by
  -- Integrate by parts against the constant function `1`, whose gradient vanishes.
  have hconj : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  have : Fact (1 ≤ ENNReal.conjExponent p) := ⟨hconj.one_le⟩
  have h := W1p.setIntegral_inner_gradient_mul_value_eq_neg
    (W1p.const 1 : W1p mu Omega (ENNReal.conjExponent p)) hv e
  rw [W1p.gradient_const, integral_eq_zero_of_ae, zero_eq_neg] at h
  · rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega)
      (p := ENNReal.conjExponent p) 1] with x hx
    rw [hx, one_mul, real_inner_comm]
  · filter_upwards [Lp.coeFn_zero E (ENNReal.conjExponent p) (mu.restrict (Omega : Set E))]
      with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, zero_mul, Pi.zero_apply]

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
  set L : W1p mu Omega 2 →L[ℝ] ℝ := (innerSL ℝ (hF.toLp _)).comp W1p.gradient +
    (innerSL ℝ ((hσg w).toLp _)).comp W1p.value
  have hL : ∀ φ : W1p mu Omega 2, L φ =
      ∫ x in Omega, W1p.value w x * ⟪σ x, W1p.gradient φ x⟫_ℝ ∂mu +
        ∫ x in Omega, ⟪σ x, W1p.gradient w x⟫_ℝ * W1p.value φ x ∂mu := by
    intro φ
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, L2.inner_def]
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
