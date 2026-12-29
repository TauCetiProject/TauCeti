/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.SlowVariation
public import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Examples: the central limit theorem for the symmetric Pareto law

The symmetric law `μ` on `ℝ` with `μ {|y| > x} = x⁻²` for `x ≥ 1` has mean `0` and infinite
variance. For independent `X 0, X 1, …` with law `μ` and sums `S n`:

* `S n / √(n log n)` converges in distribution to `N(0, 1)`;
* the norming `√(n log n)` is `n^{1/2} √(log n)`, where `√(log ·)` is slowly varying and
  tends to infinity;
* negative control: `S n / √n` converges in distribution to no law, so the norming of the finite
  variance case fails here.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.SlowVariationCLT

/-- The symmetric Pareto law of shape `2` and threshold `1`: a fair random sign times a variable
with law `paretoMeasure 1 2`. -/
noncomputable def symmetricPareto : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • paretoMeasure 1 2 + (2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 2).map (-·)

/-- Unfolding `symmetricPareto`. -/
theorem symmetricPareto_def : symmetricPareto =
    (2⁻¹ : ℝ≥0∞) • paretoMeasure 1 2 + (2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 2).map (-·) :=
  (rfl)

instance : IsProbabilityMeasure symmetricPareto := by
  have := isProbabilityMeasure_paretoMeasure one_pos two_pos
  have : IsProbabilityMeasure ((paretoMeasure 1 2).map (-·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact ⟨by simp [symmetricPareto_def, ENNReal.inv_two_add_inv_two]⟩

/-- The tail of the absolute value is `x⁻²` for `x ≥ 1`. -/
theorem symmetricPareto_real_abs_gt {x : ℝ} (hx : 1 ≤ x) :
    symmetricPareto.real {y | x < |y|} = (x ^ 2)⁻¹ := by
  have := isProbabilityMeasure_paretoMeasure one_pos two_pos
  have hS : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have htail : (paretoMeasure 1 2).real {y | x < |y|} = (x ^ 2)⁻¹ := by
    rw [Probability.measureReal_paretoMeasure_lt_abs zero_le_one two_pos hx]
    simp
  have hneg : ((paretoMeasure 1 2).map (-·)).real {y | x < |y|} = (x ^ 2)⁻¹ := by
    rw [map_measureReal_apply measurable_neg hS]
    simpa using htail
  have : IsProbabilityMeasure ((paretoMeasure 1 2).map (-·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [symmetricPareto_def, measureReal_add_apply
    (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, htail, hneg]
  norm_num
  ring

/-- The mean is `0`, by symmetry. -/
theorem integral_id_symmetricPareto : ∫ x, x ∂symmetricPareto = 0 := by
  have hint : Integrable (fun x ↦ x) (paretoMeasure 1 2) :=
    (Probability.integrable_id_paretoMeasure_iff one_pos two_pos).2 one_lt_two
  have hneg : Integrable (fun x ↦ x) ((paretoMeasure 1 2).map (-·)) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 hint.neg
  rw [symmetricPareto_def, integral_add_measure (hint.smul_measure (by simp))
    (hneg.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_map (by fun_prop) (by fun_prop), integral_neg]
  simp

/-- The symmetric Pareto law of shape `2` has an infinite second moment. -/
theorem not_memLp_two_id_symmetricPareto : ¬ MemLp id 2 symmetricPareto := by
  intro h
  have h2 := h.integrable_sq
  rw [symmetricPareto_def, integrable_add_measure,
    integrable_smul_measure (by simp) (by simp)] at h2
  exact Probability.not_integrable_sq_paretoMeasure one_pos two_pos le_rfl h2.1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **The central limit theorem for the symmetric Pareto law.** The sums normalized by `√(n log n)`
converge in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_symmetricPareto (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) symmetricPareto P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / √(n * Real.log n))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  have hmean : P[X 0] = 0 := (hX 0).integral_eq.trans integral_id_symmetricPareto
  have htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |X 0 ω|}) atTop (𝓝 (1 : ℝ≥0)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ ?_)
    dsimp only
    rw [(hX 0).measureReal_eq (p := fun y ↦ x < |y|)
      (measurableSet_lt (by fun_prop) (by fun_prop)),
      symmetricPareto_real_abs_gt hx, mul_inv_cancel₀ (by positivity), NNReal.coe_one]
  simpa [hmean] using hindep.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail
    (fun i ↦ (hX i).identDistrib (hX 0)) htail

/-- The norming constants are `n^{1/2} √(log n)`, and `√(log ·)` is slowly varying and
unbounded: the norming has the index `1 / 2` of the Gaussian law, with a slowly varying factor. -/
example : IsRegularlyVarying 0 (fun x ↦ √(Real.log x)) ∧
    Tendsto (fun x ↦ √(Real.log x)) atTop atTop ∧
    ∀ n : ℕ, √(n * Real.log n) = (n : ℝ) ^ (1 / 2 : ℝ) * √(Real.log n) := by
  refine ⟨?_, Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop, fun n ↦ ?_⟩
  · simpa only [zero_mul, ← Real.sqrt_eq_rpow] using isRegularlyVarying_log.rpow (1 / 2)
  · rw [Real.sqrt_mul n.cast_nonneg, Real.sqrt_eq_rpow n]

/-- **Negative control.** The norming `√n` of the finite variance case is too small: `S n / √n`
converges in distribution to no law. -/
example (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) symmetricPareto P) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → ℝ) :
    ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / √n) atTop Z
      (fun _ ↦ P) P' := by
  intro h
  -- Otherwise `S n / √(n log n) = (S n / √n) · (√(log n))⁻¹` would tend to `0`.
  have hb : Tendsto (fun n : ℕ ↦ (√(Real.log n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have h0 := h.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (by fun_prop) (tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun n _ ↦ (√(Real.log (n : ℕ)))⁻¹)
      (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ hb)) fun _ ↦ aemeasurable_const
  have h1 := tendstoInDistribution_symmetricPareto hindep hX
  have heq := tendstoInDistribution_unique _ (h0.congr (fun n ↦ .of_forall fun ω ↦ by
    simp only [Real.sqrt_mul n.cast_nonneg, div_eq_mul_inv, mul_inv, mul_assoc]) .rfl) h1
  -- The limit `Z * 0` has an atom at `0`, and `N(0, 1)` has none.
  have hZ : (P'.map fun ω ↦ Z ω * 0) {0} = 1 := by
    simp only [mul_zero, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ))]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hG : gaussianReal 0 1 {0} = 0 := measure_singleton 0
  rw [Measure.map_id] at heq
  exact one_ne_zero (hZ.symm.trans ((congrArg (· {0}) heq).trans hG))

end TauCeti.Examples.SlowVariationCLT
