/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Type and cotype for a symmetric coefficient law

Let `μ` be a law of unimodular scalars (for instance real signs or Haar phases) and `ν` a
coefficient law invariant under multiplication by every scalar of modulus one. With the sequence
exponent equal to the moment, the optimal type and cotype constants of `ν` compare with those of
`μ` through the moments of `ν`:

* `TauCeti.TypeCotype.typeAt_le_eLpNorm_mul_typeAt`: `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` for `0 < p < ∞`;
* `TauCeti.TypeCotype.eLpNorm_one_mul_typeAt_le`: `‖ξ‖₁ τ^μ(p;p) ≤ τᵛ(p;p)` for `1 ≤ p < ∞`,
  when `μ` is symmetric as well;
* `TauCeti.TypeCotype.eLpNorm_mul_cotypeAt_le`: `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` for `0 < q < ∞`.

Each holds at every fixed length, and hence for the uniform constants `TauCeti.TypeCotype.tau`
and `TauCeti.TypeCotype.cot`. No moment assumption on `ν` is made: the constants take values in
`[0, ∞]`, and an infinite moment of `ν` makes the corresponding estimate hold trivially or forces
infinite `ν`-constants. All three come from freezing the coefficients `ξ` of law `ν` and
randomizing by independent unimodular scalars (`MeasureTheory.Measure.lintegral_lawNorm_smul_rpow`).
Thus for a nonzero symmetric law with finite `p`-th moment, `ν`-type `p` and unit-law type `p` are
equivalent, and unit-law cotype `q` implies `ν`-cotype `q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.18, pp. 67–68.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ ν : Measure 𝕜} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p q : ℝ≥0∞} {n : ℕ}

private theorem measurable_ofReal_norm_toLp_smul_rpow (hp : 0 < p.toReal) (x : Fin n → E) :
    Measurable fun z : Fin n → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp p (z • x)‖ ^ p.toReal := by
  have h : (fun z : Fin n → 𝕜 ↦ ENNReal.ofReal ‖WithLp.toLp p (z • x)‖ ^ p.toReal) =
      fun z ↦ ENNReal.ofReal (∑ i, ‖z i • x i‖ ^ p.toReal) := by
    funext z
    rw [ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' _) hp.le, PiLp.norm_rpow_eq_sum hp]
    simp only [Pi.smul_apply']
  rw [h]
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦
    (by fun_prop : Continuous fun z : Fin n → 𝕜 ↦ ‖z i • x i‖).measurable.pow_const _)

/-- **Type for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` at every length, for `0 < p < ∞`. -/
theorem typeAt_le_eLpNorm_mul_typeAt (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν)
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    typeAt E ν p p n ≤ eLpNorm id p ν * typeAt E μ p p n := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [typeAt_le_iff]
  intro x
  rw [← ENNReal.rpow_le_rpow_iff hpr, ← lintegral_lawNorm_smul_rpow hμ hν p x,
    ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ENNReal.mul_rpow_of_nonneg _ _ hpr.le, mul_assoc,
    mul_left_comm, ← lintegral_ofReal_norm_toLp_smul_rpow p x,
    ← lintegral_const_mul _ (measurable_ofReal_norm_toLp_smul_rpow hpr x)]
  refine lintegral_mono fun z ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  gcongr
  exact lawNorm_le_typeAt_mul _

/-- **Type for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, `τᵛ(p;p) ≤ ‖ξ‖ₚ τ^μ(p;p)` for `0 < p < ∞`. -/
theorem tau_le_eLpNorm_mul_tau (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν)
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    tau E ν p p ≤ eLpNorm id p ν * tau E μ p p := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le_eLpNorm_mul_typeAt hμ hν hp₀ hp).trans
    (mul_le_mul_right (typeAt_le_tau n) _)

/-- **Type for a symmetric law, lower bound.** For a symmetric law `μ` of unimodular scalars and a
symmetric coefficient law `ν`, `‖ξ‖₁ τ^μ(p;p) ≤ τᵛ(p;p)` at every length, for `1 ≤ p < ∞`. -/
theorem eLpNorm_one_mul_typeAt_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hμs : SymmetricLaw 𝕜 id μ)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm id 1 ν * typeAt E μ p p n ≤ typeAt E ν p p n := by
  rw [typeAt_def, typeAt_def, ENNReal.mul_iSup]
  refine iSup_mono fun x ↦ ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (eLpNorm_one_mul_lawNorm_le hμ hμs hν hp hp' x) _

/-- **Type for a symmetric law, lower bound.** For a symmetric law `μ` of unimodular scalars and a
symmetric coefficient law `ν`, `‖ξ‖₁ τ^μ(p;p) ≤ τᵛ(p;p)` for `1 ≤ p < ∞`. -/
theorem eLpNorm_one_mul_tau_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hμs : SymmetricLaw 𝕜 id μ)
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm id 1 ν * tau E μ p p ≤ tau E ν p p := by
  rw [tau_def, tau_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ eLpNorm_one_mul_typeAt_le hμ hμs hν hp hp'

/-- **Cotype for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of
unimodular scalars, `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` at every length, for `0 < q < ∞`. -/
theorem eLpNorm_mul_cotypeAt_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν)
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) :
    eLpNorm id q ν * cotypeAt E ν q q n ≤ cotypeAt E μ q q n := by
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  set C := cotypeAt E μ q q n
  by_cases hC : C = ∞
  · simp [hC]
  have hμq : MemLp id q μ :=
    (memLp_top_of_bound aestronglyMeasurable_id 1 (hμ.mono fun a ha ↦ ha.le)).mono_exponent
      le_top
  rw [cotypeAt_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.rpow_le_rpow_iff hqr, ENNReal.mul_rpow_of_nonneg _ _ hqr.le,
    ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ← lintegral_lawNorm_smul_rpow hμ hν q x,
    ← lintegral_ofReal_norm_toLp_smul_rpow q x,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hqr.le hC)]
  refine lintegral_mono fun z ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
  gcongr
  exact hμq.ofReal_norm_toLp_le_cotypeAt_mul hC _

/-- **Cotype for a symmetric law.** For a symmetric coefficient law `ν` and a law `μ` of
unimodular scalars, `‖ξ‖_q cᵛ(q;q) ≤ c^μ(q;q)` for `0 < q < ∞`. -/
theorem eLpNorm_mul_cot_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hν : SymmetricLaw 𝕜 id ν)
    (hq₀ : q ≠ 0) (hq : q ≠ ∞) :
    eLpNorm id q ν * cot E ν q q ≤ cot E μ q q := by
  rw [cot_def, cot_def, ENNReal.mul_iSup]
  exact iSup_mono fun _ ↦ eLpNorm_mul_cotypeAt_le hμ hν hq₀ hq

end TauCeti.TypeCotype
