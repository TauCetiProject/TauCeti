/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Domination of operators with finite-cotype range

An operator from `C(K, 𝕜)` into a space of cotype `q` is dominated by an `L^r` norm for every
`r > q`, under a single regular probability measure on `K`. The constant is
`q^(1/q) C ‖T‖ lorentzEmbeddingConstant q r` when the cotype constant is at most `C`.
This form of Pisier domination is useful for inclusions of principal ideals in Banach lattices:
a pointwise bound on a power sum then gives a bound on the power sum of the ambient norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.2.3 and Corollaries 7.2.5 and 7.2.13.
-/

public section

open MeasureTheory MeasureTheory.Measure Set TauCeti TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {K 𝕜 E : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {q : ℝ} {C : ℝ≥0}

/-- **Pisier domination for a finite-cotype range.** If `ν` is a probability law supported in
the scalar unit ball and `E` has `ν`-cotype `q` with constant `C`, an operator on `C(K, 𝕜)` is
dominated by all the `L^r` norms, `q < r < ∞`, for one regular probability measure on `K`.
No completeness of the range or symmetry of the coefficient law is needed. -/
theorem exists_isProbabilityMeasure_eLpNorm_bound_of_cot_le
    (T : C(K, 𝕜) →L[𝕜] E) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ (r : ℝ), q < r → ∀ f : C(K, 𝕜),
        ‖T f‖ₑ ≤ ENNReal.ofReal (q ^ (1 / q)) * C * ‖T‖ₑ *
          ENNReal.ofReal (lorentzEmbeddingConstant q r) * eLpNorm f (.ofReal r) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hmem : MemLp id (.ofReal q) ν := MemLp.of_bound aestronglyMeasurable_id 1
    (by simpa using hν)
  have hsum (n : ℕ) (f : Fin n → C(K, 𝕜)) :
      ‖WithLp.toLp (.ofReal q) (fun i ↦ T (f i))‖ ≤
        (C * ‖T‖) * weakLpNorm (𝕜 := 𝕜) 1 f := by
    have hb := (hmem.cot_le_iff ENNReal.coe_ne_top).mp hC n (fun i ↦ T (f i))
    have hR : lawNorm ν (.ofReal q) (fun i ↦ T (f i)) ≤
        ENNReal.ofReal (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f) := by
      rw [lawNorm_def]
      refine (eLpNorm_le_of_ae_bound (C := ‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f)
        (hmem.sum_smul_pi fun i ↦ T (f i)).aestronglyMeasurable ?_).trans (by simp)
      filter_upwards [Measure.ae_pi_of_ae (fun _ : Fin n ↦ hν)] with z hz
      simp_rw [← map_smul, ← _root_.map_sum]
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_sum_smul_le_weakLpNorm_one f hz) (norm_nonneg T))
    have hb' := hb.trans (mul_le_mul' le_rfl hR)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hb'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb').trans_eq (by ring)
  obtain ⟨μ, hμ, hreg, hmix⟩ := T.exists_isProbabilityMeasure_mixed_bound_of_summing
    ENNReal.ofReal_ne_top hsum
  have := hμ
  refine ⟨μ, hμ, hreg, fun r hqr f ↦ ?_⟩
  have hbound (g : C(K, 𝕜)) : ‖T g‖ₑ ≤
      (ENNReal.ofReal (q ^ (1 / q)) * C * ‖T‖ₑ) *
        (∫⁻ t, ‖g t‖ₑ ∂μ) ^ (1 / q) * ‖g‖ₑ ^ (1 - 1 / q) := by
    have h := ENNReal.ofReal_le_ofReal (hmix g)
    rw [ENNReal.toReal_ofReal hq0.le] at h
    have hexp : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq hq0.le)
    have h₁ : ENNReal.ofReal ((∫ t, ‖g t‖ ∂μ) ^ (1 / q)) =
        (∫⁻ t, ‖g t‖ₑ ∂μ) ^ (1 / q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ofReal_integral_norm_eq_lintegral_eNorm
          ((ContinuousMap.memLp (μ := μ) (p := 1) 𝕜 g).integrable le_rfl)]
    have h₂ : ENNReal.ofReal (‖g‖ ^ (1 - 1 / q)) = ‖g‖ₑ ^ (1 - 1 / q) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hexp, ofReal_norm]
    simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
      h₁, h₂, ofReal_norm, mul_assoc] using h
  have htail := T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hq hbound f
  have hdist := eLorentzNorm_one_eq_lintegral_distribution (μ := μ)
    f.continuous.aestronglyMeasurable hq0
  have hLor := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm
    (f := f) (μ := μ) hq0 hqr (hq.trans_lt hqr)
  rw [hdist, ENNReal.mul_div_right_comm, ENNReal.div_self
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top, one_mul] at hLor
  exact htail.trans ((mul_le_mul' le_rfl hLor).trans_eq (by ring))

end ContinuousLinearMap
