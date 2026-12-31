/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Lp.Weak.Basic
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Topology.ContinuousMap.PiLp

/-!
# Domination of operators with finite-cotype range

An operator `T` into a space of cotype `q` with constant `C` is `(q, 1)`-summing with constant
`C ‖T‖`. If its domain is `C(K, 𝕜)`, Pisier's theorem gives one regular probability measure `μ` on
`K` with `‖T f‖ ≤ q^(1/q) C ‖T‖ ∫₀^∞ μ {‖f‖ > t}^(1/q) dt` for every `f`. The tail integral is the
normalized Lorentz gauge `‖f‖_{q,1} / q`, so `T` is dominated by the `L^r(μ)` norm for every
`r > q`, with constant `q^(1/q) C ‖T‖ lorentzEmbeddingConstant q r`.
This form of Pisier domination is useful for inclusions of principal ideals in Banach lattices:
a pointwise bound on a power sum then gives a bound on the power sum of the ambient norms.

## Main results

* `ContinuousLinearMap.norm_toLp_le_mul_weakLpNorm_one_of_cot_le`: the summing bound.
* `ContinuousLinearMap.exists_isProbabilityMeasure_setLIntegral_bound_of_cot_le`: domination by the
  tail integral.
* `ContinuousLinearMap.exists_isProbabilityMeasure_eLpNorm_bound_of_cot_le`: domination by the
  `L^r` norms.
* `ContinuousLinearMap.norm_toLp_le_of_cot_le`: the resulting estimate for a finite family
  with a uniform pointwise `ℓ^r` bound.
* `ContinuousLinearMap.eLpNorm_sum_smul_apply_le_of_cot_le`: synthesis bounds from pointwise
  moment estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.2.3 and Corollaries 7.2.5 and 7.2.13.
-/

public section

open MeasureTheory MeasureTheory.Measure Set TauCeti TauCeti.TypeCotype
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {C : ℝ≥0}

/-- **Finite cotype gives a summing bound.** If `ν` is a probability law supported in the scalar
unit ball and `E` has `ν`-cotype `s` with constant `C`, every bounded operator `T` into `E` is
`(s, 1)`-summing with constant `C ‖T‖`: almost every randomized sum of a finite family has norm at
most the weak `ℓ¹` norm of the family. No restriction on the exponent `s ∈ [0, ∞]` is needed. -/
theorem norm_toLp_le_mul_weakLpNorm_one_of_cot_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (T : F →L[𝕜] E) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) {s : ℝ≥0∞}
    (hC : cot E ν s s ≤ C) {ι : Type*} [Fintype ι] (f : ι → F) :
    ‖WithLp.toLp s (fun i ↦ T (f i))‖ ≤ C * ‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 f := by
  have hmem : MemLp id s ν := MemLp.of_bound aestronglyMeasurable_id 1 (by simpa using hν)
  -- The cotype inequality is stated for families indexed by `Fin n`.
  let e := (Fintype.equivFin ι).symm
  rw [← PiLp.norm_toLp_comp_equiv e, ← weakLpNorm_comp_equiv 1 e f]
  set g := f ∘ e
  have hR : lawNorm ν s (fun i ↦ T (g i)) ≤
      ENNReal.ofReal (‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 g) := by
    rw [lawNorm_def]
    refine (eLpNorm_le_of_ae_bound (C := ‖T‖ * weakLpNorm (𝕜 := 𝕜) 1 g)
      (hmem.sum_smul_pi fun i ↦ T (g i)).aestronglyMeasurable ?_).trans (by simp)
    filter_upwards [Measure.ae_pi_of_ae (fun _ ↦ hν)] with z hz
    simp_rw [← map_smul, ← _root_.map_sum]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_sum_smul_le_weakLpNorm_one g hz) (norm_nonneg T))
  have h := ((hmem.cot_le_iff ENNReal.coe_ne_top).mp hC _ fun i ↦ T (g i)).trans
    (mul_le_mul' le_rfl hR)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← mul_assoc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

section Domination

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K] {q : ℝ}

/-- **Pisier domination for a finite-cotype range, tail form.** If `ν` is a probability law
supported in the scalar unit ball and `E` has `ν`-cotype `q` with constant `C`, an operator on
`C(K, 𝕜)` is dominated by the tail integral `∫₀^∞ μ {‖f‖ > t} ^ (1 / q) dt`, the normalized Lorentz
gauge `‖f‖_{q,1} / q`, for one regular probability measure `μ` on `K`.
No completeness of the range or symmetry of the coefficient law is needed. -/
theorem exists_isProbabilityMeasure_setLIntegral_bound_of_cot_le
    (T : C(K, 𝕜) →L[𝕜] E) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ f : C(K, 𝕜),
      ‖T f‖ₑ ≤ ENNReal.ofReal (q ^ (1 / q)) * C * ‖T‖ₑ *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / q) := by
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm,
    ← mul_assoc] using T.exists_isProbabilityMeasure_setLIntegral_bound_of_summing hq
      fun _ ↦ T.norm_toLp_le_mul_weakLpNorm_one_of_cot_le hν hC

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
  obtain ⟨μ, hμ, hreg, hT⟩ := T.exists_isProbabilityMeasure_setLIntegral_bound_of_cot_le hν hq hC
  refine ⟨μ, hμ, hreg, fun r hqr f ↦ (hT f).trans ?_⟩
  rw [mul_assoc _ (ENNReal.ofReal (lorentzEmbeddingConstant q r))]
  exact mul_le_mul' le_rfl (setLIntegral_measure_rpow_le_lorentzEmbeddingConstant_mul_eLpNorm
    (zero_lt_one.trans_le hq) hqr (hq.trans_lt hqr))

end Domination

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {q : ℝ}

/-- For an operator on continuous functions with a range of cotype `q`, a uniform pointwise
`ℓ^r` bound on a finite family controls the `ℓ^r` norm of its images whenever `q < r < ∞`.
The same estimate applies to real and complex principal ideal representations. -/
theorem norm_toLp_le_of_cot_le (T : C(K, 𝕜) →L[𝕜] E) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    {r : ℝ} (hq : 1 ≤ q) (hqr : q < r) (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C)
    {ι : Type*} [Fintype ι] (f : ι → C(K, 𝕜)) {B : ℝ}
    (hf : ∀ t, ‖WithLp.toLp (.ofReal r) (fun i ↦ f i t)‖ ≤ B) :
    ‖WithLp.toLp (.ofReal r) (fun i ↦ T (f i))‖ ≤
      q ^ (1 / q) * C * lorentzEmbeddingConstant q r * ‖T‖ * B := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr (hq.trans hqr.le)⟩
  rcases isEmpty_or_nonempty K with hK | hK
  · simp [Subsingleton.elim T 0, funext_iff]
  have hB := (norm_nonneg _).trans (hf (Classical.choice hK))
  have hL := lorentzEmbeddingConstant_pos (zero_lt_one.trans_le hq) hqr (hq.trans_lt hqr)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, hμ, -, hbound⟩ := T.exists_isProbabilityMeasure_eLpNorm_bound_of_cot_le hν hq hC
  let : MeasurableSpace ι := ⊤
  let F : K → PiLp (.ofReal r) (fun _ : ι ↦ 𝕜) := fun t ↦ WithLp.toLp _ (fun i ↦ f i t)
  have hFcoe : ⇑(ContinuousMap.piLp (.ofReal r) f) = F :=
    funext fun t ↦ ContinuousMap.piLp_apply _ f t
  have hF : eLpNorm F (.ofReal r) μ ≤ ENNReal.ofReal B := by
    simpa only [hFcoe, measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound (μ := μ) (p := .ofReal r) (C := B)
        (ContinuousMap.piLp (.ofReal r) f).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by simpa only [ContinuousMap.piLp_apply] using hf t)
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := Measure.count) (.ofReal r)
    (f := fun i ↦ ‖T (f i)‖ₑ) (g := fun i ↦ eLpNorm (f i) (.ofReal r) μ) .of_discrete
    (Filter.Eventually.of_forall fun i ↦ by simpa only [eNorm_eq_self] using hbound r hqr (f i))
  rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp,
    eLpNorm_count_eLpNorm_eval_piLp F] at hb
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [mul_right_comm _ (lorentzEmbeddingConstant q r) ‖T‖]
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
    ofReal_norm] using hb.trans (mul_le_mul' le_rfl hF)

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [Fintype ι]
  {r : ℝ} {B : ℝ≥0∞}

/-- **Synthesis bounds for operators on `C(K, 𝕜)`.** Let `T` be a bounded operator from `C(K, 𝕜)`
into a space of cotype `q` with constant `C`, for a probability law supported in the unit ball. If
the functions `φᵢ` satisfy `‖∑ i, φᵢ fᵢ(t)‖_{Lʳ} ≤ B` at every point `t`, where `q < r < ∞`, then
`‖∑ i, φᵢ T fᵢ‖_{Lʳ}` is at most `q^(1/q) C lorentzEmbeddingConstant q r ‖T‖ B`. -/
theorem eLpNorm_sum_smul_apply_le_of_cot_le
    (T : C(K, 𝕜) →L[𝕜] E) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (hq : 1 ≤ q) (hqr : q < r) (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) {φ : ι → Ω → 𝕜}
    (hφ : ∀ i, AEStronglyMeasurable (φ i) P) (f : ι → C(K, 𝕜))
    (hB : ∀ t, eLpNorm (fun ω ↦ ∑ i, φ i ω • f i t) (.ofReal r) P ≤ B) :
    eLpNorm (fun ω ↦ ∑ i, φ i ω • T (f i)) (.ofReal r) P ≤
      ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C * ‖T‖ₑ * B := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simp [Subsingleton.elim T 0]
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, hμ, -, hbound⟩ := T.exists_isProbabilityMeasure_eLpNorm_bound_of_cot_le hν hq hC
  set M := ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C * ‖T‖ₑ with hM
  have hF : AEStronglyMeasurable (fun z : Ω × K ↦ ∑ i, φ i z.1 • f i z.2) (P.prod μ) :=
    aestronglyMeasurable_sum_smul_prod φ (fun i ↦ ⇑(f i)) hφ
      (fun i ↦ (f i).continuous.aestronglyMeasurable)
  calc eLpNorm (fun ω ↦ ∑ i, φ i ω • T (f i)) (.ofReal r) P
      ≤ M * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, φ i ω • f i t) (.ofReal r) μ)
          (.ofReal r) P := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hφ i).smul_const _)
          (.of_forall fun ω ↦ ?_)
        have h := hbound r hqr (∑ i, φ i ω • f i)
        have hfun : ⇑(∑ i, φ i ω • f i) = fun t ↦ ∑ i, φ i ω • f i t := by
          ext t
          simp
        rw [_root_.map_sum, hfun] at h
        simp only [map_smul] at h
        rw [eNorm_eq_self, hM, ENNReal.ofReal_mul (by positivity)]
        exact h.trans_eq (by ring)
    _ = M * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, φ i ω • f i t) (.ofReal r) P)
          (.ofReal r) μ := by
        rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm hF, eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF]
    _ ≤ M * B := by
        gcongr
        simpa using eLpNorm_le_of_ae_eNorm_bound (p := .ofReal r) (C := B)
          hF.eLpNorm_prod_left (.of_forall fun t ↦ by simpa only [eNorm_eq_self] using hB t)

end ContinuousLinearMap
