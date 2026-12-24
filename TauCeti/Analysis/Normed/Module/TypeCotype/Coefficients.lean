/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteIndex
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Function coefficients in spaces of finite cotype

Pisier's domination theorem applied to random-sum synthesis on a nonempty finite index set
produces a probability measure on the coefficient indices. The same measure controls every scalar
coefficient tuple by its normalized Lorentz norm. Combining this with the sharp embedding of `Lʳ`
into `L^{q,1}` bounds random sums with function coefficients by the largest scalar `Lʳ` norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 7.2.6–7.2.7, pp. 79–81.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure TauCeti
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

section Synthesis

variable [TopologicalSpace ι]

private def synthesis (hν : IsUnitLaw ν) (x : ι → E) :
    C(ι, 𝕜) →L[𝕜] Lp E q (Measure.pi fun _ : ι ↦ ν) :=
  let ha := fun i ↦ (hν.memLp_id q).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ ν) i)
  (⟨synthesisLp ha, continuous_synthesisLp ha⟩ :
    (ι → E) →L[𝕜] Lp E q (Measure.pi fun _ : ι ↦ ν)).comp
      (ContinuousLinearMap.pi fun i ↦ (ContinuousMap.evalCLM 𝕜 i).smulRight (x i))

private theorem synthesis_apply (hν : IsUnitLaw ν) (x : ι → E) (a : C(ι, 𝕜)) :
    synthesis (q := q) hν x a = synthesisLp (fun i ↦
      (hν.memLp_id q).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ ν) i)) (fun i ↦ a i • x i) := (rfl)

private theorem enorm_synthesis (hν : IsUnitLaw ν) (x : ι → E) (a : C(ι, 𝕜)) :
    ‖synthesis (q := q) hν x a‖ₑ = lawNorm ν q (fun i ↦ a i • x i) := by
  rw [synthesis_apply, enorm_synthesisLp, jointSumNorm_def, lawNorm_def]
  rfl

private theorem norm_synthesis_le (hν : IsUnitLaw ν) (x : ι → E) :
    ‖synthesis (q := q) hν x‖ ≤ (lawNorm ν q x).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun a ↦ ?_
  have h := lawNorm_smul_le_of_forall_norm_le (p := q) hν.symmetricLaw Fact.out
    (M := ‖a‖₊) (fun i ↦ a.norm_coe_le_norm i) x
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hν.memLp_id q |>.lawNorm_ne_top x)) h
  have hnorm := congrArg ENNReal.toReal (enorm_synthesis (q := q) hν x a)
  rw [toReal_eNorm] at hnorm
  rw [hnorm]
  simpa only [Pi.smul_def', ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, mul_comm] using he

private theorem synthesis_summing_bound (hν : IsUnitLaw ν) (hq : q ≠ ∞)
    {C : ℝ≥0} (hC : cot E ν q q ≤ C) (x : ι → E)
    (m : ℕ) (a : Fin m → C(ι, 𝕜)) :
    ‖WithLp.toLp q (fun k ↦ synthesis (q := q) hν x (a k))‖ ≤
      (C : ℝ) * (lawNorm ν q x).toReal * weakLpNorm (𝕜 := 𝕜) 1 a := by
  have hm : MemLp id q ν := hν.memLp_id q
  have hcot : cot (Lp E q (Measure.pi fun _ : ι ↦ ν)) ν q q ≤ C := by
    simpa only [max_self] using (hm.cot_Lp_le hq le_rfl).trans hC
  have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hcot
  have hunit : ∀ᵐ z ∂Measure.pi (fun _ : Fin m ↦ ν), ∀ k, ‖z k‖ ≤ 1 :=
    Measure.ae_le_pi (f := fun _ z ↦ ‖z‖) (f' := fun _ _ ↦ (1 : ℝ)) fun _ ↦
      hν.ae_norm_eq_one.mono fun _ h ↦ h.le
  have hbound : lawNorm ν q (fun k ↦ synthesis (q := q) hν x (a k)) ≤
      ENNReal.ofReal ((lawNorm ν q x).toReal * weakLpNorm (𝕜 := 𝕜) 1 a) := by
    rw [lawNorm_def]
    have hb : ∀ᵐ z ∂Measure.pi (fun _ : Fin m ↦ ν),
        ‖∑ k, z k • synthesis (q := q) hν x (a k)‖ ≤
          (lawNorm ν q x).toReal * weakLpNorm (𝕜 := 𝕜) 1 a := by
      filter_upwards [hunit] with z hz
      calc
        _ = ‖synthesis (q := q) hν x (∑ k, z k • a k)‖ := by simp only [_root_.map_sum, map_smul]
        _ ≤ _ := ((synthesis (q := q) hν x).le_opNorm _).trans
          (mul_le_mul (norm_synthesis_le hν x) (norm_sum_smul_le_weakLpNorm_one a hz)
            (norm_nonneg _) ENNReal.toReal_nonneg)
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound
        (hm.sum_smul_pi (fun k ↦ synthesis (q := q) hν x (a k))).aestronglyMeasurable hb
  have h := (hm.ofReal_norm_toLp_le_cot_mul hfin
    (fun k ↦ synthesis (q := q) hν x (a k))).trans (mul_le_mul' hcot hbound)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by simpa only [mul_assoc] using h)

end Synthesis

section ProbabilityWeights

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- A nonempty finite tuple in a space of cotype `q` admits probability weights on its indices such
that every scalar multiple tuple is dominated by its weighted normalized Lorentz norm.
The weights depend on the vector tuple, and work simultaneously for all scalar tuples. -/
theorem exists_isProbabilityMeasure_lawNorm_smul_le [Nonempty ι]
    (hν : IsUnitLaw ν) (hq : q ≠ ∞) {C : ℝ≥0} (hC : cot E ν q q ≤ C) (x : ι → E) :
    ∃ μ : Measure ι, IsProbabilityMeasure μ ∧ ∀ a : ι → 𝕜,
      lawNorm ν q (fun i ↦ a i • x i) ≤
        ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * C * lawNorm ν q x *
          (eLorentzNorm a q 1 μ / ENNReal.ofReal q.toReal) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let T := synthesis (q := q) hν x
  have hT (m : ℕ) (f : Fin m → C(ι, 𝕜)) :
      ‖WithLp.toLp q (fun k ↦ T (f k))‖ ≤
        ((C : ℝ) * (lawNorm ν q x).toReal) * weakLpNorm (𝕜 := 𝕜) 1 f :=
    synthesis_summing_bound hν hq hC x m f
  obtain ⟨μ, hμ, _, hμT⟩ := T.exists_isProbabilityMeasure_mixed_bound_of_summing hq hT
  let := hμ
  have hq1 : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).2 (Fact.out : 1 ≤ q)
  have hq0 : 0 < q.toReal := zero_lt_one.trans_le hq1
  have hexp : 0 ≤ 1 - 1 / q.toReal := sub_nonneg.2 (div_le_one_of_le₀ hq1 hq0.le)
  let B : ℝ := q.toReal ^ (1 / q.toReal) * (C : ℝ) * (lawNorm ν q x).toReal
  have hBeq : ENNReal.ofReal B =
      ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * C * lawNorm ν q x := by
    dsimp only [B]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal
        (hν.memLp_id q |>.lawNorm_ne_top x)]
  have hmix (g : C(ι, 𝕜)) : ‖T g‖ₑ ≤
      ENNReal.ofReal B * (∫⁻ i, ‖g i‖ₑ ∂μ) ^ (1 / q.toReal) * ‖g‖ₑ ^ (1 - 1 / q.toReal) := by
    have hI : 0 ≤ ∫ i, ‖g i‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hB : 0 ≤ B := by positivity
    have hreal : ‖T g‖ ≤ B * (∫ i, ‖g i‖ ∂μ) ^ (1 / q.toReal) *
        ‖g‖ ^ (1 - 1 / q.toReal) := by simpa only [B, mul_assoc] using hμT g
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (mul_nonneg hB (Real.rpow_nonneg hI _)),
      ENNReal.ofReal_mul hB, ← ENNReal.ofReal_rpow_of_nonneg hI (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hexp,
      ofReal_integral_norm_eq_lintegral_eNorm (Integrable.of_finite (f := ⇑g) (μ := μ))] at h
    simpa only [ofReal_norm] using h
  refine ⟨μ, hμ, fun a ↦ ?_⟩
  let g : C(ι, 𝕜) := ⟨a, continuous_of_discreteTopology⟩
  have h := T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hq1 hmix g
  have he := eLorentzNorm_one_eq_lintegral_distribution (f := a) (μ := μ)
    StronglyMeasurable.of_discrete.aestronglyMeasurable hq0
  rw [ENNReal.ofReal_toReal hq] at he ⊢
  rw [he, mul_comm q,
    ENNReal.mul_div_cancel_right (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq]
  rw [hBeq, enorm_synthesis] at h
  exact h

end ProbabilityWeights

/-- **Function coefficients above the cotype exponent.** For `q < r < ∞`, the outer
`Lʳ(μ)` norm of the pointwise `L^q` random-sum norm under the unit probability law `ν` is
bounded by the largest scalar `Lʳ(μ)` norm, with multiplier `q^(1/q) C L(q,r)` times the
random norm of the vector tuple. Here `L(q,r)` is the sharp Lorentz embedding constant
`lorentzEmbeddingConstant q r`. The measure space is arbitrary and the scalar seminorms
may be infinite; no measurability premise is needed. -/
theorem eLpNorm_lawNorm_smul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hν : IsUnitLaw ν) {r : ℝ≥0∞} (hqr : q < r) (hr : r ≠ ∞)
    {C : ℝ≥0} (hC : cot E ν q q ≤ C) (x : ι → E) (f : ι → Ω → 𝕜) :
    eLpNorm (fun ω ↦ lawNorm ν q (fun i ↦ f i ω • x i)) r μ ≤
      ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * C *
        ENNReal.ofReal (lorentzEmbeddingConstant q.toReal r.toReal) * lawNorm ν q x *
          ⨆ i, eLpNorm (f i) r μ := by
  classical
  let : MeasurableSpace ι := ⊤
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [lawNorm_of_isEmpty]
  have hq : q ≠ ∞ := hqr.ne_top
  have hq1 : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).2 (Fact.out : 1 ≤ q)
  have hqr' : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal hq hr).2 hqr
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le ((Fact.out : 1 ≤ q).trans hqr.le)).ne'
  obtain ⟨σ, hσ, hdom⟩ := exists_isProbabilityMeasure_lawNorm_smul_le hν hq hC x
  let := hσ
  let B := ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * C *
    ENNReal.ofReal (lorentzEmbeddingConstant q.toReal r.toReal) * lawNorm ν q x
  suffices h : eLpNorm (fun ω ↦ lawNorm ν q (fun i ↦ f i ω • x i)) r μ ≤
      B * ⨆ i, eLpNorm (f i) r μ by simpa only [B] using h
  have hpoint (ω) : lawNorm ν q (fun i ↦ f i ω • x i) ≤
      B * eLpNorm (fun i ↦ f i ω) r σ := by
    have he := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm
      (μ := σ) (f := fun i ↦ f i ω) (zero_lt_one.trans_le hq1) hqr' (hq1.trans_lt hqr')
    rw [ENNReal.ofReal_toReal hq, ENNReal.ofReal_toReal hr] at he
    have hd := hdom (fun i ↦ f i ω)
    rw [ENNReal.ofReal_toReal hq] at hd
    simpa only [B, eNorm_eq_self, mul_assoc, mul_left_comm, mul_comm] using
      hd.trans (mul_le_mul' le_rfl he)
  by_cases hB : B = 0
  · have hz (ω) : lawNorm ν q (fun i ↦ f i ω • x i) = 0 := by
      simpa only [hB, zero_mul, nonpos_iff_eq_zero] using hpoint ω
    simp [hz, hB]
  by_cases htop : (⨆ i, eLpNorm (f i) r μ) = ∞
  · simp [htop, ENNReal.mul_top hB]
  have hf (i) : AEStronglyMeasurable (f i) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top htop (le_iSup (fun j ↦ eLpNorm (f j) r μ) i))
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ lawNorm ν q (fun i ↦ f i ω • x i)) μ :=
    ((measurable_lawNorm_smul x).comp_aemeasurable
      (AEStronglyMeasurable.of_eval hf).aemeasurable).aestronglyMeasurable
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r hmeas (.of_forall hpoint)).trans
    (mul_le_mul' le_rfl (σ.eLpNorm_eLpNorm_finite_le_iSup hr₀ hr f))

end TauCeti.TypeCotype
