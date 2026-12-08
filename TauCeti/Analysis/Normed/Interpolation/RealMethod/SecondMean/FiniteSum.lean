/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Assembling finite sums of mean representations

For Banach endpoints and a finite intermediate exponent, the second mean of a finite
family is bounded by the ℓᵖ norm of the coordinate second means, where
`1/p = (1-θ)/p₀ + θ/p₁`. This is the upper norm estimate
for interpolation of finite sums. Independent dilations of the coordinate representations
balance their two endpoint norms with the required powers of the coordinate sizes.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V ι : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T2Space V]
  [CompleteSpace X₀] [CompleteSpace X₁]
  [Fintype ι] [DecidableEq ι]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {p₀ p₁ : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Assemble a finite family of mean representations in separate coordinates. -/
theorem IsMeanRepresentation.sum_interSingle {u : ι → ℝ → C.inter} {x : ι → C.SumSpace}
    (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) :
    (C.piLp ι p₀ p₁).IsMeanRepresentation
      (fun t ↦ ∑ i, C.interSingle p₀ p₁ i (u i t)) (∑ i, C.sumSingle p₀ p₁ i (x i)) := by
  have he (t : ℝ) :
      (C.piLp ι p₀ p₁).fstToSum ((C.piLp ι p₀ p₁).interFst
        (∑ i, C.interSingle p₀ p₁ i (u i t))) =
      ∑ i, C.sumSingle p₀ p₁ i (C.fstToSum (C.interFst (u i t))) := by
    simp only [map_sum, interFst_apply, interSingle_fst, sumSingle_fstToSum]
  have hi (i : ι) : Integrable
      (fun t ↦ C.sumSingle p₀ p₁ i (C.fstToSum (C.interFst (u i t)))) multHaar :=
    ((C.sumSingle p₀ p₁ i).restrictScalars ℝ).integrable_comp (hu i).integrable
  rw [isMeanRepresentation_iff]
  have his : Integrable (fun t ↦ ∑ i, C.sumSingle p₀ p₁ i
      (C.fstToSum (C.interFst (u i t)))) multHaar :=
    integrable_finsetSum (f := fun i t ↦
      C.sumSingle p₀ p₁ i (C.fstToSum (C.interFst (u i t)))) Finset.univ (fun i _ ↦ hi i)
  refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (C.interSingle p₀ p₁ i).continuous.comp_aestronglyMeasurable (hu i).aestronglyMeasurable,
    his.congr (.of_forall fun t ↦ (he t).symm), ?_⟩
  simp_rw [he]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [ContinuousLinearMap.coe_restrictScalars', (hu i).integral_eq] using
      ((C.sumSingle p₀ p₁ i).restrictScalars ℝ).integral_comp_comm (hu i).integrable

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T2Space V]
  [CompleteSpace X₀] [CompleteSpace X₁] in
private theorem weighted_sum_interSingle_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (L : C.inter →L[𝕜] Y)
    (P : (C.piLp ι p₀ p₁).inter →L[𝕜] PiLp q (fun _ : ι ↦ Y))
    (hP : ∀ v : ι → C.inter, P (∑ i, C.interSingle p₀ p₁ i (v i)) =
      WithLp.toLp q (fun i ↦ L (v i)))
    {r : ℝ} {u : ι → ℝ → C.inter} (hu : ∀ i, AEStronglyMeasurable (u i) multHaar)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, eLpNorm (fun t ↦ t ^ r * ‖L (u i t)‖) q multHaar ≤ ENNReal.ofReal (a i)) :
    eLpNorm (fun t ↦ t ^ r * ‖P (∑ i, C.interSingle p₀ p₁ i (u i t))‖) q multHaar ≤
      ENNReal.ofReal ‖WithLp.toLp q a‖ := by
  have bound (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : ι → ℝ → ℝ) (c : ι → ℝ)
      (hc : ∀ i, 0 ≤ c i)
      (hfc : ∀ i, eLpNorm (f i) q multHaar ≤ ENNReal.ofReal (c i)) :
      eLpNorm (fun t ↦ WithLp.toLp q fun i ↦ f i t) q multHaar ≤
        ENNReal.ofReal ‖WithLp.toLp q c‖ := by
    have hm (i : ι) : MemLp (f i) q multHaar :=
      (hfc i).trans_lt ENNReal.ofReal_lt_top
    let w := WithLp.toLp q fun i ↦ (hm i).toLp (f i)
    let e := Lp.piLpEquiv q ℝ (fun _ : ι ↦ ℝ) multHaar
    have he : e.symm w =ᵐ[multHaar] fun t ↦ WithLp.toLp q fun i ↦ f i t := by
      filter_upwards [Lp.coeFn_piLpEquiv_symm (𝕜 := ℝ) w,
        ae_all_iff.mpr fun i ↦ (hm i).coeFn_toLp] with t ht ht'
      exact ht.trans (PiLp.ext ht')
    rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [e.symm.norm_map]
    apply PiLp.norm_mono
    intro i
    simp only [w, Lp.norm_toLp, Real.norm_of_nonneg (hc i)]
    simpa only [ENNReal.toReal_ofReal (hc i)] using
      (ENNReal.toReal_le_toReal (hm i).eLpNorm_ne_top ENNReal.ofReal_ne_top).2 (hfc i)
  have hm : MemLp (fun t ↦ WithLp.toLp q (fun i ↦ t ^ r * ‖L (u i t)‖)) q multHaar :=
    MemLp.of_eval_piLp fun i ↦ memLp_iff.mpr ((h i).trans_lt ENNReal.ofReal_lt_top)
  have hs : AEStronglyMeasurable (fun t ↦ t ^ r *
      ‖P (∑ i, C.interSingle p₀ p₁ i (u i t))‖) multHaar :=
    (measurable_id.pow_const r).aestronglyMeasurable.mul
      (P.continuous.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (C.interSingle p₀ p₁ i).continuous.comp_aestronglyMeasurable (hu i))).norm
  refine (eLpNorm_congr_norm_ae hs hm.aestronglyMeasurable ?_).le.trans
    (bound q (fun i t ↦ t ^ r * ‖L (u i t)‖) a ha h)
  filter_upwards [ae_pos_multHaar] with t ht
  rw [hP, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))]
  calc t ^ r * ‖WithLp.toLp q (fun i ↦ L (u i t))‖ =
      ‖t ^ r • WithLp.toLp q (fun i ↦ ‖L (u i t)‖)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        exact congrArg (t ^ r * ·) (PiLp.norm_norm (WithLp.toLp q (fun i ↦ L (u i t)))).symm
       _ = _ := by congr 1

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T2Space V]
  [CompleteSpace X₀] [CompleteSpace X₁] in
private theorem meanENorms_sum_interSingle_le {θ : ℝ} {u : ι → ℝ → C.inter}
    (hu : ∀ i, AEStronglyMeasurable (u i) multHaar) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₀ : ∀ i, C.meanENormFst θ p₀ (u i) ≤ ENNReal.ofReal (a i))
    (h₁ : ∀ i, C.meanENormSnd θ p₁ (u i) ≤ ENNReal.ofReal (b i)) :
    (C.piLp ι p₀ p₁).meanENormFst θ p₀
        (fun t ↦ ∑ i, C.interSingle p₀ p₁ i (u i t)) ≤
      ENNReal.ofReal ‖WithLp.toLp p₀ a‖ ∧
    (C.piLp ι p₀ p₁).meanENormSnd θ p₁
        (fun t ↦ ∑ i, C.interSingle p₀ p₁ i (u i t)) ≤
      ENNReal.ofReal ‖WithLp.toLp p₁ b‖ := by
  constructor
  · rw [meanENormFst_def]
    apply weighted_sum_interSingle_le C.interFst (C.piLp ι p₀ p₁).interFst _ hu ha
      (by simpa only [meanENormFst_def] using h₀)
    intro v
    simp only [map_sum, interFst_apply, interSingle_fst]
    simpa only [PiLp.toLp_apply, interFst_apply] using
      PiLp.univ_sum_single (WithLp.toLp p₀ (fun i ↦ C.interFst (v i)))
  · rw [meanENormSnd_def]
    apply weighted_sum_interSingle_le C.interSnd (C.piLp ι p₀ p₁).interSnd _ hu hb
      (by simpa only [meanENormSnd_def] using h₁)
    intro v
    simp only [map_sum, interSnd_apply, interSingle_snd]
    simpa only [PiLp.toLp_apply, interSnd_apply] using
      PiLp.univ_sum_single (WithLp.toLp p₁ (fun i ↦ C.interSnd (v i)))

omit [DecidableEq ι] [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀]
  [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [ContinuousAdd V] [T2Space V] [CompleteSpace X₀] [CompleteSpace X₁]
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] in
private theorem meanENorms_dilate_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {θ : ℝ} (hθp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    {u : ι → ℝ → C.inter} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h₀ : ∀ i, C.meanENormFst θ p₀ (u i) ≤ ENNReal.ofReal (a i))
    (h₁ : ∀ i, C.meanENormSnd θ p₁ (u i) ≤ ENNReal.ofReal (a i))
    (hN : 0 < ‖WithLp.toLp p a‖) :
    let N := ‖WithLp.toLp p a‖
    let c := fun i ↦ (a i / N) ^ (p.toReal / p₀.toReal - p.toReal / p₁.toReal)
    (∀ i, 0 < c i) ∧
      (∀ i, C.meanENormFst θ p₀ (fun t ↦ u i (c i * t)) ≤
        ENNReal.ofReal (N * (a i / N) ^ (p.toReal / p₀.toReal))) ∧
      (∀ i, C.meanENormSnd θ p₁ (fun t ↦ u i (c i * t)) ≤
        ENNReal.ofReal (N * (a i / N) ^ (p.toReal / p₁.toReal))) := by
  let N := ‖WithLp.toLp p a‖
  let d := p.toReal / p₀.toReal - p.toReal / p₁.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have he : (1 - θ) * (p.toReal / p₀.toReal) + θ * (p.toReal / p₁.toReal) = 1 := by
    have hh := congrArg (p.toReal * ·) hθp
    rw [ENNReal.toReal_inv, mul_inv_cancel₀ (ENNReal.toReal_pos hp0 hp).ne'] at hh
    simp only [ENNReal.toReal_inv] at hh
    linear_combination -hh
  have scale (i : ι) (e z : ℝ) (hz : d * e + 1 = z) :
      ((a i / N) ^ d) ^ e * a i = N * (a i / N) ^ z := by
    have hbase : 0 < a i / N := div_pos (ha i) hN
    rw [← Real.rpow_mul hbase.le, ← hz, Real.rpow_add hbase, Real.rpow_one]
    field_simp [N, ne_of_gt hN]
  have hc (i : ι) : 0 < (a i / N) ^ d := Real.rpow_pos_of_pos (div_pos (ha i) hN) _
  refine ⟨hc, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [meanENormFst_comp_mul_left _ (hc i)]
    calc ENNReal.ofReal (((a i / N) ^ d) ^ θ) * C.meanENormFst θ p₀ (u i)
        ≤ ENNReal.ofReal (((a i / N) ^ d) ^ θ) * ENNReal.ofReal (a i) := by gcongr; exact h₀ i
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hc i).le _)]
        exact congrArg ENNReal.ofReal
          (scale i θ (p.toReal / p₀.toReal) (by dsimp [d]; nlinarith [he]))
  · rw [meanENormSnd_comp_mul_left _ (hc i)]
    calc ENNReal.ofReal (((a i / N) ^ d) ^ (θ - 1)) * C.meanENormSnd θ p₁ (u i)
        ≤ ENNReal.ofReal (((a i / N) ^ d) ^ (θ - 1)) * ENNReal.ofReal (a i) := by gcongr; exact h₁ i
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hc i).le _)]
        exact congrArg ENNReal.ofReal (scale i (θ - 1) (p.toReal / p₁.toReal)
          (by dsimp [d]; nlinarith [he]))

private theorem secondMean_sum_sumSingle_le_of_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {θ : ℝ} (hθp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    (x : ι → C.SumSpace) (a : ι → ℝ)
    (ha : ∀ i, C.secondMean θ p₀ p₁ (x i) < ENNReal.ofReal (a i)) :
    (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
      ENNReal.ofReal ‖WithLp.toLp p a‖ := by
  have ha0 (i : ι) : 0 < a i := ENNReal.ofReal_pos.mp (zero_le.trans_lt (ha i))
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hN : 0 < ‖WithLp.toLp p a‖ :=
    PiLp.norm_pos_of_norm_apply_pos (i := Classical.arbitrary ι) (by
      simpa only [PiLp.toLp_apply, Real.norm_of_nonneg (ha0 _).le] using
        ha0 (Classical.arbitrary ι))
  have hex (i : ι) : ∃ u, C.IsMeanRepresentation u (x i) ∧
      max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u) < ENNReal.ofReal (a i) := by
    have hi := ha i
    rw [secondMean_def] at hi
    obtain ⟨v, hv⟩ := iInf_lt_iff.mp hi
    obtain ⟨hv, hb⟩ := iInf_lt_iff.mp hv
    exact ⟨v, hv, hb⟩
  choose u hu hb using hex
  let N := ‖WithLp.toLp p a‖
  obtain ⟨hc, h₀, h₁⟩ := meanENorms_dilate_le hp hθp ha0
    (fun i ↦ (le_max_left _ _).trans (hb i).le) (fun i ↦ (le_max_right _ _).trans (hb i).le) hN
  have hv := fun i ↦ (hu i).comp_mul_left (hc i)
  have hbound := meanENorms_sum_interSingle_le (fun i ↦ (hv i).aestronglyMeasurable)
    (fun i ↦ mul_nonneg hN.le (Real.rpow_nonneg (div_pos (ha0 i) hN).le _))
    (fun i ↦ mul_nonneg hN.le (Real.rpow_nonneg (div_pos (ha0 i) hN).le _)) h₀ h₁
  have hnorm (q : ℝ≥0∞) (hq : q ≠ 0) :
      ‖WithLp.toLp q (fun i ↦ N * (a i / N) ^ (p.toReal / q.toReal))‖ = N :=
    PiLp.norm_toLp_mul_div_rpow (p := q) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      hp hq (fun i ↦ (ha0 i).le)
  dsimp only [N] at hnorm
  exact (secondMean_le (IsMeanRepresentation.sum_interSingle hv)).trans
    (max_le (by simpa only [hnorm p₀ (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne'] using hbound.1)
      (by simpa only [hnorm p₁ (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'] using hbound.2))

/-- The second mean on a finite sum is bounded by the ℓᵖ norm of any nonnegative
coordinate bounds, with constant one. The intermediate exponent is finite; either
endpoint exponent may be infinite. -/
theorem secondMean_sum_sumSingle_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {θ : ℝ} (hθp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    (x : ι → C.SumSpace) (a : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (ha : ∀ i, C.secondMean θ p₀ p₁ (x i) ≤ ENNReal.ofReal (a i)) :
    (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
      ENNReal.ofReal ‖WithLp.toLp p a‖ := by
  have hcont : Continuous (fun ε : ℝ ↦ ‖WithLp.toLp p (fun i ↦ a i + ε)‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp _ _).comp
      (continuous_pi fun i ↦ continuous_const.add continuous_id))
  apply ge_of_tendsto (f := fun ε : ℝ ↦
    ENNReal.ofReal ‖WithLp.toLp p (fun i ↦ a i + ε)‖)
    (b := (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)))
    (x := 𝓝[>] (0 : ℝ))
  · simpa only [add_zero] using
      ENNReal.tendsto_ofReal ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply secondMean_sum_sumSingle_le_of_lt hp hθp x (fun i ↦ a i + ε)
    intro i
    exact (ha i).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (ha0 i) hε)).2
      (lt_add_of_pos_right _ hε))

end TauCeti.CompatibleCouple
