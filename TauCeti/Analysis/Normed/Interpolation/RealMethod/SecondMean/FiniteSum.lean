/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# The second mean of finite sums

Finite families of mean representations can be dilated independently before they are assembled.
Balancing the coordinate weights gives the contractive inclusion of the finite sequence space of
second mean spaces into the second mean space of the endpoint sequence spaces. This is the finite
sum estimate used to interpolate simple functions with values in a Banach couple.

The main theorem is `TauCeti.CompatibleCouple.secondMean_sum_sumSingle_le`. It applies on the
finite domain of each coordinate second mean and allows infinite endpoint exponents. The
construction uses `MeasureTheory.Lp.piLpEquiv` to interchange the finite sequence norm and
the corresponding integral norm, and `PiLp.norm_toLp_mul_div_rpow` for the coordinate weights.
The coordinate representations are dilations balancing the two weighted norms against a
prescribed bound (`TauCeti.CompatibleCouple.exists_isMeanRepresentation_meanENorm_le_mul_div_rpow`).

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V ι : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [Fintype ι] {C : CompatibleCouple 𝕜 X₀ X₁ V}
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  {θ : ℝ}

private theorem meanRepresentation_piLp [CompleteSpace X₀] [CompleteSpace X₁]
    [DecidableEq ι] {u : ι → ℝ → C.inter}
    {x : ι → C.SumSpace} (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) :
    (C.piLp ι p₀ p₁).IsMeanRepresentation
      (fun t => C.interPi ι p₀ p₁ (fun i => u i t))
      (∑ i, C.sumSingle p₀ p₁ i (x i)) := by
  have htuple : AEStronglyMeasurable (fun t i => u i t) multHaar := by
    simpa only [Finset.univ_sum_single] using
      Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ =>
        (continuous_single i).comp_aestronglyMeasurable (hu i).aestronglyMeasurable)
  have hm := (C.interPi ι p₀ p₁).continuous.comp_aestronglyMeasurable
    htuple
  have hi i : Integrable (fun t => C.sumSingle p₀ p₁ i
      (C.fstToSum (C.interFst (u i t)))) multHaar := by
    simpa only [ContinuousLinearMap.coe_restrictScalars'] using
      ((C.sumSingle p₀ p₁ i).restrictScalars ℝ).integrable_comp (hu i).integrable
  rw [isMeanRepresentation_iff]
  refine ⟨hm, ?_, ?_⟩
  · simp_rw [fstToSum_interPi]
    exact integrable_finsetSum (f := fun i t => C.sumSingle p₀ p₁ i
      (C.fstToSum (C.interFst (u i t)))) _ fun i _ => hi i
  · simp_rw [fstToSum_interPi]
    rw [integral_finsetSum (f := fun i t => C.sumSingle p₀ p₁ i
      (C.fstToSum (C.interFst (u i t)))) _ fun i _ => hi i]
    congr 1 with i
    simpa only [ContinuousLinearMap.coe_restrictScalars', (hu i).integral_eq] using
      ((C.sumSingle p₀ p₁ i).restrictScalars ℝ).integral_comp_comm (hu i).integrable

private theorem secondMean_piLp_le_of_meanENorm_le [CompleteSpace X₀] [CompleteSpace X₁]
    [DecidableEq ι]
    {u : ι → ℝ → C.inter} {x : ι → C.SumSpace}
    (hu : ∀ i, C.IsMeanRepresentation (u i) (x i)) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₀ : ∀ i, C.meanENormFst θ p₀ (u i) ≤ ENNReal.ofReal (a i))
    (h₁ : ∀ i, C.meanENormSnd θ p₁ (u i) ≤ ENNReal.ofReal (b i)) :
    (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
      max (ENNReal.ofReal ‖WithLp.toLp p₀ a‖) (ENNReal.ofReal ‖WithLp.toLp p₁ b‖) := by
  have bound {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ι → ℝ → ℝ} {d : ι → ℝ}
      (hd : ∀ i, 0 ≤ d i) (h : ∀ i, eLpNorm (f i) q multHaar ≤ ENNReal.ofReal (d i)) :
      eLpNorm (fun t => WithLp.toLp q (fun i => f i t)) q multHaar ≤
        ENNReal.ofReal ‖WithLp.toLp q d‖ := by
    have hm i : MemLp (f i) q multHaar := (h i).trans_lt ENNReal.ofReal_lt_top
    have hz : MemLp (fun t => WithLp.toLp q (fun i => f i t)) q multHaar :=
      MemLp.of_eval_piLp (fun i => hm i)
    rw [← Lp.eNorm_toLp hz, ← ofReal_norm,
      ← (Lp.piLpEquiv q ℝ (fun _ : ι => ℝ) multHaar).norm_map]
    apply ENNReal.ofReal_le_ofReal
    refine PiLp.norm_mono fun i => ?_
    have heq : Lp.piLpEquiv q ℝ (fun _ : ι => ℝ) multHaar hz.toLp i = (hm i).toLp := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_piLpEquiv_apply (𝕜 := ℝ) hz.toLp i, hz.coeFn_toLp,
        (hm i).coeFn_toLp] with t h₁ h₂ h₃
      simp only [h₁, h₂, h₃, PiLp.toLp_apply]
    rw [heq, Lp.norm_toLp, Real.norm_of_nonneg (hd i)]
    exact ENNReal.toReal_le_of_le_ofReal (hd i) (h i)
  have hrep := meanRepresentation_piLp (p₀ := p₀) (p₁ := p₁) hu
  refine (secondMean_le hrep).trans (max_le_max ?_ ?_)
  · simp only [meanENormFst_def]
    have hz := bound ha (fun i => by simpa only [meanENormFst_def] using h₀ i)
    have hm := (measurable_id.pow_const (-θ)).aestronglyMeasurable.mul
      ((C.piLp ι p₀ p₁).interFst.continuous.comp_aestronglyMeasurable
        hrep.aestronglyMeasurable).norm
    simp only [id_eq] at hm
    refine (eLpNorm_congr_norm_ae hm (memLp_iff.mpr
      (hz.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable ?_).trans_le hz
    exact .of_forall fun t => by
      simp only [Pi.mul_apply, interFst_apply, coe_interPi]
      calc _ = ‖t ^ (-θ) • WithLp.toLp p₀ (fun i => ‖C.interFst (u i t)‖)‖ := by
              simpa only [norm_mul, norm_smul, norm_norm, PiLp.toLp_apply, interFst_apply]
                using congrArg (fun r : ℝ => ‖t ^ (-θ)‖ * r)
                  (PiLp.norm_norm (WithLp.toLp p₀ (fun i => C.interFst (u i t)))).symm
        _ = _ := congrArg norm (by ext i; simp [interFst_apply])
  · simp only [meanENormSnd_def]
    have hz := bound hb (fun i => by simpa only [meanENormSnd_def] using h₁ i)
    have hm := (measurable_id.pow_const (1 - θ)).aestronglyMeasurable.mul
      ((C.piLp ι p₀ p₁).interSnd.continuous.comp_aestronglyMeasurable
        hrep.aestronglyMeasurable).norm
    simp only [id_eq] at hm
    refine (eLpNorm_congr_norm_ae hm (memLp_iff.mpr
      (hz.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable ?_).trans_le hz
    exact .of_forall fun t => by
      simp only [Pi.mul_apply, interSnd_apply, coe_interPi]
      calc _ = ‖t ^ (1 - θ) • WithLp.toLp p₁ (fun i => ‖C.interSnd (u i t)‖)‖ := by
              simpa only [norm_mul, norm_smul, norm_norm, PiLp.toLp_apply, interSnd_apply]
                using congrArg (fun r : ℝ => ‖t ^ (1 - θ)‖ * r)
                  (PiLp.norm_norm (WithLp.toLp p₁ (fun i => C.interSnd (u i t)))).symm
        _ = _ := congrArg norm (by ext i; simp [interSnd_apply])

omit [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] in
/-- **Balanced representations.** If the second mean of `x` is less than `c > 0`, then for every
`N > 0` and all `r₀, r₁` with `(1 - θ) r₀ + θ r₁ = 1`, a dilation of a nearly optimal
representation of `x` has weighted norms at most `N (c / N) ^ r₀` and `N (c / N) ^ r₁`. -/
theorem exists_isMeanRepresentation_meanENorm_le_mul_div_rpow {x : C.SumSpace} {c N r₀ r₁ : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hr : (1 - θ) * r₀ + θ * r₁ = 1)
    (hx : C.secondMean θ p₀ p₁ x < ENNReal.ofReal c) :
    ∃ u, C.IsMeanRepresentation u x ∧
      C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (N * (c / N) ^ r₀) ∧
      C.meanENormSnd θ p₁ u ≤ ENNReal.ofReal (N * (c / N) ^ r₁) := by
  rw [secondMean_def] at hx
  obtain ⟨u, hu⟩ := iInf_lt_iff.mp hx
  obtain ⟨hu, hmax⟩ := iInf_lt_iff.mp hu
  let d := (c / N) ^ (r₀ - r₁)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hc hN) _
  have hpow (a r : ℝ) (har : (r₀ - r₁) * a + 1 = r) :
      d ^ a * c = N * (c / N) ^ r := by
    rw [← Real.rpow_mul (div_pos hc hN).le, ← har,
      Real.rpow_add_one (div_pos hc hN).ne']
    field_simp
  have h₀ : d ^ θ * c = N * (c / N) ^ r₀ := hpow θ r₀ (by nlinarith [hr])
  have h₁ : d ^ (θ - 1) * c = N * (c / N) ^ r₁ := hpow (θ - 1) r₁ (by nlinarith [hr])
  refine ⟨_, hu.comp_mul_left hd, ?_, ?_⟩
  · rw [meanENormFst_comp_mul_left _ hd, ← h₀, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (le_max_left _ _).trans hmax.le
  · rw [meanENormSnd_comp_mul_left _ hd, ← h₁, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (le_max_right _ _).trans hmax.le

private theorem secondMean_sum_sumSingle_le_of_lt [CompleteSpace X₀] [CompleteSpace X₁]
    [DecidableEq ι]
    (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : ι → C.SumSpace) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hx : ∀ i, C.secondMean θ p₀ p₁ (x i) < ENNReal.ofReal (c i)) :
    (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
      ENNReal.ofReal ‖WithLp.toLp p c‖ := by
  classical
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out ⟨hθ.1.le, hθ.2.le⟩ hp⟩
  cases isEmpty_or_nonempty ι
  · simp
  let N := ‖WithLp.toLp p c‖
  have hN : 0 < N := PiLp.norm_pos_of_norm_apply_pos (x := WithLp.toLp p c)
    (norm_pos_iff.mpr (hc (Classical.arbitrary ι)).ne')
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have step {r₀ r₁ : ℝ} (hr : (1 - θ) * r₀ + θ * r₁ = 1)
      (h₀ : ‖WithLp.toLp p₀ (fun i => N * (c i / N) ^ r₀)‖ ≤ N)
      (h₁ : ‖WithLp.toLp p₁ (fun i => N * (c i / N) ^ r₁)‖ ≤ N) :
      (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
        ENNReal.ofReal N := by
    choose u hu hu₀ hu₁ using fun i =>
      exists_isMeanRepresentation_meanENorm_le_mul_div_rpow (hc i) hN hr (hx i)
    exact (secondMean_piLp_le_of_meanENorm_le hu
      (fun i => mul_nonneg hN.le (Real.rpow_nonneg (div_pos (hc i) hN).le _))
      (fun i => mul_nonneg hN.le (Real.rpow_nonneg (div_pos (hc i) hN).le _)) hu₀ hu₁).trans
        (max_le (ENNReal.ofReal_le_ofReal h₀) (ENNReal.ofReal_le_ofReal h₁))
  by_cases hpt : p = ∞
  · have hend := eq_top_iff_of_inv_eq hθ hp
    obtain ⟨rfl, rfl⟩ := hend.mp hpt
    subst p
    have he : (fun i => N * (c i / N) ^ (1 : ℝ)) = c := by
      ext i
      rw [Real.rpow_one, mul_div_cancel₀ _ hN.ne']
    exact step (r₀ := 1) (r₁ := 1) (by ring) (by rw [he]) (by rw [he])
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos (hn p) hpt).ne'
  have hr := inv_toReal_eq_of_inv_eq (hn p₀) (hn p₁) ⟨hθ.1.le, hθ.2.le⟩ hp
  refine step (r₀ := p.toReal / p₀.toReal) (r₁ := p.toReal / p₁.toReal) ?_
    (PiLp.norm_toLp_mul_div_rpow (hn p) hpt (hn p₀) (fun i => (hc i).le)).le
    (PiLp.norm_toLp_mul_div_rpow (hn p) hpt (hn p₁) (fun i => (hc i).le)).le
  calc (1 - θ) * (p.toReal / p₀.toReal) + θ * (p.toReal / p₁.toReal)
      = p.toReal * ((1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹) := by ring
    _ = 1 := by rw [← hr, mul_inv_cancel₀ hpr]

/-- **The upper finite-sum inequality for the second mean.** If the coordinate second means
are finite and `1/p = (1-θ)/p₀ + θ/p₁`, assembling the coordinates does not increase their
`ℓᵖ` norm. Both endpoint exponents and the interpolated exponent may be infinite. -/
theorem secondMean_sum_sumSingle_le [CompleteSpace X₀] [CompleteSpace X₁] [DecidableEq ι]
    (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : ι → C.SumSpace) (hx : ∀ i, C.secondMean θ p₀ p₁ (x i) ≠ ∞) :
    (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ (∑ i, C.sumSingle p₀ p₁ i (x i)) ≤
      ENNReal.ofReal ‖WithLp.toLp p (fun i => (C.secondMean θ p₀ p₁ (x i)).toReal)‖ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out ⟨hθ.1.le, hθ.2.le⟩ hp⟩
  let c i := (C.secondMean θ p₀ p₁ (x i)).toReal
  have hlim : Tendsto (fun n : ℕ => WithLp.toLp p (fun i => c i + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (WithLp.toLp p c)) :=
    (PiLp.continuous_toLp p (fun _ : ι => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => by
        simpa using (tendsto_const_nhds (x := c i)).add
          tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.norm)
    (.of_forall fun n => ?_)
  apply secondMean_sum_sumSingle_le_of_lt hθ hp x
  · intro i
    exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
  · intro i
    rw [← ENNReal.ofReal_toReal (hx i)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr
      (lt_add_of_pos_right _ (by positivity))

end TauCeti.CompatibleCouple
