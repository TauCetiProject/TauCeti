/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Matrix
import TauCeti.Basic.ENNReal.Approximation
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.Lp.Synthesis
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Gaussian bounds for scalar synthesis in L²

For real or complex square-integrable columns `f i`, let `Sx = ∑ i, f i • x i`. An upper bound
`A` for scalar synthesis gives `‖Sx‖₂ ≤ c A G₂(x)` for vector tuples, with the optimal
Gaussian cotype-two constant `c`. A lower scalar bound `B` gives
`B G₂(x) ≤ τ ‖Sx‖₂` with the optimal Gaussian type-two constant `τ`.
Either estimate can be used without the other, on arbitrary measure spaces and
without completeness of the target.

The matrix estimates apply to the weighted values of a common simple approximation.
An error `δ` in the Euclidean-valued second moment increases the upper scalar bound
by at most `δ` and decreases the lower bound by at most `δ`. This extends the
original real approximation argument from `GaussianSum/Synthesis.lean` to both
estimates over an arbitrary `RCLike` field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.20–7.1.21, pp. 69–71.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype
open scoped ENNReal NNReal Matrix

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {g : Measure 𝕜} {f : ι → Ω → 𝕜}

private theorem upper_approx (hg : IsStandardGaussianLaw g) (F : Ω → EuclideanSpace 𝕜 ι) (x : ι → E)
    {A C δ : ℝ≥0} (hC : cot E g 2 2 ≤ C)
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, F ω i * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖)
    (H : SimpleFunc Ω (EuclideanSpace 𝕜 ι)) (hH : MemLp H 2 μ)
    (hFH : eLpNorm (F - ⇑H) 2 μ ≤ δ) :
    eLpNorm (fun ω ↦ ∑ i, F ω i • x i) 2 μ ≤
      C * ((A : ℝ≥0∞) + δ) * lawNorm g 2 x +
        δ * ENNReal.ofReal ‖WithLp.toLp 2 x‖ := by
  let S : Matrix H.range ι 𝕜 :=
    Matrix.of fun c i ↦ (√(μ.real (H ⁻¹' {c.val})) • c.val) i
  refine (eLpNorm_sum_smul_le_add_of_eLpNorm_sub_le one_le_two hFH x).trans ?_
  rw [H.eLpNorm_two_sum_smul_eq hH, ← ENNReal.coe_add]
  refine add_le_add (S.ofReal_norm_toLp_sum_smul_le_mul_lawNorm hg x
    ((cotypeAt_le_cot _).trans hC) ?_) le_rfl
  intro a
  apply (ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mp
  rw [ENNReal.coe_add, add_mul]
  rw [eLpNorm_sub_comm] at hFH
  have ha := eLpNorm_sum_smul_le_add_of_eLpNorm_sub_le one_le_two hFH (WithLp.ofLp a)
  rw [H.eLpNorm_two_sum_smul_eq hH, WithLp.toLp_ofLp] at ha
  rw [funext (S.mulVec_apply_eq_sum a.ofLp)]
  simpa only [S, Matrix.of_apply, smul_eq_mul] using
    ha.trans (add_le_add (h a) le_rfl)

private theorem lower_approx (hg : IsStandardGaussianLaw g) (F : Ω → EuclideanSpace 𝕜 ι) (x : ι → E)
    {B T δ : ℝ≥0} (hT : tau E g 2 2 ≤ T)
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      B * ENNReal.ofReal ‖a‖ ≤ eLpNorm (fun ω ↦ ∑ i, F ω i * a i) 2 μ)
    (H : SimpleFunc Ω (EuclideanSpace 𝕜 ι)) (hH : MemLp H 2 μ)
    (hFH : eLpNorm (F - ⇑H) 2 μ ≤ δ) :
    ((B : ℝ≥0∞) - δ) * lawNorm g 2 x ≤
      T * (eLpNorm (fun ω ↦ ∑ i, F ω i • x i) 2 μ +
        δ * ENNReal.ofReal ‖WithLp.toLp 2 x‖) := by
  let S : Matrix H.range ι 𝕜 :=
    Matrix.of fun c i ↦ (√(μ.real (H ⁻¹' {c.val})) • c.val) i
  have hS (a : EuclideanSpace 𝕜 ι) :
      ↑(B - δ : ℝ≥0) * ‖a‖ ≤ ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp a)‖ := by
    have ha := eLpNorm_sum_smul_le_add_of_eLpNorm_sub_le one_le_two hFH (WithLp.ofLp a)
    rw [H.eLpNorm_two_sum_smul_eq hH, WithLp.toLp_ofLp] at ha
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_sub, ENNReal.sub_mul fun _ _ ↦ ENNReal.ofReal_ne_top, tsub_le_iff_right]
    rw [funext (S.mulVec_apply_eq_sum a.ofLp)]
    simpa only [S, Matrix.of_apply, smul_eq_mul] using (h a).trans ha
  rw [← ENNReal.coe_sub]
  rw [eLpNorm_sub_comm] at hFH
  have hx := eLpNorm_sum_smul_le_add_of_eLpNorm_sub_le one_le_two hFH x
  rw [H.eLpNorm_two_sum_smul_eq hH] at hx
  exact (S.mul_lawNorm_le_mul_ofReal_norm_toLp_sum_smul hg x
    ((typeAt_le_tau _).trans hT) hS).trans (mul_le_mul' le_rfl hx)

/-- An upper scalar synthesis bound gives the vector bound with
the optimal Gaussian cotype-two constant, including an infinite cotype constant.
The scalar bound itself implies square integrability of every column. -/
theorem eLpNorm_sum_smul_le_cot_mul_lawNorm (hg : IsStandardGaussianLaw g)
    (x : ι → E) {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖) :
    eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤ cot E g 2 2 * A * lawNorm g 2 x := by
  classical
  have := hg.isProbabilityMeasure
  have hcol (i : ι) : eLpNorm (f i) 2 μ ≤ A := by
    simpa [PiLp.single_apply] using h (PiLp.single 2 i 1)
  generalize hC : cot E g 2 2 = C
  by_cases htop : C = ∞
  · rcases eq_or_ne A 0 with rfl | hA
    · have hzero (i : ι) : f i =ᵐ[μ] 0 := by
        apply (eLpNorm_eq_zero_iff two_ne_zero).mp
        simpa using hcol i
      refine (eLpNorm_eq_zero_of_ae_zero ?_).trans_le zero_le
      filter_upwards [ae_all_iff.2 hzero] with ω hω
      simp [hω]
    have := hg.symmetricLaw.isNegInvariant
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hid : eLpNorm id 2 g ≠ 0 := by
      rw [(hg.memLp_id (by simp)).eLpNorm_two_eq_ofReal_sqrt_integral]
      simp [hg.integral_norm_sq]
    have hG := (lawNorm_eq_zero_iff hid).not.mpr hx
    rw [htop, ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hA), ENNReal.top_mul hG]
    exact le_top
  lift C to ℝ≥0 using htop
  let F : Ω → EuclideanSpace 𝕜 ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp fun i ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hcol i).trans_lt ENNReal.coe_lt_top)
  set G := lawNorm g 2 x
  have hG : G ≠ ∞ := (hg.memLp_id (by simp)).lawNorm_ne_top x
  have hM : C * G + ENNReal.ofReal ‖WithLp.toLp 2 x‖ ≠ ∞ := by finiteness
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hM (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨H, hFH, hH⟩ :=
    hF.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.coe_ne_zero.2 hδ.ne')
  refine (upper_approx hg F x hC.le h H hH hFH.le).trans ?_
  calc
    _ = C * A * G + δ * (C * G + ENNReal.ofReal ‖WithLp.toLp 2 x‖) := by ring
    _ ≤ _ := add_le_add le_rfl hδε.le

/-- A lower scalar synthesis bound gives the reverse vector bound
with the optimal Gaussian type-two constant. No upper frame bound is required. -/
theorem mul_lawNorm_le_tau_mul_eLpNorm_sum_smul (hg : IsStandardGaussianLaw g)
    (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {B : ℝ≥0}
    (h : ∀ a : EuclideanSpace 𝕜 ι,
      B * ENNReal.ofReal ‖a‖ ≤ eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ) :
    B * lawNorm g 2 x ≤ tau E g 2 2 * eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ := by
  have := hg.isProbabilityMeasure
  generalize hT : tau E g 2 2 = T
  set S := eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ
  by_cases htop : T = ∞
  · by_cases hS : S = 0
    · rcases eq_or_ne B 0 with rfl | hB
      · simp
      simp [eq_zero_of_eLpNorm_sum_smul_eq_zero (ENNReal.coe_ne_zero.2 hB) h hS]
    rw [htop, ENNReal.top_mul hS]
    exact le_top
  lift T to ℝ≥0 using htop
  let F : Ω → EuclideanSpace 𝕜 ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  refine ENNReal.mul_le_mul_of_forall_sub_mul_le
    ((hg.memLp_id (by simp)).lawNorm_ne_top x) ENNReal.coe_ne_top
    (N := ENNReal.ofReal ‖WithLp.toLp 2 x‖) ENNReal.ofReal_ne_top fun δ hδ ↦ ?_
  obtain ⟨H, hFH, hH⟩ :=
    hF.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.coe_ne_zero.2 hδ.ne')
  exact lower_approx hg F x hT.le h H hH hFH.le

end MeasureTheory.Measure.IsStandardGaussianLaw
