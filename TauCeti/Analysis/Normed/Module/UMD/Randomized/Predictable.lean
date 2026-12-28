/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.RandomizedContraction
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Prod
import TauCeti.Probability.Martingale.Difference.OperatorField
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Predictable contractions from one-sided randomized bounds

A lower randomized bound controls the Lᵖ norm of any predictable contraction by
the randomized norm of the original jumps, including the initial value. This uses
only the lower bound. An upper randomized bound then gives the product estimate
in terms of the terminal value. The real contraction step has constant one and
the complex step costs π / 2 because the randomizing signs are real.

The argument works on a σ-finite filtration. Adjoining one sign turns the initial
value into a centered difference without changing either norm. Predictability
preserves centering, whereas pointwise contraction of the randomized norm only
needs measurability and a bound on the coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.4, pp. 300–301, 324–328.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {p : ℝ≥0∞}
  {C : ℝ≥0} {n : ℕ}

variable [SigmaFinite (μ.trim (F.le 0))]

private theorem RandomBound.predictable_contraction {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (h : RandomBound E false p C) (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {v : ℕ → Ω → 𝕜}
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) {K : ℝ≥0∞} (hK0 : K ≠ 0)
    (hK : ∀ (d : Fin (n + 1) → Ω × Bool → E) (a : Fin (n + 1) → Ω × Bool → 𝕜),
      let ρ := μ.prod (uniformOn (Set.univ : Set Bool))
      (∀ i, AEStronglyMeasurable (d i) ρ) → (∀ i, AEStronglyMeasurable (a i) ρ) →
      (∀ i, ∀ᵐ z ∂ρ, ‖a i z‖ ≤ 1) →
      rademacherELpNorm (fun i z ↦ a i z • d i z) p ρ ≤ K * rademacherELpNorm d p ρ) :
    eLpNorm (scalarTransform v f n) p μ ≤
      C * (K * rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  by_cases htop : eLpNorm (f n) p μ = ∞
  · have hc := h.ne_zero_of_eLpNorm_ne_zero hp0 (htop.trans_ne ENNReal.top_ne_zero)
    have hR : rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ = ∞ :=
      rademacherELpNorm_eq_top_of_eLpNorm_sum_eq_top hp0 (by simpa only [sum_jumpDiff] using htop)
    rw [hR, ENNReal.mul_top hK0, ENNReal.mul_top hc]
    exact le_top
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr htop)
  obtain ⟨G, hG, hd⟩ := hf.exists_lpDifferences_signSymmetrized hp hfn
  let ρ := μ.prod (uniformOn (Set.univ : Set Bool))
  let d (i : Fin (n + 1)) := signSymmetrized f (i + 1) - signSymmetrized f i
  choose! w hw ha hB using fun j hj ↦ (hv j hj).exists_stronglyMeasurable_fst_of_comap_le
    (uniformOn Set.univ) (hG j) (hb j hj)
  let a (i : Fin (n + 1)) (z : Ω × Bool) := w i z.1
  have ht := hd.clm_apply_of_forall (A := fun i z ↦ ContinuousLinearMap.lsmulReal 𝕜 E (a i z))
    (fun i x ↦ by
      simp only [ContinuousLinearMap.lsmulReal_apply]
      exact (ha i i.is_le).smul (stronglyMeasurable_const (b := x))) (fun i ↦ ⟨1, fun x ↦ by
      filter_upwards [hB i i.is_le] with z hz
      rw [ContinuousLinearMap.lsmulReal_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg x)⟩)
  simp only [ContinuousLinearMap.lsmulReal_apply] at ht
  have hsum : (fun z ↦ ∑ i, a i z • d i z) = signSymmetrized (scalarTransform w f) (n + 1) := by
    let := ContinuousConstSMul.smulCommClass_real 𝕜 E
    funext z
    simp only [a, d, Pi.sub_apply, signSymmetrized_succ_sub]
    rw [signSymmetrized_succ, scalarTransform_eq_sum_jumpDiff, ← Fin.sum_univ_eq_sum_range,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  have hm (j : ℕ) (_ : j ≤ n) : AEStronglyMeasurable (f j) μ :=
    ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  have hw' := aestronglyMeasurable_scalarTransform_of_coeff
    (fun j hj ↦ ((hv j hj).mono (F.le _)).congr (hw j hj)) hm
  have hle : eLpNorm (fun z ↦ ∑ i, a i z • d i z) p ρ ≤
      C * rademacherELpNorm (fun i z ↦ a i z • d i z) p ρ :=
    h.le_of_lpDifferences ht hp hp_top
  have := hd.sigmaFiniteFiltration
  have hcontr := hK d a (fun i ↦ (lpDifferences_iff.mp hd i).2.1.aestronglyMeasurable)
    (fun i ↦ ((ha i i.is_le).mono (G.le _)).aestronglyMeasurable)
    (fun i ↦ hB i i.is_le)
  rw [hsum] at hle
  dsimp only [ρ] at hle
  rw [eLpNorm_signSymmetrized_succ hw'] at hle
  dsimp only [ρ, d] at hcontr
  rw [rademacherELpNorm_signSymmetrized hm] at hcontr
  rw [eLpNorm_congr_ae (scalarTransform_congr_coeff_ae f hw)]
  exact hle.trans (mul_le_mul_right hcontr _)

/-- The lower randomized bound alone controls real predictable contractions by the
randomization of the original jumps, with no change of constant. -/
theorem RandomBound.eLpNorm_scalarTransform_le_mul_rademacherELpNorm
    (h : RandomBound E false p C) (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {v : ℕ → Ω → ℝ}
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤
      C * rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ := by
  simpa only [one_mul] using h.predictable_contraction hf hp hp_top hv hb one_ne_zero
    (fun _ _ hd ha hB ↦ by simpa only [one_mul] using rademacherELpNorm_smul_le hp hd ha hB)

/-- Complex predictable contractions satisfy the lower randomized estimate with the
factor π / 2 for contraction against real signs. -/
theorem RandomBound.eLpNorm_scalarTransform_le_mul_pi_div_two_mul_rademacherELpNorm
    [NormedSpace ℂ E] (h : RandomBound E false p C) (hf : MartingaleOnCover f F μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {v : ℕ → Ω → ℂ}
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤
      C * (ENNReal.ofReal (π / 2) * rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ) :=
  h.predictable_contraction hf hp hp_top hv hb (by positivity) fun _ _ hd ha hB ↦
    rademacherELpNorm_smul_le_pi_div_two_mul hp hd ha hB

/-- Composing the lower estimate for predictable real contractions with the upper
estimate for the original jumps gives the product of the two randomized constants. -/
theorem RandomBound.eLpNorm_scalarTransform_le_of_predictable {A B : ℝ≥0}
    (hA : RandomBound E false p A) (hB : RandomBound E true p B)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {v : ℕ → Ω → ℝ} (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ (A : ℝ≥0∞) * B * eLpNorm (f n) p μ := by
  rw [mul_assoc]
  exact (hA.eLpNorm_scalarTransform_le_mul_rademacherELpNorm hf hp hp_top hv hb).trans
    (mul_le_mul_right (hB.with_initial_value_of_martingaleOnCover hf hp hp_top n) _)

/-- The terminal estimate for complex predictable contractions costs π / 2 times the
product of the lower and upper randomized constants, since the signs are real. -/
theorem RandomBound.eLpNorm_scalarTransform_le_pi_div_two_mul_of_predictable
    [NormedSpace ℂ E] {A B : ℝ≥0}
    (hA : RandomBound E false p A) (hB : RandomBound E true p B)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {v : ℕ → Ω → ℂ} (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤
      ENNReal.ofReal (π / 2) * A * B * eLpNorm (f n) p μ := by
  rw [mul_comm _ (A : ℝ≥0∞), mul_assoc, mul_assoc]
  refine (hA.eLpNorm_scalarTransform_le_mul_pi_div_two_mul_rademacherELpNorm
    hf hp hp_top hv hb).trans ?_
  exact mul_le_mul_right (mul_le_mul_right
    (hB.with_initial_value_of_martingaleOnCover hf hp hp_top n) _) _

end TauCeti.UMD
