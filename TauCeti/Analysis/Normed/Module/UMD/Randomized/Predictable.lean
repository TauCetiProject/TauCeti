/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.RandomizedContraction
import TauCeti.Probability.Martingale.Difference.Symmetrization
import TauCeti.Probability.Martingale.Difference.OperatorField
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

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
  {C : ℝ≥0} {upper : Bool} {n : ℕ}

private theorem RandomBound.ne_zero_and_rademacherELpNorm_jumpDiff_eq_top
    (hC : RandomBound E upper p C) (hp : p ≠ 0) (ht : eLpNorm (f n) p μ = ∞) :
    (C : ℝ≥0∞) ≠ 0 ∧ rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ = ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (f n) 0] at ht
  refine ⟨(zero_lt_one.trans_le (hC.one_le hp)).ne', ?_⟩
  by_contra h
  rw [rademacherELpNorm_def] at h
  have h1 := ae_iff_of_countable.mp (ae_lt_top_of_eLpNorm_ne_top hp h)
    (1 : Fin (n + 1) → ℤˣ) (Probability.uniformOn_univ_singleton_ne_zero _)
  simp only [Pi.one_apply, one_smul, sum_jumpDiff, ht, lt_self_iff_false] at h1

private theorem exists_predictable_pullback {𝕜 : Type*} [NormedField 𝕜]
    {G : Filtration ℕ (inferInstance : MeasurableSpace (Ω × Bool))}
    (hG : ∀ j, (F (j - 1)).comap Prod.fst ≤ G j) {v : ℕ → Ω → 𝕜}
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hb : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    ∃ w : ℕ → Ω → 𝕜, (∀ j ≤ n, v j =ᵐ[μ] w j) ∧
      (∀ i : Fin (n + 1), StronglyMeasurable[G i.val] (fun z : Ω × Bool ↦ w i z.1)) ∧
      ∀ i : Fin (n + 1), ∀ᵐ z ∂μ.prod (uniformOn (Set.univ : Set Bool)), ‖w i z.1‖ ≤ 1 := by
  let w (j : ℕ) := if hj : j ≤ n then (hv j hj).mk (v j) else 0
  have hw (j : ℕ) (hj : j ≤ n) : v j =ᵐ[μ] w j := by
    simpa only [w, dite_eq_left hj] using (hv j hj).ae_eq_mk
  refine ⟨w, hw, ?_, ?_⟩
  · intro i
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hm : StronglyMeasurable[F (i.val - 1)] (w i) := by
      simpa only [w, dite_eq_left hi] using (hv i hi).stronglyMeasurable_mk
    exact (hm.comp_measurable (comap_measurable _)).mono (hG i)
  · intro i
    have hi := Nat.le_of_lt_succ i.isLt
    have hfst := measurePreserving_fst (μ := μ) (ν := uniformOn (Set.univ : Set Bool))
    refine hfst.quasiMeasurePreserving.ae (p := fun ω ↦ ‖w i ω‖ ≤ 1) ?_
    filter_upwards [hw i hi, hb i hi] with ω he hω
    rwa [← he]

variable [SigmaFinite (μ.trim (F.le 0))]

/-- On a σ-finite filtration either one-sided bound applies with the initial value
included among the randomized jumps. The other side uses the full terminal value. -/
theorem RandomBound.with_initial_value_of_martingaleOnCover (h : RandomBound E upper p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ) :
    let R := rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ
    let D := eLpNorm (f n) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  by_cases ht : eLpNorm (f n) p μ = ∞
  · obtain ⟨hc, hR⟩ := h.ne_zero_and_rademacherELpNorm_jumpDiff_eq_top hp0 ht
    simp only [hR, ht, ite_self, ENNReal.mul_top hc, le_refl]
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr ht)
  obtain ⟨G, -, hd⟩ := hf.exists_lpDifferences_signSymmetrized hp hfn
  have he : (fun z ↦ ∑ i : Fin (n + 1),
      (signSymmetrized f (i + 1) - signSymmetrized f i) z) = signSymmetrized f (n + 1) := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range
      (fun i ↦ signSymmetrized f (i + 1) - signSymmetrized f i), Finset.sum_range_sub,
      signSymmetrized_zero, sub_zero]
  have ht := h.le_of_lpDifferences hd hp hp_top
  rw [he, eLpNorm_signSymmetrized_succ hfn.aestronglyMeasurable,
    rademacherELpNorm_signSymmetrized
      (fun j _ ↦ ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)] at ht
  exact ht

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
  · obtain ⟨hc, hR⟩ := h.ne_zero_and_rademacherELpNorm_jumpDiff_eq_top hp0 htop
    rw [hR, ENNReal.mul_top hK0, ENNReal.mul_top hc]
    exact le_top
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr htop)
  obtain ⟨G, hG, hd⟩ := hf.exists_lpDifferences_signSymmetrized hp hfn
  let ρ := μ.prod (uniformOn (Set.univ : Set Bool))
  let d (i : Fin (n + 1)) := signSymmetrized f (i + 1) - signSymmetrized f i
  obtain ⟨w, hw, ha, hB⟩ := exists_predictable_pullback hG hv hb
  let a (i : Fin (n + 1)) (z : Ω × Bool) := w i z.1
  have ht := hd.clm_apply_of_forall (A := fun i z ↦ ContinuousLinearMap.lsmulReal 𝕜 E (a i z))
    (fun i x ↦ by
      simp only [ContinuousLinearMap.lsmulReal_apply]
      exact (ha i).smul (stronglyMeasurable_const (b := x))) (fun i ↦ ⟨1, fun x ↦ by
      filter_upwards [hB i] with z hz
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
    (fun i ↦ ((ha i).mono (G.le _)).aestronglyMeasurable) hB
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

end TauCeti.UMD
