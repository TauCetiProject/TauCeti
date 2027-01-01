/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
public import TauCeti.Probability.Martingale.Transform.Predictable
public import TauCeti.Probability.RandomSums.Norm.Rademacher
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Martingale.Difference.Adapted
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Predictable contractions via randomized martingale bounds

For `1 ≤ p < ∞`, let `f` and `g` be martingales on a cover with σ-finite initial level.
If the real Rademacher norm of the jumps of `g` through `k` is almost everywhere at most
`K` times that of `f` through `n`, then `‖g k‖ₚ ≤ B * K * A * ‖f n‖ₚ`. Here `A` is an upper
randomized constant for the input space and `B` a lower one for the output space.
The jumps include the initial values.

For predictable scalar contractions, `‖scalarTransform v f n‖ₚ ≤ C * ‖f n‖ₚ` with
`C = B * A` for real coefficients and `C = B * (π / 2) * A` for complex coefficients.
The contraction principle gives the jump comparison for real Rademacher signs.
The sharp predictable transform estimate via cube bounds is in
`TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 300–301.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.UMD

variable {E Y Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {g : ℕ → Ω → Y} {p K : ℝ≥0∞} {A B : ℝ≥0} {n k : ℕ}

private theorem RandomBound.compare_jumps_of_probability [IsProbabilityMeasure μ]
    (hA : RandomBound E true p A) (hB : RandomBound Y false p B)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hp : 1 ≤ p) (htop : p ≠ ∞)
    (h : ∀ᵐ ω ∂μ, rademacherMeasure.lawNorm p (fun i : Fin (k + 1) ↦ jumpDiff g i ω) ≤
      K * rademacherMeasure.lawNorm p (fun i : Fin (n + 1) ↦ jumpDiff f i ω)) :
    eLpNorm (g k) p μ ≤ B * (K * (A * eLpNorm (f n) p μ)) := by
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hupper : rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ ≤
      A * eLpNorm (f n) p μ := by
    by_cases ht : eLpNorm (f n) p μ = ∞
    · have : Nontrivial E := by
        by_contra! hE
        simp [Subsingleton.elim (f n) 0] at ht
      rw [ht, ENNReal.mul_top (zero_lt_one.trans_le (hA.one_le hp₀)).ne']
      exact le_top
    have hfn := (memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (lt_top_iff_ne_top.mpr ht)
    obtain ⟨u, hu, hun, hju⟩ := hf.exists_martingale_eq_jumpDiff (hfn.integrable hp)
    simpa only [hun, hju, ite_true] using
      hA.with_initial_value hu hp htop (n := n) (by rwa [hun])
  have hj (i : Fin (k + 1)) : AEStronglyMeasurable (jumpDiff g i) μ :=
    hg.stronglyAdapted.jumpDiff.stronglyMeasurable.aestronglyMeasurable
  have hr := (rademacherELpNorm_le_mul_of_ae_lawNorm_le
    (d := fun i : Fin (n + 1) ↦ jumpDiff f i) (e := fun i : Fin (k + 1) ↦ jumpDiff g i)
    (fun _ ↦ hf.stronglyAdapted.jumpDiff.stronglyMeasurable.aestronglyMeasurable) hj h).trans
      (mul_le_mul_right hupper K)
  refine le_trans ?_ (mul_le_mul_right hr (B : ℝ≥0∞))
  rcases subsingleton_or_nontrivial Y with hY | hY
  · simp [Subsingleton.elim (g k) 0]
  by_cases ht : rademacherELpNorm (fun i : Fin (k + 1) ↦ jumpDiff g i) p μ = ∞
  · rw [ht, ENNReal.mul_top (zero_lt_one.trans_le (hB.one_le hp₀)).ne']
    exact le_top
  -- Suppressing all but one coordinate gives Lᵖ membership of every output jump.
  have hmem (i : Fin (k + 1)) : MemLp (jumpDiff g i) p μ := by
    let e : Unit ↪ Fin (k + 1) := ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩
    have hi := rademacherELpNorm_comp_embedding_le p μ (fun j : Fin (k + 1) ↦ jumpDiff g j) e hp
    rw [rademacherELpNorm_of_unique ((fun j : Fin (k + 1) ↦ jumpDiff g j) ∘ e) p μ (hj i)] at hi
    exact (memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (hi.trans_lt (lt_top_iff_ne_top.mpr ht))
  have hgk : MemLp (g k) p μ := by
    simpa only [sum_jumpDiff] using memLp_finsetSum Finset.univ (fun i _ ↦ hmem i)
  obtain ⟨u, hu, huk, hju⟩ := hg.exists_martingale_eq_jumpDiff (hgk.integrable hp)
  simpa only [huk, hju, Bool.false_eq_true, ite_false] using
    hB.with_initial_value hu hp htop (n := k) (by rwa [huk])

/-- For `1 ≤ p < ∞`, let `f` and `g` be martingales on a cover with σ-finite initial level.
If the Rademacher norm of the jumps of `g` through `k` is almost everywhere at most `K`
times that of `f` through `n`, including both initial values, then
`‖g k‖ₚ ≤ B * K * A * ‖f n‖ₚ` for any upper randomized constant `A` of `E` and lower
randomized constant `B` of `Y`. Neither path need be globally integrable. -/
theorem RandomBound.eLpNorm_le_of_lawNorm_jumpDiff_le [SigmaFinite (μ.trim (F.le 0))]
    (hA : RandomBound E true p A) (hB : RandomBound Y false p B)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hp : 1 ≤ p) (htop : p ≠ ∞)
    (h : ∀ᵐ ω ∂μ, rademacherMeasure.lawNorm p (fun i : Fin (k + 1) ↦ jumpDiff g i ω) ≤
      K * rademacherMeasure.lawNorm p (fun i : Fin (n + 1) ↦ jumpDiff f i ω)) :
    eLpNorm (g k) p μ ≤ B * K * A * eLpNorm (f n) p μ := by
  refine eLpNorm_le_mul_of_forall_restrict_le (F.le 0) fun S hS₀ hfin ↦ ?_
  by_cases hzero : μ S = 0
  · simp [Measure.restrict_eq_zero.mpr hzero]
  have := cond_isProbabilityMeasure_of_finite hzero hfin
  have hS (j : ℕ) : MeasurableSet[F j] S := F.mono j.zero_le _ hS₀
  have hc := ENNReal.inv_ne_top.mpr hzero
  have ht := hA.compare_jumps_of_probability (μ := μ[|S]) hB
    ((hf.restrict hS).smul_measure hc) ((hg.restrict hS).smul_measure hc)
    hp htop (cond_absolutelyContinuous.ae_le h)
  rw [← measure_smul_cond hfin, eLpNorm_smul_measure_of_ne_zero hzero,
    eLpNorm_smul_measure_of_ne_zero hzero,
    smul_eq_mul, smul_eq_mul, mul_left_comm ((B : ℝ≥0∞) * K * A)]
  exact mul_le_mul_right (by simpa only [mul_assoc] using ht) _

variable [SigmaFinite (μ.trim (F.le 0))]

private theorem RandomBound.scalarTransform_le_of_contraction {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] (hA : RandomBound E true p A) (hB : RandomBound E false p B)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (htop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hbound : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1)
    (hc : ∀ (x : Fin (n + 1) → E) (z : Fin (n + 1) → 𝕜), (∀ i, ‖z i‖ ≤ 1) →
      rademacherMeasure.lawNorm p (fun i ↦ z i • x i) ≤ K * rademacherMeasure.lawNorm p x) :
    eLpNorm (scalarTransform v f n) p μ ≤ B * K * A * eLpNorm (f n) p μ := by
  obtain ⟨w, hw, heq, hw₀⟩ := exists_predictable_coefficients_ae_eq hv
  have hunit (j : ℕ) : ∀ᵐ ω ∂μ, ‖w j ω‖ ≤ 1 := by
    by_cases hj : j ≤ n
    · filter_upwards [heq j hj, hbound j hj] with ω he hb
      rwa [← he]
    · simp [hw₀ j (lt_of_not_ge hj)]
  rw [eLpNorm_congr_ae (scalarTransform_congr_coeff_ae f heq)]
  have hg := hf.scalarTransform hw fun j ↦ memLp_top_of_bound
    ((hw _).mono (F.le _)).aestronglyMeasurable 1 (hunit (j + 1))
  apply hA.eLpNorm_le_of_lawNorm_jumpDiff_le hB hf hg hp htop
  filter_upwards [ae_all_iff.2 hunit] with ω hω
  simp only [jumpDiff_scalarTransform]
  exact hc (fun i ↦ jumpDiff f i ω) (fun i ↦ w i ω) (fun i ↦ hω i)

/-- For `1 ≤ p < ∞`, let `A` and `B` be upper and lower randomized constants of `E`.
If `f` is a martingale on a cover with σ-finite initial level and the real coefficients
`v` are almost everywhere predictable and bounded in norm by one through time `n`,
including time zero, then `‖scalarTransform v f n‖ₚ ≤ B * A * ‖f n‖ₚ`. -/
theorem RandomBound.eLpNorm_scalarTransform_real_le
    (hA : RandomBound E true p A) (hB : RandomBound E false p B)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (htop : p ≠ ∞)
    (v : ℕ → Ω → ℝ) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hbound : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ (B : ℝ≥0∞) * A * eLpNorm (f n) p μ := by
  simpa only [mul_one] using hA.scalarTransform_le_of_contraction (K := 1) hB hf hp htop
    v hv hbound fun x z hz ↦ by
      simpa only [Pi.smul_def', ENNReal.coe_one, one_mul] using
        Measure.lawNorm_smul_le_of_forall_norm_le
          Measure.isUnitLaw_rademacherMeasure.symmetricLaw hp (M := 1) (a := z) hz x

/-- For `1 ≤ p < ∞`, let `A` and `B` be upper and lower randomized constants of `X`.
If `u` is a martingale on a cover with σ-finite initial level and the complex coefficients
`v` are almost everywhere predictable and bounded in norm by one through time `n`,
including time zero, then `‖scalarTransform v u n‖ₚ ≤ B * (π / 2) * A * ‖u n‖ₚ`. -/
theorem RandomBound.eLpNorm_scalarTransform_complex_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {u : ℕ → Ω → X}
    (hA : RandomBound X true p A) (hB : RandomBound X false p B)
    (hu : MartingaleOnCover u F μ) (hp : 1 ≤ p) (htop : p ≠ ∞)
    (v : ℕ → Ω → ℂ) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hbound : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v u n) p μ ≤
      B * ENNReal.ofReal (π / 2) * A * eLpNorm (u n) p μ :=
  hA.scalarTransform_le_of_contraction hB hu hp htop v hv hbound fun x _ hz ↦
    Measure.lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hp x hz

end TauCeti.UMD
