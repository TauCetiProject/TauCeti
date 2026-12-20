/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Probability.Martingale.OnCover.Copy
import TauCeti.Probability.Martingale.OnCover.Independent

/-!
# Terminal comparison for tangent martingales

Suppose two Banach-valued martingales start at the same value and their increments are tangent:
at each step the two increments have the same conditional law given the past. A UMD cube bound
`C` controls every predictable scalar contraction of the second path by `C ^ 2` times the
terminal Lᵖ seminorm of the first. Taking all coefficients equal to one compares the terminal
seminorms, and interchanging the paths gives the reverse bound.

Only the conditional laws of the two increments are compared, not the joint law of the pair, so
the comparison for conditionally exchangeable pairs does not apply directly. Both paths are
compared with a common conditional copy instead
(`TauCeti.MartingaleOnCover.exists_common_exchangeable_copy`). On the product of the sample space
with a sequence of independent uniform variables, the increment of the copy from time `j` to
`j + 1` is sampled from its conditional law using the uniform variable of index `j + 1`. The
filtration reveals the original past together with the uniform variables of index at most the
current time. Each original increment is then conditionally exchangeable with the sampled one,
and the comparison for exchangeable pairs applies twice.

The paths may be martingales on a cover with σ-finite initial level, and the ambient measure may
be infinite. The estimate is proved on each initially measurable set of finite measure and glued.
No separability of the space is required, and no terminal Lᵖ assumption is imposed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
* T. R. McConnell, *Decoupling and stochastic integration in UMD Banach spaces*,
  Probab. Math. Statist. 10 (1989), 283–295, Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0}

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- On a probability space, with tangency at every time, a predictable contraction of `g` is
bounded by `C ^ 2` times the terminal value of `f`. -/
private theorem eLpNorm_scalarTransform_le_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  have hfst : MeasurePreserving Prod.fst
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) μ := measurePreserving_fst
  obtain ⟨h, hh, h0, hxf, hxg⟩ := hf.exists_common_exchangeable_copy htan
  have hF := hf.comp_fst_sup (ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
    (Filtration.piLE (X := fun _ : ℕ ↦ I))
  have hG := hg.comp_fst_sup (ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
    (Filtration.piLE (X := fun _ : ℕ ↦ I))
  -- Compare the transform of `g` with the copy, and the copy with `f`.
  have h₁ := hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover hh hG n
    (fun j _ ↦ hxg j) (h0 ▸ hfst.quasiMeasurePreserving.ae_eq_comp hstart) hp hptop
    (fun j ↦ v j ∘ Prod.fst) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have h₂ := hC.real.eLpNorm_le_of_exchangeable_martingaleOnCover hF hh n (fun j _ ↦ hxf j)
      (.of_eq h0.symm) hp hptop
    rw [eLpNorm_comp_measurePreserving
      ((hf.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable hfst] at h₂
    have hT : scalarTransform (fun j ↦ v j ∘ Prod.fst) (fun j ↦ g j ∘ Prod.fst) n =
        scalarTransform v g n ∘ (Prod.fst : Ω × (ℕ → I) → Ω) :=
      funext (scalarTransform_comp_apply v g Prod.fst n)
    rw [hT, eLpNorm_comp_measurePreserving (aestronglyMeasurable_scalarTransform_of_coeff
      (fun j hj ↦ (hv j hj).mono (F.le _))
      (fun j _ ↦ ((hg.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable)) hfst] at h₁
    calc _ ≤ C * (C * eLpNorm (f n) p μ) := h₁.trans (by gcongr)
      _ = C ^ 2 * eLpNorm (f n) p μ := by ring
  · obtain ⟨w', hw', hvw⟩ := hv j hj
    exact ⟨w' ∘ Prod.fst, hw'.comp_measurable (Measurable.of_comap_le
      ((F.comap_apply measurable_fst (j - 1)).symm.le.trans
        ((le_sup_left : F.comap measurable_fst ≤ _) (j - 1)))),
      hfst.quasiMeasurePreserving.ae_eq_comp hvw⟩
  · exact (eLpNorm_comp_measurePreserving ((hv j hj).mono (F.le _)) hfst).trans_le (hB j hj)

/-- The comparison on an initially measurable set of finite measure, through the conditional
probability measure given that set. -/
private theorem eLpNorm_scalarTransform_restrict_le (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) {s : Set Ω} (hs : MeasurableSet[F 0] s)
    (hμs : μ s ≠ ∞) :
    eLpNorm (scalarTransform v g n) p (μ.restrict s) ≤
      C ^ 2 * eLpNorm (f n) p (μ.restrict s) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hsF (i : ℕ) : MeasurableSet[F i] s := F.mono i.zero_le _ hs
  have hctop : (μ s)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have := cond_isProbabilityMeasure_of_finite h0 hμs
  have hac : μ[|s] ≪ μ := cond_absolutelyContinuous
  have key := eLpNorm_scalarTransform_le_of_isProbabilityMeasure (μ := μ[|s]) hC
    ((hf.restrict hsF).smul_measure hctop) ((hg.restrict hsF).smul_measure hctop)
    (fun j ↦ ((htan j).restrict (F.le j) (hsF j)).smul_measure (μ s)⁻¹) (hac.ae_le hstart) hp
    hptop n v (fun j hj ↦ (hv j hj).mono_ac hac)
    (fun j hj ↦ (eLpNorm_top_mono_ac (v j) hac).trans (hB j hj))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [ProbabilityTheory.cond, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hptop, smul_eq_mul, smul_eq_mul,
    mul_left_comm] at key
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (ENNReal.inv_pos.2 hμs) hctop).ne'
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hctop)).1 key

/-- **Tangent martingales, predictable transforms.** Let `f` and `g` be martingales on a cover
with the same initial value whose increments are tangent through time `n`: each increment of `f`
has the same conditional law given the past as the corresponding increment of `g`. If `E` has
the UMD cube bound `C` at the exponent `1 ≤ p < ∞`, then every predictable scalar contraction of
`g` at time `n` has `Lᵖ` seminorm at most `C ^ 2` times that of `f n`. Real and complex
coefficients are allowed, including an initially measurable coefficient on the initial value.
Only the initial conditioning measure needs to be σ-finite. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htan : ∀ j < n, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  -- Stop both paths at time `n`; afterwards their increments vanish and are tangent.
  have htan' (j : ℕ) : CondIdentDistrib (F j) (fun ω ↦ f (min (j + 1) n) ω - f (min j n) ω)
      (fun ω ↦ g (min (j + 1) n) ω - g (min j n) ω) μ := by
    rcases lt_or_ge j n with hj | hj
    · simpa only [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] using htan j hj
    · simp only [min_eq_right hj, min_eq_right (hj.trans j.le_succ), sub_self]
      exact .refl aemeasurable_const
  have hT : scalarTransform v (fun j ↦ g (min j n)) n =ᵐ[μ] scalarTransform v g n :=
    scalarTransform_congr_ae v (fun j hj ↦ by rw [min_eq_left hj])
  rw [← eLpNorm_congr_ae hT, show f n = f (min n n) by rw [min_self]]
  -- Glue the estimates on a partition into initially measurable sets of finite measure.
  set A := disjointed (spanningSets (μ.trim (F.le 0)))
  have hA (k : ℕ) : MeasurableSet[F 0] (A k) :=
    MeasurableSet.disjointed (fun i ↦ measurableSet_spanningSets _ i) k
  have hμ : μ = Measure.sum fun k ↦ μ.restrict (A k) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) fun k ↦ F.le 0 _ (hA k),
      iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]
  rw [hμ]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun k ↦
    eLpNorm_scalarTransform_restrict_le hC (hf.min_const n) (hg.min_const n) htan'
      (by simpa only [Nat.zero_min] using hstart) hp hptop n v hv hB (hA k) ?_
  rw [← trim_measurableSet_eq (F.le 0) (hA k)]
  exact ((measure_mono (disjointed_subset _ k)).trans_lt
    (measure_spanningSets_lt_top _ k)).ne

/-- **Tangent martingales, terminal values.** Let `f` and `g` be martingales on a cover with the
same initial value whose increments have the same conditional laws given the past through time
`n`. If `E` has the UMD cube bound `C` at the exponent `1 ≤ p < ∞`, then
`‖g n‖ₚ ≤ C ^ 2 ‖f n‖ₚ`. Interchanging the paths gives the reverse bound. Only the initial
conditioning measure needs to be σ-finite, and neither terminal value is assumed to be in `Lᵖ`. -/
theorem CubeBound.eLpNorm_le_of_tangent_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htan : ∀ j < n, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C ^ 2 * eLpNorm (f n) p μ := by
  simpa only [scalarTransform_one] using
    hC.eLpNorm_scalarTransform_predictable_le_of_tangent_martingaleOnCover hf hg n htan
      hstart hp hptop (fun _ _ ↦ (1 : 𝕜)) (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by
        simpa only [eLpNorm_exponent_top aestronglyMeasurable_const] using
          eLpNormEssSup_le_of_ae_eNorm_bound (μ := μ) (f := fun _ : Ω ↦ (1 : 𝕜)) (C := 1)
            (by simp))

end TauCeti.UMD
