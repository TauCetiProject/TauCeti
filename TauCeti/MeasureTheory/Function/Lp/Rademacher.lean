/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Embedding
public import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Rademacher sums in Bochner spaces

For `1 ≤ p < ∞`, the Rademacher `p`-th moment of a finite family `g` in `Lᵖ(μ; E)` can be computed
pointwise: by Fubini's identity `TauCeti.lintegral_ofReal_rademacherMoment_rpow`, its `p`-th power
is the integral of the `p`-th powers of the Rademacher `p`-th moments of the values `g i ω`.

A finite family `d i` of Bochner `Lᵖ` functions with norms bounded below by `θ > 0`
gives a linear embedding of the real finite supremum space into `Lᵖ` on the product
with an independent uniform sign cube. The map is represented by
`(ε, ω) ↦ ∑ i, ε i • (a i • d i ω)`. Its operator norm is the Rademacher moment of
the family in `Lᵖ`, and its inverse on its range has norm at most `θ⁻¹`.

These are the randomized embeddings used with bounded martingales whose jumps
have a uniform lower norm bound in the reflexivity argument for randomized
martingale inequalities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, proof of Theorem 4.3.3, pp. 306–307, and the authors' errata, p. 307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

section Pointwise

variable {ι α E : Type*} [Fintype ι] [DecidableEq ι] {m : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The `p`-th powers of the pointwise Rademacher `p`-th moments of a finite family in `Lᵖ(μ; E)`
form an almost everywhere measurable function. -/
theorem aemeasurable_ofReal_rademacherMoment_rpow (g : ι → Lp E p μ) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (rademacherMoment p.toReal fun i ↦ g i ω) ^ p.toReal)
      μ := by
  simp_rw [ofReal_rademacherMoment_rpow _ ENNReal.toReal_nonneg]
  fun_prop

/-- Fubini's identity for Rademacher moments in `Lᵖ`, `1 ≤ p < ∞`: the `p`-th power of the
Rademacher `p`-th moment of a finite family `g` in `Lᵖ(μ; E)` is the integral of the `p`-th powers
of the Rademacher `p`-th moments of the pointwise values `g i ω`. -/
theorem lintegral_ofReal_rademacherMoment_rpow (hp : p ≠ ∞) (g : ι → Lp E p μ) :
    ∫⁻ ω, ENNReal.ofReal (rademacherMoment p.toReal fun i ↦ g i ω) ^ p.toReal ∂μ =
      ENNReal.ofReal (rademacherMoment p.toReal g) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm := ofReal_rademacherMoment_toLp hp (fun i ↦ Lp.memLp (g i))
  simp only [Lp.toLp_coeFn] at hm
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
    (fun i ↦ Lp.aestronglyMeasurable (g i))] at hm
  have hsign (ω : α) :
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • g i ω) p (uniformOn Set.univ) =
        ENNReal.ofReal (rademacherMoment p.toReal fun i ↦ g i ω) := by
    simpa only [ENNReal.ofReal_toReal hp] using
      eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hq (fun i ↦ g i ω)
  simp_rw [hsign] at hm
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ENNReal.ofReal (rademacherMoment p.toReal fun i ↦ g i ω)) μ := by
    apply ENNReal.continuous_ofReal.comp_aestronglyMeasurable
    simp only [rademacherMoment_def, Finset.expect_eq_sum_div_card]
    fun_prop
  simpa only [eNorm_eq_self, ← hm] using
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hmeas

end Pointwise

variable {ι Ω E : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
  [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Randomizing a finite family of `Lᵖ` functions bounded below in norm embeds the
finite real supremum space into the product Bochner space. The exact operator norm
and inverse bound are retained by Fubini's isometry. The section formula holds for
almost every sign vector and almost every point of the original space. -/
theorem exists_rademacherEmbedding_Lp (hp : p ≠ ∞) (d : ι → Lp E p μ)
    {θ : ℝ≥0} (hθ : 0 < θ) (hd : ∀ i, (θ : ℝ) ≤ ‖d i‖) :
    ∃ T : PiLp ∞ (fun _ : ι ↦ ℝ) →L[ℝ]
        Lp E p ((uniformOn (Set.univ : Set (ι → ℤˣ))).prod μ),
      ‖T‖ = rademacherMoment p.toReal d ∧ AntilipschitzWith θ⁻¹ T ∧
      ∀ a, ∀ᵐ ε ∂uniformOn (Set.univ : Set (ι → ℤˣ)),
        (fun ω ↦ T a (ε, ω)) =ᵐ[μ] fun ω ↦ ∑ i, ε i • (a i • d i ω) := by
  let e := Lp.curryEquiv ℝ E (uniformOn (Set.univ : Set (ι → ℤˣ))) μ hp
  let S := rademacherSynthesis p d
  let T := e.symm.toLinearIsometry.toContinuousLinearMap.comp S
  have hTa (a) : T a = e.symm (S a) := by
    simp only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
  refine ⟨T, ?_, ?_, fun a ↦ ?_⟩
  · simpa only [T, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp] using norm_rademacherSynthesis hp d
  · simpa only [T, S, mul_one, ContinuousLinearMap.coe_comp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      using e.symm.isometry.antilipschitzWith.comp
        (antilipschitzWith_rademacherSynthesis hp d hθ hd)
  · filter_upwards [Lp.ae_ae_curryEquiv_symm_apply ℝ hp (S a),
      coeFn_rademacherSynthesis (p := p) d a] with ε hε hS
    rw [hS] at hε
    have hsum : ⇑(∑ i, ε i • (a i • d i)) =ᵐ[μ]
        fun ω ↦ ∑ i, ε i • (a i • d i ω) := by
      filter_upwards [Lp.coeFn_linearCombination
        ((Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm (fun i ↦ ((ε i : ℤ) : ℝ) * a i)) d] with ω hω
      simpa [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
        Fintype.linearCombination_apply,
        Finset.sum_apply, Pi.smul_apply, mul_smul, Int.cast_smul_eq_zsmul,
        Units.smul_def] using hω
    rw [hTa]
    filter_upwards [hε, hsum] with ω hω hsum
    rw [← hω]
    exact hsum

end TauCeti
