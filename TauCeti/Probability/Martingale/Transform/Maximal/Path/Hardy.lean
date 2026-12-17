/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Path
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Hardy bounds for transformed paths

A uniform maximal transform bound on finite martingale tests, measured by the maximal input,
passes to every existing transformed path with the same constant. This includes the strong
Hardy endpoint `H¹ → L¹` on infinite measure spaces.

The finite cutoffs retain the backward value. Their maximal inputs are bounded by the original
maximal input plus the error at the lower endpoint. Twice the original maximal input dominates that
error. Dominated convergence and `TauCeti.IsTransformPath.eLpNorm_iSup_le_liminf` then preserve
the finite-test constant.

Existence of a transformed path is a separate hypothesis; no forward limit of the input is
needed for this passage.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a, pp. 223–226.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y 𝕜 : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
  {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {t : Ω → Y} {c : Ω → E} {p : ℝ≥0∞}

private theorem truncated_transform_hardy_bound (hf : MartingaleOnCover f ℱ μ)
    (hp : 1 ≤ p) (hfp : ∀ j, MemLp (f j) p μ)
    (hc : StronglyMeasurable[⨅ j, ℱ j] c) (hcp : MemLp c p μ) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a F j ω‖ₑ) p μ ≤
        K * eLpNorm (runningMax F b) p μ) {a b : ℤ} (hab : a ≤ b) :
    eLpNorm (fun ω ↦ ⨆ j ≤ b,
      ‖z ω (c ω) + ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)‖ₑ) p μ ≤
        K * (eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ + eLpNorm (c - f a) p μ) := by
  let W : ℤ → Ω → E := fun j ↦ c + (f (min j b) - f (min j a))
  have hW : MartingaleOnCover W ℱ μ :=
    hf.add_sub_min hab hc fun j ↦ hcp.sigmaIntegrable (ℱ.le j) hp
  have htest := hK hab hW
    (fun j hj ↦ (add_sub_min_eq_of_le hab hj).trans (add_sub_min_eq_of_le hab le_rfl).symm)
    (fun j hj ↦ (add_sub_min_eq_of_ge hab hj).trans (add_sub_min_eq_of_ge hab le_rfl).symm)
    (by simpa only [W, min_self, min_eq_right hab] using hcp.add ((hfp b).sub (hfp a)))
  have hmax : runningMax W b ≤ fun ω ↦ (⨆ j, ‖f j ω‖ₑ) + ‖c ω - f a ω‖ₑ := by
    intro ω
    refine runningMax_le_iff.2 fun j hj ↦ ?_
    have heq : W j ω = f (max j a) ω + (c ω - f a ω) := by
      rcases le_total j a with hja | haj
      · simp only [W, min_eq_left (hja.trans hab), min_eq_left hja, max_eq_right hja,
          Pi.add_apply, Pi.sub_apply]
        abel
      · simp only [W, min_eq_left hj, min_eq_right haj, max_eq_left haj,
          Pi.add_apply, Pi.sub_apply]
        abel
    rw [heq]
    exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun j ↦ ‖f j ω‖ₑ) _) le_rfl)
  have hWm : AEStronglyMeasurable (runningMax W b) μ :=
    ((measurable_runningMax hW.stronglyAdapted b).mono
    (ℱ.le b) le_rfl).aestronglyMeasurable
  have hnorm := (eLpNorm_mono_eNorm hWm
    (fun ω ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hmax ω)).trans
    (eLpNorm_add_le (μ := μ)
      (f := fun ω ↦ ⨆ j, ‖f j ω‖ₑ) (g := fun ω ↦ ‖c ω - f a ω‖ₑ) hp)
  have hdiff := eLpNorm_eNorm (p := p) (c - f a) (hcp.sub (hfp a)).aestronglyMeasurable
  simp only [Pi.sub_apply] at hdiff
  rw [hdiff] at hnorm
  have heq : (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a W j ω‖ₑ) =
      fun ω ↦ ⨆ j ≤ b,
        ‖z ω (c ω) + ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)‖ₑ := by
    funext ω
    exact iSup_congr fun j ↦ iSup_congr fun hj ↦ congrArg (‖·‖ₑ)
      (martingaleTransform_add_sub_min z v c hab hj ω)
  rw [← heq]
  exact htest.trans (mul_le_mul_right hnorm (K : ℝ≥0∞))

/-- **Finite-test Hardy bounds pass to transformed paths.** Let `1 ≤ p < ∞`. If every finite
martingale test satisfies a maximal transform bound with constant `K` times its maximal input
norm, then every existing transformed path of a martingale on a cover with maximal input in
`Lᵖ` satisfies the same bound. In particular this includes `H¹ → L¹`, without global finiteness
of the measure, a generating filtration, or an assumed forward limit of the input. -/
theorem IsTransformPath.eLpNorm_iSup_le_of_finiteTest_hardy_bound
    (h : IsTransformPath μ z v f g t) (hf : MartingaleOnCover f ℱ μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hM : MemLp (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃F : ℤ → Ω → E⦄, MartingaleOnCover F ℱ μ →
      (∀ j ≤ a, F j = F a) → (∀ j, b ≤ j → F j = F b) → MemLp (F b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a F j ω‖ₑ) p μ ≤
        K * eLpNorm (runningMax F b) p μ) :
    eLpNorm (fun ω ↦ ⨆ j, ‖g j ω‖ₑ) p μ ≤
      K * eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ := by
  -- The backward value supplied by the path has a canonical tail-measurable version.
  let c : Ω → E := fun ω ↦ limUnder atBot (f · ω)
  have hcm := hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot
  have hca : AEStronglyMeasurable c μ :=
    (hcm.mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable
  have hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)) := by
    filter_upwards [h.ae_tendsto] with ω ⟨c', hc', _⟩
    simpa only [c, hc'.limUnder_eq] using hc'
  have hcM : ∀ᵐ ω ∂μ, ‖c ω‖ₑ ≤ ⨆ j, ‖f j ω‖ₑ := hc.mono fun ω hω ↦
    le_of_tendsto' (continuous_eNorm.tendsto _ |>.comp hω) fun j ↦ le_iSup (fun j ↦ ‖f j ω‖ₑ) j
  have hcp : MemLp c p μ := hM.mono'_eNorm hca hcM
  have hfp (j : ℤ) : MemLp (f j) p μ := hM.mono'_eNorm
    ((hf.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable (.of_forall fun ω ↦ by
      simpa using le_iSup (fun j ↦ ‖f j ω‖ₑ) j)
  -- The Hardy hypothesis gives dominated convergence even at exponent one.
  have herr := tendsto_eLpNorm_sub_of_ae_tendsto hp_top
    (.of_forall fun j ↦ (hfp j).aestronglyMeasurable) hM (C := 2)
    (.of_forall fun j ↦ hcM.mono fun ω hω ↦ (eNorm_sub_le (a := f j ω) (b := c ω)).trans
      (by simpa only [ENNReal.coe_ofNat, two_mul, eNorm_eq_self] using
        add_le_add (le_iSup (fun j ↦ ‖f j ω‖ₑ) j) hω)) hc
  let M (n : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ j ≤ (n : ℤ),
    ‖z ω (c ω) + ∑ k ∈ Ioc (-(n : ℤ)) j, v k ω (f k ω - f (k - 1) ω)‖ₑ
  have hbound (n : ℕ) := truncated_transform_hardy_bound hf hp hfp hcm hcp hK
    (by omega : -(n : ℤ) ≤ n)
  have hMm (n : ℕ) : AEMeasurable (M n) μ :=
    (aestronglyMeasurable_of_eLpNorm_ne_top ((hbound n).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
        ⟨hM.eLpNorm_lt_top, (hcp.sub (hfp _)).eLpNorm_lt_top⟩))).ne).aemeasurable
  -- Fatou transfers the cutoff estimates; the endpoint error costs nothing in the limit.
  refine (h.eLpNorm_iSup_le_liminf hc hMm).trans ?_
  have hupper := liminf_le_liminf (f := atTop) (.of_forall hbound)
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have herr' : Tendsto (fun n : ℕ ↦ eLpNorm (c - f (-(n : ℤ))) p μ) atTop (𝓝 0) := by
    exact (herr.comp hneg).congr fun n ↦ eLpNorm_sub_comm (f (-(n : ℤ))) c p μ
  exact hupper.trans_eq ((ENNReal.Tendsto.const_mul
    (herr'.const_add (eLpNorm (fun ω ↦ ⨆ j, ‖f j ω‖ₑ) p μ))
    (Or.inr ENNReal.coe_ne_top)).liminf_eq.trans (by simp))

end TauCeti
