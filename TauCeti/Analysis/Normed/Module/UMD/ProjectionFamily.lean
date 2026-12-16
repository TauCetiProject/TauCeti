/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Decomposition
public import TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale

/-!
# The unconditional projection decomposition of a UMD martingale

A UMD cube bound makes the conditional difference projections an unconditional decomposition
of terminal-measurable Bochner Lᵖ. The initial expectation is included as component zero.
Every bounded scalar multiplier is consequently an operator on this subspace, and the
norm of the bilinear multiplier map is at most the original cube bound. The measure can be
infinite provided it is sigma-finite on the levels of the filtration.

The subspace is represented by the closed span of the projection ranges; its identification
with terminal-measurable functions is
`MeasureTheory.Filtration.conditionalDifferenceProjectionFamily_closedSpan`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.1–4.2, pp. 273–290.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω 𝕜 E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Filtration ℕ m} [SigmaFiniteFiltration μ F] {C : ℝ≥0}

private theorem CubeBound.norm_sum_range_conditionalDifference_le
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞) (f : Lp E p μ)
    (a : ℕ → 𝕜) (ha : ∀ j, ‖a j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range (n + 1), a j •
      (F.conditionalDifferenceProjectionFamily 𝕜 E p μ).component j f‖ ≤ C * ‖f‖ := by
  let h (n : ℕ) := isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) (F.le n) f
  let g (n : ℕ) := (h n).aestronglyMeasurable.mk (relativeCondExpLpCLM 𝕜 p (F.le n) f)
  have heq (n : ℕ) : relativeCondExpLpCLM 𝕜 p (F.le n) f =ᵐ[μ] g n :=
    (h n).aestronglyMeasurable.ae_eq_mk
  have hg : MartingaleOnCover g F μ := by
    refine ⟨fun n ↦ (h n).aestronglyMeasurable.stronglyMeasurable_mk, ?_, ?_⟩
    · intro i j hij
      exact ((h j).sigmaIntegrable_of_le (F.mono hij)
        ((Lp.memLp f).sigmaIntegrable (F.le i) Fact.out)).congr (heq j)
    · intro i j hij
      exact (((h j).isRelativeCondExp_of_le (h i) (F.mono hij)
        ((Lp.memLp f).sigmaIntegrable (F.le i) Fact.out)).congr_left (heq j)).congr_right (heq i)
  have ht := hC.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover hg Fact.out hp
    (fun j _ ↦ a j) (fun _ _ ↦ aestronglyMeasurable_const)
    (fun j _ ↦ by
      rw [eLpNorm_exponent_top aestronglyMeasurable_const]
      exact (eLpNormEssSup_le_of_ae_bound (μ := μ) (.of_forall fun _ ↦ ha j)).trans_eq
        ENNReal.ofReal_one) (n := n)
  rw [← eLpNorm_congr_ae (F.conditionalDifferenceProjectionFamily_sum_range_ae_eq_scalarTransform
    𝕜 E p μ f heq a n), ← eLpNorm_congr_ae (heq n)] at ht
  have hb := ht.trans (mul_le_mul' le_rfl
    ((isRelativeCondExp_relativeCondExpLpCLM (𝕜 := 𝕜) (F.le n) f).eLpNorm_le Fact.out))
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

/-- Every finite contractive multiplier of the conditional difference projections has the
UMD cube bound, including the initial expectation. Only selected coefficients are constrained. -/
theorem CubeBound.norm_sum_conditionalDifferenceProjectionFamily_le
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞) (s : Finset ℕ) (f : Lp E p μ)
    (a : ℕ → 𝕜) (ha : ∀ j ∈ s, ‖a j‖ ≤ 1) :
    ‖∑ j ∈ s, a j • (F.conditionalDifferenceProjectionFamily 𝕜 E p μ).component j f‖ ≤
      C * ‖f‖ := by
  classical
  let b (j : ℕ) := if j ∈ s then a j else 0
  have hb (j : ℕ) : ‖b j‖ ≤ 1 := by
    by_cases hj : j ∈ s <;> simp [b, hj, ha j]
  have h := hC.norm_sum_range_conditionalDifference_le (F := F) hp f b hb (s.sup id)
  have heq : ∑ j ∈ Finset.range (s.sup id + 1), b j •
      (F.conditionalDifferenceProjectionFamily 𝕜 E p μ).component j f =
        ∑ j ∈ s, a j • (F.conditionalDifferenceProjectionFamily 𝕜 E p μ).component j f := by
    rw [← Finset.sum_subset (s₁ := s) (s₂ := Finset.range (s.sup id + 1))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
      (fun j _ hj ↦ by simp [b, hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [b, hj]
  rwa [heq] at h

/-- A UMD cube bound gives an unconditional conditional-difference decomposition on the
closed span, which is exactly terminal-measurable Lᵖ at finite exponents. -/
theorem CubeBound.conditionalDifferenceProjectionFamily_unconditional
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞) :
    (F.conditionalDifferenceProjectionFamily 𝕜 E p μ).onClosedSpan.Unconditional := by
  apply ProjectionFamily.onClosedSpan_unconditional_of_bound (C := C)
  intro s
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro f
  simpa only [ProjectionFamily.partialSum_apply, one_smul] using
    hC.norm_sum_conditionalDifferenceProjectionFamily_le (F := F) hp s f (fun _ ↦ 1) (by simp)

/-- On terminal-measurable Lᵖ, the bilinear map sending bounded scalar coefficients to
their conditional-difference multiplier has norm at most the original UMD cube bound. -/
theorem CubeBound.norm_conditionalDifferenceProjectionFamily_multiplier_le
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞) :
    ‖(hC.conditionalDifferenceProjectionFamily_unconditional
      (F := F) (μ := μ) hp).multiplier‖ ≤ C := by
  let D := F.conditionalDifferenceProjectionFamily 𝕜 E p μ
  apply D.norm_multiplier_onClosedSpan_le_iff_phase_bound
    (hC.conditionalDifferenceProjectionFamily_unconditional (μ := μ) hp) |>.mpr
  intro s f a ha
  have h := hC.norm_sum_conditionalDifferenceProjectionFamily_le (F := F) hp s
    (D.partialSum s f) a (fun j _ ↦ (ha j).le)
  rw [← D.sum_smul_component_partialSum s a f]
  exact h

end TauCeti.UMD
