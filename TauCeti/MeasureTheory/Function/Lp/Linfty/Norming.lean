/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

/-!
# Norming subspaces at the support-restricted infinity endpoint

On an arbitrary measure space, a norming linear subspace `Y` of the continuous dual of `X`
gives norming integral pairings between `L∞_σ(μ; X)` and `L¹(μ; Y)`, and between `L¹(μ; X)`
and the `Y`-valued part of `L∞_σ(μ; X⋆)`. No closedness of `Y` or completeness of `X` is
required. The support restriction is essential for the infinity space on general measures.

The seminorm criterion also applies to a.e. finitely strongly measurable functions not yet
known to be essentially bounded. Thus boundedness of the pairings proves membership in `L∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Proposition 1.3.1 and Corollary 1.3.2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 X : Type*} [MeasurableSpace α] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure α}
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

/-- On an arbitrary measure space, integrable simple tests from a norming dual subspace
control the essential supremum of an a.e. finitely strongly measurable function. -/
theorem AEFinStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_apply_le
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖) {f : α → X}
    (hf : AEFinStronglyMeasurable f μ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc α (StrongDual 𝕜 X), (∀ x, g x ∈ Y) → Integrable g μ →
      ‖∫ x, g x (f x) ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm f ∞ μ ≤ C := by
  obtain ⟨s, hs, hzero, hσ⟩ := hf.exists_set_sigmaFinite
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero
    (ae_restrict_iff' hs.compl |>.1 hzero)]
  refine hf.aestronglyMeasurable.restrict.eLpNorm_top_le_of_forall_enorm_integral_apply_le
    hY fun g hgY hg ↦ ?_
  have hgint : Integrable (g.restrict s) μ := by
    rw [g.coe_restrict hs]
    exact (integrable_indicator_iff hs).2 hg
  have hgsub : ∀ x, g.restrict s x ∈ Y := by
    intro x
    rw [g.restrict_apply hs]
    by_cases hx : x ∈ s <;> simp [hx, hgY x]
  have hpair : ∫ x, g.restrict s x (f x) ∂μ = ∫ x in s, g x (f x) ∂μ := by
    rw [← integral_indicator hs]
    congr 1 with x
    rw [g.restrict_apply hs]
    by_cases hx : x ∈ s <;> simp [hx]
  have hb := hC _ hgsub hgint
  rw [hpair] at hb
  rw [g.coe_restrict hs,
    eLpNorm_indicator_eq_eLpNorm_restrict (f := (g : α → StrongDual 𝕜 X))
      hs.nullMeasurableSet] at hb
  exact hb

end MeasureTheory

namespace TauCeti

variable {α 𝕜 X : Type*} [MeasurableSpace α] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ : Measure α}
  {Y : Submodule 𝕜 (StrongDual 𝕜 X)}

private theorem toLp_mem_lp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : α → StrongDual 𝕜 X} (hg : MemLp g q μ) (hgY : ∀ x, g x ∈ Y) :
    hg.toLp g ∈ Y.lp q μ :=
  (Y.mem_lp_iff _).2 (hg.coeFn_toLp.mono fun x hx ↦ hx ▸ hgY x)

private theorem enorm_integral_apply_le_of_pairing_bound {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (f : Lp X p μ) {g : α → StrongDual 𝕜 X} (hg : MemLp g q μ) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ‖bochnerDualMap 𝕜 X μ p q (hg.toLp g) f‖ ≤ C * ‖hg.toLp g‖) :
    ‖∫ x, g x (f x) ∂μ‖ₑ ≤ ENNReal.ofReal C * eLpNorm g q μ := by
  rw [bochnerDualMap_apply_of_ae_eq hg.coeFn_toLp .rfl] at hbound
  simpa only [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_toLp] using
    ENNReal.ofReal_le_ofReal hbound

/-- The `Y`-valued `L¹` classes norm `L∞_σ(μ; X)` whenever `Y` norms `X`, for any measure. -/
theorem norm_le_of_submodule_dual_pairing_bound_linftySigma
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (f : linftySigma 𝕜 X μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : Y.lp 1 μ,
      ‖bochnerDualMap 𝕜 X μ ∞ 1 g (f : Lp X ∞ μ)‖ ≤ C * ‖g‖) : ‖f‖ ≤ C := by
  have hle := (mem_linftySigma_iff.1 f.property)
    |>.eLpNorm_top_le_of_forall_enorm_integral_apply_le hY (C := ENNReal.ofReal C)
      (fun g hgY hg ↦ ?_)
  · rw [← Submodule.norm_coe, Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hC hle
  have hgm := memLp_one_iff_integrable.2 hg
  exact enorm_integral_apply_le_of_pairing_bound _ hgm hC
    (hbound ⟨hgm.toLp g, toLp_mem_lp hgm hgY⟩)

/-- The support-restricted, `Y`-valued infinity classes norm `L¹(μ; X)` whenever `Y` norms `X`.
This holds for arbitrary measures, with no separability or closedness assumption on `Y`. -/
theorem norm_le_of_linftySigma_submodule_pairing_bound
    (hY : ∀ x : X, ∀ r < ‖x‖, ∃ y ∈ Y, ‖y‖ ≤ 1 ∧ r < ‖y x‖)
    (f : Lp X 1 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : ↥(Y.lp ∞ μ ⊓ linftySigma 𝕜 (StrongDual 𝕜 X) μ),
      ‖bochnerDualMap 𝕜 X μ 1 ∞ g f‖ ≤ C * ‖g‖) : ‖f‖ ≤ C := by
  have hle := (Lp.memLp f).eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top
    hY (q' := ∞) ENNReal.one_ne_top (C := ENNReal.ofReal C) (fun g hgY hg ↦ ?_)
  · rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal hC hle
  let gLp := (g.memLp_top μ).toLp g
  have hmemσ : gLp ∈ linftySigma 𝕜 (StrongDual 𝕜 X) μ :=
    (mem_linftySigma_iff_of_ae_eq (g.memLp_top μ).coeFn_toLp).2
      ((memLp_one_iff_integrable.2 hg).aefinStronglyMeasurable one_ne_zero ENNReal.one_ne_top)
  exact enorm_integral_apply_le_of_pairing_bound _ (g.memLp_top μ) hC
    (hbound ⟨gLp, toLp_mem_lp (g.memLp_top μ) hgY, hmemσ⟩)

end TauCeti
