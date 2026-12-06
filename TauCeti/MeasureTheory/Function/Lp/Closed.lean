/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Closed sets of `Lᵖ` classes defined by pointwise relations

For a predicate `P` on the underlying space, the `Lᵖ` classes vanishing almost everywhere on the
set where `P` holds form a closed subset of `Lᵖ` (`TauCeti.isClosed_setOf_ae_imp_eq_zero`). For a
jointly continuous map `B`, the triples of classes `(f, g, h)` with `h = B (f, g)` almost
everywhere form a closed subset of `Lᵖ × L^q × L^r`
(`TauCeti.isClosed_setOf_ae_eq_apply_apply`). For every exponent `q` and every `C`, the `Lᵖ`
classes with `‖f‖_q ≤ C` form a closed subset of `Lᵖ` (`TauCeti.isClosed_setOf_eLpNorm_le`): the
`L^q` norm is lower semicontinuous for convergence in `Lᵖ`, by Fatou's lemma. All three rest on
the fact that convergence in `Lᵖ` implies almost everywhere convergence along a subsequence.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The `Lᵖ` classes vanishing almost everywhere on the set where `P` holds form a closed set:
convergence in `Lᵖ` gives almost everywhere convergence along a subsequence. -/
theorem isClosed_setOf_ae_imp_eq_zero {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {ν : Measure X} (p : ℝ≥0∞) [Fact (1 ≤ p)] (P : X → Prop) :
    IsClosed {f : Lp G p ν | ∀ᵐ y ∂ν, P y → f y = 0} := by
  refine IsSeqClosed.isClosed fun {f f₀} hf hlim ↦ ?_
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂ν, ∀ m, P y → f (ns m) y = 0 := ae_all_iff.2 fun m ↦ hf (ns m)
  filter_upwards [hae, hall] with y hy hm hP
  exact tendsto_nhds_unique hy (tendsto_const_nhds.congr fun m ↦ (hm m hP).symm)

/-- For a jointly continuous map `B : F₁ → F₂ → F₃`, the triples `(f, g, h)` of `Lᵖ`, `L^q` and
`L^r` classes with `h = B (f, g)` almost everywhere form a closed set. -/
theorem isClosed_setOf_ae_eq_apply_apply {X F₁ F₂ F₃ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] [NormedAddCommGroup F₃] {ν : Measure X}
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {B : F₁ → F₂ → F₃}
    (hB : Continuous (Function.uncurry B)) :
    IsClosed {x : Lp F₁ p ν × Lp F₂ q ν × Lp F₃ r ν |
      x.2.2 =ᵐ[ν] fun y ↦ B (x.1 y) (x.2.1 y)} := by
  refine IsSeqClosed.isClosed fun {x x₀} hx hlim ↦ ?_
  -- Almost everywhere convergence of the third components along a subsequence, then of the second
  -- and of the first components along further subsequences.
  obtain ⟨ns, hns, h₃⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_snd.comp continuous_snd).tendsto x₀).comp hlim)).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((((continuous_fst.comp continuous_snd).tendsto x₀).comp hlim).comp
      hns.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨ls, hls, h₁⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((((continuous_fst.tendsto x₀).comp hlim).comp hns.tendsto_atTop).comp
      hms.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hx, h₁, h₂, h₃] with y hy hy₁ hy₂ hy₃
  refine tendsto_nhds_unique ((hy₃.comp (hms.comp hls).tendsto_atTop)) ?_
  exact ((hB.tendsto _).comp (hy₁.prodMk_nhds (hy₂.comp hls.tendsto_atTop))).congr
    fun m ↦ (hy (ns (ms (ls m)))).symm

/-- For every exponent `q` and every `C`, the `Lᵖ` classes `f` with `‖f‖_q ≤ C` form a closed set.
The `L^q` norm is not continuous on `Lᵖ` when `q ≠ p`, but it is lower semicontinuous: convergence
in `Lᵖ` gives almost everywhere convergence along a subsequence, and Fatou's lemma applies. -/
theorem isClosed_setOf_eLpNorm_le {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ν : Measure X} (p q : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ≥0∞) :
    IsClosed {f : Lp G p ν | eLpNorm f q ν ≤ C} := by
  refine IsSeqClosed.isClosed fun {f f₀} hf hlim ↦ ?_
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun m ↦ hf (ns m))
    (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae

end TauCeti
