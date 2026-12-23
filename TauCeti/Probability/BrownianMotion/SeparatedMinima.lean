/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Algebra.Order.Group.CompleteLattice
import TauCeti.Algebra.Order.Sub.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Independence.Basic
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Minima of Brownian motion over separated intervals

Let `B` be a real Brownian motion and let `p ≤ q ≤ r < s`. Almost surely the minimum of `B`
over `[p, q]` differs from its minimum over `[r, s]`
(`ProbabilityTheory.IsBrownianReal.ae_iInf_Icc_ne`). This is what makes the time of the minimum of
Brownian motion over a fixed compact interval almost surely unique, and likewise for processes whose
law is absolutely continuous with respect to it: two minimum times would be separated by rational
times, and the minima over two separated intervals would agree.

By the Markov property at time `r`, the minimum over `[r, s]` is `B r` plus the minimum over
`[0, s - r]` of a Brownian motion independent of the path up to time `r`. By the reflection
principle the law of the latter minimum has no atoms, so it almost surely avoids the difference of
the minimum over `[p, q]` and `B r`, which depends only on the path up to time `r`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 2.11.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B W : ℝ≥0 → Ω → ℝ}

/-- `ae_iInf_Icc_ne` for a process whose paths are all continuous. -/
private theorem ae_iInf_Icc_ne_of_continuous (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, StronglyMeasurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) {p q r s : ℝ≥0}
    (hqr : q ≤ r) (hrs : r < s) :
    ∀ᵐ ω ∂P, ⨅ u : Icc p q, W u ω ≠ ⨅ u : Icc r s, W u ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have (a : ℝ≥0) : CompactSpace (Iic a) :=
    isCompact_iff_compactSpace.mp (Icc_bot (a := a) ▸ isCompact_Icc)
  -- The increments after `r` and the path up to `r`, as independent random continuous paths.
  let F (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t ↦ W (r + t) ω - W r ω, by have := hWc ω; fun_prop⟩
  let G (ω : Ω) : C(Iic r, ℝ) := ⟨fun t ↦ W t ω, by have := hWc ω; fun_prop⟩
  have hF_coe : DFunLike.coe ∘ F = fun ω t ↦ W (r + t) ω - W r ω := by ext; simp [F]
  have hG_coe : DFunLike.coe ∘ G = fun ω (t : Iic r) ↦ W t ω := by ext; simp [G]
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t ↦ by
    simpa [F, Pi.sub_def] using ((hWm (r + t)).sub (hWm r)).measurable
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.2 fun t ↦ by
    simpa [G] using (hWm t).measurable
  have hFG : IndepFun G F P := by
    rw [IndepFun_iff_Indep, ContinuousMap.measurableSpace_eq_comap_coe,
      ContinuousMap.measurableSpace_eq_comap_coe, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp, hG_coe, hF_coe]
    exact (IndepFun_iff_Indep _ _ _).1 (hW.indepFun_shift r).symm
  -- The minima over `[p, q]` and `[r, s]`, both relative to `W r`, are functions of these paths.
  let g (x : C(Iic r, ℝ)) : ℝ := sInf (x '' (Subtype.val ⁻¹' Icc p q)) - x ⟨r, le_rfl⟩
  let f (x : C(ℝ≥0, ℝ)) : ℝ := ⨅ u : Iic (s - r), x u
  have hK : IsCompact (Subtype.val ⁻¹' Icc p q : Set (Iic r)) :=
    (isClosed_Icc.preimage continuous_subtypeVal).isCompact
  have hg : Measurable g :=
    ((hK.continuous_sInf continuous_eval).sub (continuous_eval_const _)).measurable
  have hf : Measurable f := (Continuous.iInf_apply_of_compactSpace
    (f := fun (x : C(ℝ≥0, ℝ)) (u : Iic (s - r)) ↦ x u) (by fun_prop)).measurable
  -- The law of the minimum of the increments has no atoms.
  have hFW : IsBrownianReal (fun t ω ↦ F ω t) P :=
    ⟨by simpa [F] using hW.shift r, .of_forall fun ω ↦ (F ω).continuous⟩
  have : NullSingletonClass (P.map (f ∘ F)) :=
    hFW.nullSingletonClass_map_iInf_Iic (tsub_pos_of_lt hrs).ne'
  filter_upwards [(hFG.comp hg hf).ae_ne (hg.comp hG).aemeasurable (hf.comp hF).aemeasurable]
    with ω hω h
  have himage : G ω '' (Subtype.val ⁻¹' Icc p q) = (W · ω) '' Icc p q := by
    have hGW : ⇑(G ω) = (W · ω) ∘ Subtype.val := by ext; simp [G]
    rw [hGW, image_comp, Subtype.image_preimage_coe,
      inter_eq_right.2 (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hqr))]
  have hinc : f (F ω) = (⨅ u : Icc r s, W u ω) - W r ω := by
    have := hWc ω
    rw [TauCeti.iInf_Icc_eq_iInf_Iic_add (W · ω) hrs.le,
      ciInf_sub (isCompact_range (by fun_prop)).bddBelow]
    simp [f, F]
  refine hω ?_
  rw [Function.comp_apply, Function.comp_apply, hinc, ← h, ← sInf_image' (f := (W · ω)), ← himage]
  simp [g, G]

/-- For `q ≤ r < s`, the minima of a Brownian motion over the intervals `[p, q]` and `[r, s]` are
almost surely different. For `q < p` the first interval is empty and its infimum is `0` by
convention; the statement still holds. -/
theorem ae_iInf_Icc_ne (hB : IsBrownianReal B P) {p q r s : ℝ≥0} (hqr : q ≤ r) (hrs : r < s) :
    ∀ᵐ ω ∂P, ⨅ u : Icc p q, B u ω ≠ ⨅ u : Icc r s, B u ω := by
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  filter_upwards [ae_iInf_Icc_ne_of_continuous hW.toIsPreBrownianReal hWm hWc (p := p) hqr hrs, hWB]
    with ω hω h
  simpa only [h] using hω

end ProbabilityTheory.IsBrownianReal
