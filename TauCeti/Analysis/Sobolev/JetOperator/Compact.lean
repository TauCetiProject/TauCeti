/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness of first-order operators from compact cut-offs

Let `G` be an essentially bounded coefficient field and let `S` be a space of jets, a subspace of
`Lᵖ(μ)`, such as the jets of a Sobolev space. Suppose that for every `ε > 0` the field can be cut
off to a measurable set `s`, so that the operator of `s.indicator G` restricted to `S` is compact,
while `‖G z‖ ≤ ε` off `s`. Then the operator of `G` restricted to `S` is compact
(`TauCeti.isCompactOperator_jetOperator_comp_subtypeL_of_indicator`): it is within `ε` of the
compact operator of the cut-off field, and compact operators are closed in the operator norm.

This is the common step behind the compactness of zeroth-order operators whose coefficients vanish
at infinity, where the cut-off operators are compact by Rellich's theorem: on the cylinder
(`TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`) and on an
open set with a conformal weight
(`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`).

## Main results

* `TauCeti.isCompactOperator_jetOperator_comp_subtypeL_of_indicator`: a first-order operator is
  compact on a space of jets if it is approximated by compact operators of cut-offs of its field.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **First-order operators approximated by compact cut-offs are compact.** Let `G` be an
essentially bounded coefficient field and `S` a space of jets in `Lᵖ(μ)`. If for every `ε > 0`
there is a measurable set `s` such that the operator of `s.indicator G` restricted to `S` is
compact and `‖G z‖ ≤ ε` almost everywhere off `s`, then the operator of `G` restricted to `S`,
`(jetOperator p μ G).comp S.subtypeL`, is compact. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_indicator [CompleteSpace W]
    {μ : Measure (ℝ × ℝ)} {S : Submodule ℝ (Lp (V × V × V) p μ)}
    {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ μ)
    (h : ∀ ε > 0, ∃ s, MeasurableSet s ∧
      IsCompactOperator ((jetOperator p μ (s.indicator G)).comp S.subtypeL) ∧
      ∀ᵐ z ∂μ, z ∉ s → ‖G z‖ ≤ ε) :
    IsCompactOperator ((jetOperator p μ G).comp S.subtypeL) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨s, hs, hcomp, hsmall⟩ := h (ε / 2) (half_pos hε)
  refine ⟨_, hcomp, ?_⟩
  have hGn : MemLp (s.indicator G) ∞ μ := hG.indicator hs.nullMeasurableSet
  have hGf : MemLp (sᶜ.indicator G) ∞ μ := hG.indicator hs.compl.nullMeasurableSet
  -- The difference is the operator of the part of `G` off `s`.
  have hsplit : jetOperator p μ G - jetOperator p μ (s.indicator G) =
      jetOperator p μ (sᶜ.indicator G) := by
    rw [sub_eq_iff_eq_add', ← jetOperator_add hGn hGf, indicator_self_add_compl]
  -- Off `s` the field is at most `ε / 2`, and on `s` its cut-off part vanishes.
  have hbound : ∀ᵐ z ∂μ, ‖sᶜ.indicator G z‖ ≤ ε / 2 := by
    filter_upwards [hsmall] with z hz
    by_cases hzs : z ∈ s
    · rw [indicator_of_notMem (notMem_compl_iff.2 hzs), norm_zero]
      exact (half_pos hε).le
    · rw [indicator_of_mem (mem_compl hzs)]
      exact hz hzs
  rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp, hsplit]
  exact (ContinuousLinearMap.opNorm_le_bound ((jetOperator p μ (sᶜ.indicator G)).comp S.subtypeL)
    (half_pos hε).le fun x ↦ norm_jetOperator_apply_le hGf hbound (x : Lp (V × V × V) p μ)).trans_lt
    (half_lt_self hε)

end TauCeti
