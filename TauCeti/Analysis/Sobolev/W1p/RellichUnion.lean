/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.Cover

/-!
# Rellich compactness on a union of two open sets

The Rellich property of an open set `Ω` is the compactness of the value map
`W^{1,p}(Ω) → Lᵖ(Ω)`. This file shows that it passes to unions: if it holds on the open sets `U`
and `V`, it holds on `U ∪ V` (`TauCeti.W1p.isCompactOperator_valueL_sup`). The two sets need not
be disjoint.

The value of `u ∈ W^{1,p}(U ∪ V)`, restricted to `U`, is the value of the restriction of `u` to
`U`, so the restriction to `Lᵖ(U)` of the value map of `U ∪ V` is the value map of `U` composed with
the bounded restriction `W^{1,p}(U ∪ V) → W^{1,p}(U)`, which is compact; likewise on `V`. Since
the norm of `Lᵖ(U ∪ V)` is controlled by the norms on `U` and on `V`, compactness into `Lᵖ(U ∪ V)`
follows (`MeasureTheory.Lp.isCompactOperator_of_restrictOfSubsetL_comp`).

For instance a finite union of bounded open intervals of the line, such as `(0, 1) ∪ (2, 3)`, has
the Rellich property, which the min–max theory of the mixed eigenvalues of the Laplacian needs.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Rellich compactness on a union of two open sets.** If the value maps
`W^{1,p}(U) → Lᵖ(U)` and `W^{1,p}(V) → Lᵖ(V)` are compact, so is the value map
`W^{1,p}(U ∪ V) → Lᵖ(U ∪ V)`. The sets need not be disjoint. -/
theorem W1p.isCompactOperator_valueL_sup
    (hU : IsCompactOperator (W1p.valueL : W1p mu U p →L[ℝ] Lp ℝ p (mu.restrict (U : Set E))))
    (hV : IsCompactOperator (W1p.valueL : W1p mu V p →L[ℝ] Lp ℝ p (mu.restrict (V : Set E)))) :
    IsCompactOperator
      (W1p.valueL : W1p mu (U ⊔ V) p →L[ℝ] Lp ℝ p (mu.restrict ((U ⊔ V : Opens E) : Set E))) := by
  -- On a piece `W` of `U ∪ V`, the restricted value is the value of the restriction.
  have hres {W : Opens E} (hW : W ≤ U ⊔ V) :
      Lp.restrictOfSubsetL (SetLike.coe_subset_coe.mpr hW) ∘ (W1p.valueL : W1p mu (U ⊔ V) p →L[ℝ]
          Lp ℝ p (mu.restrict ((U ⊔ V : Opens E) : Set E))) = W1p.valueL ∘ W1p.restrictL hW :=
    funext fun u => Lp.ext <| by
      filter_upwards [Lp.coeFn_restrictOfSubsetL (SetLike.coe_subset_coe.mpr hW) (W1p.valueL u),
        W1p.value_restrictL_ae hW u] with x h₁ h₂
      simp only [Function.comp_apply, W1p.valueL_apply] at h₁ ⊢
      rw [h₁, h₂]
  refine Lp.isCompactOperator_of_restrictOfSubsetL_comp
    (SetLike.coe_subset_coe.mpr le_sup_left) (SetLike.coe_subset_coe.mpr le_sup_right)
    (Opens.coe_sup U V).le ?_ ?_
  · rw [hres le_sup_left]
    exact hU.comp_clm (W1p.restrictL le_sup_left)
  · rw [hres le_sup_right]
    exact hV.comp_clm (W1p.restrictL le_sup_right)

end TauCeti
