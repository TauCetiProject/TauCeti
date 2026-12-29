/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Compatibility of chart secants on a common subcomplex
-/

section

public section

noncomputable section

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)

namespace AbstractSimplicialComplex

variable {α β γ E : Type*} [DecidableEq β] [DecidableEq γ]
  [AddCommGroup E] [Module ℝ E]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}
  {L : AbstractSimplicialComplex γ}

/-- Secant interpolation commutes with pullback along a simplicial map. -/
theorem secantMap_realizationMap
    (i : SimplicialMap B.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (f : Realization K → E) (z : Realization B) :
    K.secantMap f (i.realizationMap z) = B.secantMap (f ∘ i.realizationMap) z := by
  calc
    _ = K.linearExtension (fun v => f (vertex K v)) (i.realizationMap z) := by
      simp only [secantMap_apply, linearExtension_apply, Finsupp.linearCombination_apply]
    _ = B.linearExtension (fun v => f (i.realizationMap (vertex B v))) z := by
      rw [linearExtension_realizationMap]
      simp only [SimplicialMap.realizationMap_vertex, Function.comp_def]
    _ = _ := by
      simp only [secantMap_apply, linearExtension_apply, Finsupp.linearCombination_apply,
        Function.comp_apply]

/-- Two maps agreeing on a common complex still agree there after secant interpolation by
the same cutoff on their common image. The proof uses only the vertex values on the common
complex. The maps on the two total complexes may be different away from it. -/
theorem eq_lineMap_secantMap_of_eq_comp_realizationMap
    (i : SimplicialMap B.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (j : SimplicialMap B.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {f : Realization K → E} {g : Realization L → E}
    (h : ∀ z : Realization B, f (i.realizationMap z) = g (j.realizationMap z))
    (cutoff : E → ℝ) (z : Realization B) :
    AffineMap.lineMap (f (i.realizationMap z)) (K.secantMap f (i.realizationMap z))
        (cutoff (f (i.realizationMap z))) =
      AffineMap.lineMap (g (j.realizationMap z)) (L.secantMap g (j.realizationMap z))
        (cutoff (g (j.realizationMap z))) := by
  have hs : K.secantMap f (i.realizationMap z) = L.secantMap g (j.realizationMap z) := by
    rw [secantMap_realizationMap, secantMap_realizationMap]
    exact congrArg (fun F => B.secantMap F z) (funext h)
  rw [hs, h z]

/-- Two chart perturbations that use the same chart, cutoff and gluing region preserve pointwise
agreement along a common complex. The values outside the gluing region are the original maps. -/
theorem eq_piecewise_chart_secant_of_eq_comp_realizationMap {M : Type*}
    (i : SimplicialMap B.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (j : SimplicialMap B.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {f : Realization K → M} {g : Realization L → M}
    (h : ∀ z : Realization B, f (i.realizationMap z) = g (j.realizationMap z))
    (chart : M → E) (invChart : E → M) (cutoff : E → ℝ) (U : Set M) (z : Realization B) :
    letI : DecidablePred (· ∈ f ⁻¹' U) := fun _ => Classical.propDecidable _
    letI : DecidablePred (· ∈ g ⁻¹' U) := fun _ => Classical.propDecidable _
    (f ⁻¹' U).piecewise (fun x => invChart (AffineMap.lineMap (chart (f x))
        (K.secantMap (chart ∘ f) x) (cutoff (chart (f x))))) f (i.realizationMap z) =
      (g ⁻¹' U).piecewise (fun x => invChart (AffineMap.lineMap (chart (g x))
        (L.secantMap (chart ∘ g) x) (cutoff (chart (g x))))) g (j.realizationMap z) := by
  classical
  by_cases hz : f (i.realizationMap z) ∈ U
  · have hz' := h z ▸ hz
    rw [Set.piecewise_eq_of_mem _ _ _ (show i.realizationMap z ∈ f ⁻¹' U from hz),
      Set.piecewise_eq_of_mem _ _ _ (show j.realizationMap z ∈ g ⁻¹' U from hz')]
    exact congrArg invChart (eq_lineMap_secantMap_of_eq_comp_realizationMap i j
      (fun x => congrArg chart (h x)) cutoff z)
  · have hz' := h z ▸ hz
    rw [Set.piecewise_eq_of_notMem _ _ _ (show i.realizationMap z ∉ f ⁻¹' U from hz),
      Set.piecewise_eq_of_notMem _ _ _ (show j.realizationMap z ∉ g ⁻¹' U from hz')]
    exact h z

end AbstractSimplicialComplex

end

end

end
