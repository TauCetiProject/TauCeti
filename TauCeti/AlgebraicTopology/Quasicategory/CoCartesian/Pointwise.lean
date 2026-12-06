/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion

/-!
# Pointwise coCartesian edges of functor simplicial sets

Let `p : X ⟶ S` be an inner fibration and `K` a simplicial set. An edge of `Fun(K, X)` whose
components at the vertices of `K` are `p`-coCartesian is coCartesian for postcomposition
`Fun(K, X) ⟶ Fun(K, S)` with `p`. In particular the constant edge at a `p`-coCartesian edge is
coCartesian.

## Main results

* `SSet.Edge.isCoCartesian_ihom_map_of_forall_evalAt`: pointwise coCartesian edges are coCartesian.
* `SSet.Edge.IsCoCartesian.map_constMaps`: the constant edge at a coCartesian edge is coCartesian.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1.
* J. Lurie, *Kerodon*, Theorem 5.2.1.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet.Edge

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- **Pointwise coCartesian edges are coCartesian** (HTT Proposition 3.1.2.1). Let `p : X ⟶ S` be an
inner fibration. An edge `α` of `Fun(K, X)` whose component at every vertex of `K` is
`p`-coCartesian is coCartesian for postcomposition `Fun(K, X) ⟶ Fun(K, S)` with `p`. -/
theorem isCoCartesian_ihom_map_of_forall_evalAt [InnerFibration p] {K : SSet.{u}}
    {F G : ((ihom K).obj X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ x : K _⦋0⦌, (α.map (evalAt x X)).IsCoCartesian p) :
    α.IsCoCartesian ((ihom K).map p) := by
  refine isCoCartesian_of_hornFilling_zero α _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨l, hl, hlp⟩ := exists_lift_tensor_horn_zero p (uncurry τ) (uncurry σ₀)
    (by rw [← uncurry_natural_right, hτ, uncurry_natural_left]) fun x ↦
      (hα x).of_edge_eq (by
        rw [map_edge, mk'_edge, ← hσ₀, evalAt_eq, uncurry_eq]
        -- Both sides are the evaluation map applied to a pair of a degenerate edge of `K` and the
        -- initial edge of the horn `σ₀`.
        have h (e : ((ihom K).obj X) _⦋1⦌) :
            (CartesianMonoidalCategory.lift (const x) (𝟙 ((ihom K).obj X))).app _ e =
              (K.σ 0 x, e) :=
          Prod.ext (const_app_one x e) rfl
        exact congrArg (((ihom.ev K).app X).app _) (h _))
  exact ⟨curry l, by rw [← curry_natural_left, hl, curry_uncurry],
    by rw [← curry_natural_right, hlp, curry_uncurry]⟩

/-- The constant edge of `Fun(K, X)` at a coCartesian edge of an inner fibration `p` is coCartesian
for postcomposition with `p`. -/
theorem IsCoCartesian.map_constMaps [InnerFibration p] {x y : X _⦋0⦌} {f : Edge x y}
    (hf : f.IsCoCartesian p) (K : SSet.{u}) :
    (f.map (constMaps K X)).IsCoCartesian ((ihom K).map p) :=
  isCoCartesian_ihom_map_of_forall_evalAt _ fun v ↦ hf.of_edge_eq (by
    rw [map_edge, map_edge, ← NatTrans.comp_app_apply, constMaps_evalAt]
    -- The identity map acts on simplices as the identity function, by definition.
    rfl)

end SSet.Edge
