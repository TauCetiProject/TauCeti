/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Birational.Graph.Basic
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality

/-!
# The topological degree of the second projection of a graph

Let `f : X ⤏ Y` be a rational map out of an integral scheme `X`, with no separatedness or
quasi-compactness hypothesis on `Y` or on the domain of definition, and let `Γ_f ⊆ X × Y` be its
graph with projections `π_1 : Γ_f → X` and `π_2 : Γ_f → Y`.

The factorization `V → Γ_f` of `γ_f`, for `V` the domain of the representative of `f`, is dominant
since `V` is reduced (`Scheme.Hom.isDominant_toImage_of_isReduced`). Followed by `π_1` it is the
inclusion of `V`, which induces an isomorphism of function fields, so by multiplicativity of the
topological degree both `V → Γ_f` and `π_1` have topological degree `1`. In particular `V → Γ_f`
induces an isomorphism of function fields; since `V → Γ_f` followed by `π_2` is the representative
of `f` (`AlgebraicGeometry.Scheme.PartialMap.domain_ι_toRationalMap_comp`), comparing maps from
`Spec K(Γ_f)` gives `π_2 = f ∘ π_1` as rational maps. For `Y` integral and `f` dominant,
multiplicativity of the topological degree then gives that `π_2` has topological degree `e(f)`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_graphFst`: for `X` integral, `π_1` has
  topological degree `1`.
* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_graphSnd`: for `X` integral, `π_2 = f ∘ π_1`
  as rational maps.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_graphSnd`: for `X` and `Y` integral and
  `f` dominant, `π_2` has topological degree `e(f)`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X Y : Scheme.{u}} (f : X ⤏ Y) [IsIntegral X]

/-- The factorization `V → Γ_f` of `γ_f` through the graph, followed by `π_1`, is the inclusion
of `V`, which has topological degree one. -/
private theorem topologicalDegree_toGraph_mul_topologicalDegree_graphFst :
    (toGraph f).toRationalMap.topologicalDegree * (graphFst f).toRationalMap.topologicalDegree =
      1 := by
  rw [← Hom.topologicalDegree_comp,
    topologicalDegree_congr (congrArg Hom.toRationalMap (toGraphClosure_graphClosureFst ..)),
    IsOpenImmersion.topologicalDegree_toRationalMap]

/-- **The first projection has topological degree one.** For a rational map `f : X ⤏ Y` out of an
integral scheme, the first projection `π_1 : Γ_f → X` has topological degree one:
`π_1^* : K(X) → K(Γ_f)` is an isomorphism. -/
@[simp]
theorem topologicalDegree_graphFst : (graphFst f).toRationalMap.topologicalDegree = 1 :=
  (mul_eq_one.mp (topologicalDegree_toGraph_mul_topologicalDegree_graphFst f)).2

/-- **The second projection is `f` after the first**: `π_2 = f ∘ π_1` as rational maps, for `X`
integral. -/
theorem toRationalMap_graphSnd :
    (graphSnd f).toRationalMap = (graphFst f).toRationalMap.comp f := by
  have htoGraph : (toGraph f).toRationalMap.topologicalDegree = 1 :=
    (mul_eq_one.mp (topologicalDegree_toGraph_mul_topologicalDegree_graphFst f)).1
  have : IsIso (toGraph f).toRationalMap.functionFieldMap :=
    (topologicalDegree_eq_one_iff_isIso _).mp htoGraph
  refine eq_of_fromFunctionField_eq _ _
    ((cancel_epi (Spec.map (toGraph f).toRationalMap.functionFieldMap)).1 ?_)
  calc Spec.map (toGraph f).toRationalMap.functionFieldMap ≫
          (graphSnd f).toRationalMap.fromFunctionField
      = ((toGraph f).toRationalMap.comp (graphSnd f).toRationalMap).fromFunctionField :=
        (fromFunctionField_comp _ _).symm
    _ = (toGraph f ≫ graphSnd f).toRationalMap.fromFunctionField := by
        rw [← Hom.toRationalMap_comp]
    _ = f.representative.hom.toRationalMap.fromFunctionField := by
        rw [toGraphClosure_graphClosureSnd]
    _ = (f.representative.domain.ι.toRationalMap.comp
          f.representative.toRationalMap).fromFunctionField := by
        rw [f.representative.domain_ι_toRationalMap_comp]
    _ = (f.representative.domain.ι.toRationalMap.comp f).fromFunctionField := by
        rw [f.toRationalMap_representative]
    _ = ((toGraph f ≫ graphFst f).toRationalMap.comp f).fromFunctionField := by
        simp only [toGraphClosure_graphClosureFst]
    _ = Spec.map (toGraph f ≫ graphFst f).toRationalMap.functionFieldMap ≫
          f.fromFunctionField :=
        fromFunctionField_comp _ _
    _ = Spec.map ((graphFst f).toRationalMap.functionFieldMap ≫
          (toGraph f).toRationalMap.functionFieldMap) ≫ f.fromFunctionField := by
        simp only [Hom.toRationalMap_comp, functionFieldMap_comp]
    _ = Spec.map (toGraph f).toRationalMap.functionFieldMap ≫
          Spec.map (graphFst f).toRationalMap.functionFieldMap ≫ f.fromFunctionField := by
        rw [Spec.map_comp, Category.assoc]
    _ = Spec.map (toGraph f).toRationalMap.functionFieldMap ≫
          ((graphFst f).toRationalMap.comp f).fromFunctionField := by
        rw [← fromFunctionField_comp]

/-- **The topological degree of the second projection.** For a dominant rational map `f : X ⤏ Y` of
integral schemes, the second projection `π_2 : Γ_f → Y` has topological degree `e(f)`. -/
@[simp]
theorem topologicalDegree_graphSnd [IsIntegral Y] [f.IsDominant] :
    (graphSnd f).toRationalMap.topologicalDegree = f.topologicalDegree := by
  rw [topologicalDegree_congr (toRationalMap_graphSnd f), topologicalDegree_comp,
    topologicalDegree_graphFst, one_mul]

end AlgebraicGeometry.Scheme.RationalMap
