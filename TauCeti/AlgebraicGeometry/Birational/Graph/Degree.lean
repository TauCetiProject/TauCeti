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

Let `f : X ⤏ Y` be a rational map from a reduced scheme to a separated scheme, with graph
`Γ_f ⊆ X × Y` and projections `π_1 : Γ_f → X`, `π_2 : Γ_f → Y`. Where `π_1` lands in the domain of
definition `U` of `f`, `π_2` is `π_1` followed by the representative `f_U` of `f`. As rational
maps, `π_2 = f ∘ π_1`.

For `X` integral, with no hypothesis on `Y`, the degrees of the projections are computed through
the factorization `V → Γ_f` of `γ_f`, for `V` the domain of the representative of `f`. It is
dominant, since `V` is reduced (`Scheme.Hom.isDominant_toImage_of_isReduced`). Followed by `π_1`
it is the inclusion of `V`, which induces an isomorphism of function fields, so by
multiplicativity of the topological degree both `V → Γ_f` and `π_1` have topological degree `1`.
For `Y` integral and `f` dominant, `V → Γ_f` followed by `π_2` is the representative of `f`, which
has the topological degree `e(f)` of `f`
(`AlgebraicGeometry.Scheme.PartialMap.domain_ι_toRationalMap_comp`), so `π_2` has topological
degree `e(f)`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_graphSnd`: `π_2 = f ∘ π_1` as rational maps.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_graphFst`: for `X` integral, `π_1` has
  topological degree `1`.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_graphSnd`: for `X` and `Y` integral and
  `f` dominant, `π_2` has topological degree `e(f)`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X Y : Scheme.{u}} (f : X ⤏ Y)

section Reduced

variable [IsReduced X] [Y.IsSeparated] [QuasiCompact f.domain.ι]

/-- **The second projection is `f` after the first**: `π_2 = f ∘ π_1` as rational maps, for `X`
reduced, `Γ_f` integral (for instance `X` integral), `Y` separated and the
inclusion of the domain of definition of `f` quasi-compact. -/
theorem toRationalMap_graphSnd [IsIntegral (graph f)] [Nonempty X] :
    (graphSnd f).toRationalMap = (graphFst f).toRationalMap.comp f := by
  calc (graphSnd f).toRationalMap
      = ((graphFst f).toPartialMap.comp f.toPartialMap).toRationalMap := by
        symm
        rw [PartialMap.toRationalMap_eq_iff]
        have : ((graphFst f).toPartialMap.comp f.toPartialMap).IsOver (terminal.from _)
            (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
        refine (PartialMap.equiv_toPartialMap_iff_of_isSeparated (terminal.from _)
          (terminal.from Y) (terminal.hom_ext _ _)).2 ?_
        rw [← PartialMap.compDomainRestrict_hom]
        refine (comp_graphSnd_eq_of_comp_graphFst f _ _ ?_).symm
        rw [PartialMap.compDomainRestrict_ι]
        simp only [Hom.toPartialMap_hom, Scheme.topIso_hom]
        exact Scheme.homOfLE_ι_assoc _ _ _
    _ = (graphFst f).toRationalMap.comp f.toPartialMap.toRationalMap :=
        (toRationalMap_comp _ _).symm
    _ = (graphFst f).toRationalMap.comp f := by rw [f.toRationalMap_toPartialMap]

end Reduced

section Integral

variable [IsIntegral X]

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

/-- **The topological degree of the second projection.** For a dominant rational map `f : X ⤏ Y` of
integral schemes, the second projection `π_2 : Γ_f → Y` has topological degree `e(f)`. -/
@[simp]
theorem topologicalDegree_graphSnd [IsIntegral Y] [f.IsDominant] :
    (graphSnd f).toRationalMap.topologicalDegree = f.topologicalDegree := by
  have htoGraph : (toGraph f).toRationalMap.topologicalDegree = 1 :=
    (mul_eq_one.mp (topologicalDegree_toGraph_mul_topologicalDegree_graphFst f)).1
  calc (graphSnd f).toRationalMap.topologicalDegree
      = (toGraph f).toRationalMap.topologicalDegree *
          (graphSnd f).toRationalMap.topologicalDegree := by rw [htoGraph, one_mul]
    _ = (toGraph f ≫ graphSnd f).toRationalMap.topologicalDegree :=
        (Hom.topologicalDegree_comp (toGraph f) (graphSnd f)).symm
    _ = f.representative.hom.toRationalMap.topologicalDegree :=
        topologicalDegree_congr (congrArg Hom.toRationalMap (toGraphClosure_graphClosureSnd ..))
    _ = (f.representative.domain.ι.toRationalMap.comp
          f.representative.toRationalMap).topologicalDegree :=
        (topologicalDegree_congr f.representative.domain_ι_toRationalMap_comp).symm
    _ = f.representative.domain.ι.toRationalMap.topologicalDegree *
          f.representative.toRationalMap.topologicalDegree :=
        topologicalDegree_comp _ _
    _ = f.representative.toRationalMap.topologicalDegree := by
        rw [IsOpenImmersion.topologicalDegree_toRationalMap, one_mul]
    _ = f.topologicalDegree :=
        topologicalDegree_congr f.toRationalMap_representative

end Integral

end AlgebraicGeometry.Scheme.RationalMap
