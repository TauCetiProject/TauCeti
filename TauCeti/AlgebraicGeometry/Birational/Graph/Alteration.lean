/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Degree
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Alteration

/-!
# The second projection of a graph is an alteration

The second projection `π_2 : Γ_f → Y` of the graph of a dominant rational map `f` is proper when
`X` is proper over the base, and has topological degree `e(f)`. When `e(f) ≠ 0` it is therefore an
alteration of generic degree `e(f)`
(`AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`). For integral schemes
locally of finite type over a field, `e(f) ≠ 0` exactly when the dimensions agree
(`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_pos_iff`).

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.isProper_graphSnd`: `π_2` is proper when `X` is proper
  over the base.
* `AlgebraicGeometry.Scheme.RationalMap.isAlteration_graphSnd`: for `e(f) ≠ 0`, `π_2` is an
  alteration.

## References

* T.-C. Dinh and N. Sibony, *Une borne supérieure pour l'entropie topologique d'une application
  rationnelle*, Ann. of Math. 161 (2005), [arXiv:math/0303271](https://arxiv.org/abs/math/0303271),
  the graph of a rational map and its projections.
* N.-B. Dang, *Degrees of iterates of rational maps on normal projective varieties*, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), the generic degree
  of the second projection.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) (sX : X ⟶ S) (sY : Y ⟶ S)

omit [IsIntegral X] [IsIntegral Y] in
/-- **The second projection of a graph is proper** when `X` is proper over a separated base `S`
over which `f` is defined, for `X` reduced and `Y` separated. -/
theorem isProper_graphSnd [IsReduced X] [Y.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sX] : IsProper (graphSnd f) := by
  -- `Γ_f` is a closed subscheme of `X ×_S Y`, whose projection to `Y` is a base change of `sX`.
  rw [← graphIsoGraphClosure_hom_graphClosureSnd f sX sY]
  infer_instance

/-- **The second projection of a graph is an alteration.** For a dominant rational map
`f : X ⤏ Y` of integral schemes over a separated base `S`, with `X` proper over `S`, `Y` separated,
`Γ_f` integral and the inclusion of the domain of definition quasi-compact, if `e(f) ≠ 0` then
`π_2 : Γ_f → Y` is an alteration, of topological degree `e(f)` (`topologicalDegree_graphSnd`). -/
theorem isAlteration_graphSnd [IsIntegral (graph f)] [Y.IsSeparated] [QuasiCompact f.domain.ι]
    [f.IsDominant] [S.IsSeparated] [f.IsOver sX sY] [IsProper sX]
    (h : f.topologicalDegree ≠ 0) : IsAlteration (graphSnd f) :=
  have := isProper_graphSnd f sX sY
  Hom.isAlteration_of_topologicalDegree_ne_zero _ (by rwa [topologicalDegree_graphSnd])

end AlgebraicGeometry.Scheme.RationalMap
