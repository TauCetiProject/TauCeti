/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.CompositeCorrespondence.Degree
public import TauCeti.AlgebraicGeometry.Morphisms.Alteration.GenericFiniteness

/-!
# The projections of graphs are alterations

A proper dominant morphism `g : X ⟶ Y` of integral schemes of nonzero topological degree is an
alteration: `K(X)` is then finite over `g^*K(Y)`, so `g` is finite over a neighbourhood of the
generic point of `Y` (`AlgebraicGeometry.Scheme.Hom.isAlteration_of_isIntegral_functionFieldMap`).
For integral schemes locally of finite type over a field, the topological degree is nonzero
exactly when the dimensions agree
(`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_pos_iff`).

This applies to the second projection `π_2 : Γ_f → Y` of the graph of a dominant rational map `f`
of topological degree `e(f) ≠ 0`, which is proper when `X` is proper over the base, and to the
morphism `(q_Y, q_Z) : W_{f,g} → Γ_g` from the correspondence of a composite, of topological degree
`e(f)`: both are alterations of generic degree `e(f)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_topologicalDegree_ne_zero`: a dominant
  morphism of nonzero topological degree has finite pullback of rational functions.
* `AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`: a proper dominant
  morphism of integral schemes of nonzero topological degree is an alteration.
* `AlgebraicGeometry.Scheme.RationalMap.isProper_graphSnd`: `π_2` is proper when `X` is proper
  over the base.
* `AlgebraicGeometry.Scheme.RationalMap.isAlteration_graphSnd`: for `e(f) ≠ 0`, `π_2` is an
  alteration.
* `AlgebraicGeometry.Scheme.RationalMap.isAlteration_compositeCorrespondenceToGraphYZ`: for
  `e(f) ≠ 0`, `(q_Y, q_Z) : W_{f,g} → Γ_g` is an alteration; it is generically finite of generic
  degree `e(f)`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- A dominant morphism `g : X ⟶ Y` of integral schemes of nonzero topological degree has finite
pullback of rational functions `g^* : K(Y) → K(X)`. -/
theorem Hom.finite_functionFieldMap_of_topologicalDegree_ne_zero (g : X ⟶ Y) [IsDominant g]
    (h : g.toRationalMap.topologicalDegree ≠ 0) : g.functionFieldMap.hom.Finite := by
  rw [g.topologicalDegree_toRationalMap] at h
  have : Module.Finite g.functionFieldMap.hom.fieldRange X.functionField :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  -- `g^*` is the isomorphism onto its image followed by the inclusion of the image.
  exact (RingHom.finite_algebraMap.2 this).comp
    (.of_surjective _ g.functionFieldMap.hom.rangeRestrictField_bijective.2)

/-- **Proper morphisms of nonzero topological degree are alterations.** A proper dominant morphism
`g : X ⟶ Y` of integral schemes with `e(g) ≠ 0` is finite over a nonempty open of `Y`. -/
theorem Hom.isAlteration_of_topologicalDegree_ne_zero (g : X ⟶ Y) [IsProper g] [IsDominant g]
    (h : g.toRationalMap.topologicalDegree ≠ 0) : IsAlteration g :=
  g.isAlteration_of_isIntegral_functionFieldMap
    (.of_finite (g.finite_functionFieldMap_of_topologicalDegree_ne_zero h))

namespace RationalMap

variable {S : Scheme.{u}} (f : X ⤏ Y) (sX : X ⟶ S) (sY : Y ⟶ S)

omit [IsIntegral X] [IsIntegral Y] in
/-- **The second projection of a graph is proper** when `X` is proper over a separated base `S`
over which `f` is defined, for `X` reduced and `Y` separated: `Γ_f` is a closed subscheme of
`X ×_S Y`, whose projection to `Y` is a base change of `X → S`. -/
theorem isProper_graphSnd [IsReduced X] [Y.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sX] : IsProper (graphSnd f) := by
  rw [← graphIsoGraphClosure_hom_graphClosureSnd f sX sY, graphClosureSnd_def]
  infer_instance

/-- **The second projection of a graph is an alteration** (DynamicalDegreesOfRationalMaps §1.2).
For a dominant rational map `f : X ⤏ Y` of integral schemes over a separated base `S`, with `X`
proper over `S`, `Y` separated, `Γ_f` integral and the inclusion of the domain of definition
quasi-compact, if `e(f) ≠ 0` then `π_2 : Γ_f → Y` is an alteration, of topological degree `e(f)`
(`topologicalDegree_graphSnd`). -/
theorem isAlteration_graphSnd [IsIntegral (graph f)] [Y.IsSeparated] [QuasiCompact f.domain.ι]
    [f.IsDominant] [S.IsSeparated] [f.IsOver sX sY] [IsProper sX]
    (h : f.topologicalDegree ≠ 0) : IsAlteration (graphSnd f) :=
  have := isProper_graphSnd f sX sY
  Hom.isAlteration_of_topologicalDegree_ne_zero _ (by rwa [topologicalDegree_graphSnd])

end RationalMap

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.RationalMap

variable {S X Y Z : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) (sZ : Z ⟶ S)
  [IsIntegral X] [IsIntegral Y] [Y.IsSeparated] [Z.IsSeparated]
  (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z)
  [S.IsSeparated] [f.IsOver sX sY] [(f.comp g).IsOver sX sZ]

/-- **`(q_Y, q_Z)` is generically finite** (DynamicalDegreesOfRationalMaps §1.3). Let
`f : X ⤏ Y` be dominant and `g : Y ⤏ Z` a rational map over a separated base `S`, with `X`, `Y`
integral and `X`, `Y`, `Z` proper over `S`, and the inclusions of the domains and the graph maps
quasi-compact (all of this holds for `X` and `Y` Noetherian). If `e(f) ≠ 0`, then
`(q_Y, q_Z) : W_{f,g} → Γ_g` is an alteration: proper, surjective and finite over a nonempty open
of `Γ_g`, of topological degree `e(f)` (`topologicalDegree_compositeCorrespondenceToGraphYZ`). -/
theorem isAlteration_compositeCorrespondenceToGraphYZ [IsProper sX] [IsProper sY] [IsProper sZ]
    [QuasiCompact (compositeDomain f g).ι] [QuasiCompact f.domain.ι] [QuasiCompact g.domain.ι]
    [QuasiCompact (graphLift f)] [QuasiCompact (graphLift g)] (h : f.topologicalDegree ≠ 0) :
    IsAlteration (compositeCorrespondenceToGraphYZ sX sY sZ f g) :=
  Hom.isAlteration_of_topologicalDegree_ne_zero _
    (by rwa [topologicalDegree_compositeCorrespondenceToGraphYZ])

end AlgebraicGeometry.Scheme.RationalMap
