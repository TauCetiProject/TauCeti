/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RelativePostcomposition
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# The mapping-space criterion for Cartesian edges

Let `p : X ⟶ S` be an inner fibration of quasicategories and `g : y ⟶ z` an edge of `X`. For a
vertex `x` of `X`, postcomposition with `g` and with `p g` gives a square of mapping spaces

```
Hom^R_X(x, g)  ⟶  Hom^R_X(x, z)
     |                  |
     v                  v
Hom^R_S(p x, p g) ⟶ Hom^R_S(p x, p z)
```

whose left column consists of spaces of composition triangles, equivalent to the spaces
`Hom^R_X(x, y)` and `Hom^R_S(p x, p y)` by restriction to the first edge
(`SSet.rightMappingSpace.postcompSpace.rlp_src`). The bottom map is a Kan fibration between Kan
complexes, so the square is a homotopy pullback exactly when the comparison
`SSet.rightMappingSpace.postcompSpace.relativeComparison` from its upper left corner to the
pullback is a weak homotopy equivalence. This file proves that `g` is `p`-Cartesian exactly when
this holds for every `x`.

The relative slice map whose triviality defines Cartesian edges is a right fibration over `X`, and
the comparison at `x` is its restriction to the fibres over `x`. These fibres are Kan complexes,
while the total slices usually are not.

## Main results

* `SSet.Edge.isCartesian_iff_forall_rlp_relativeComparison`: along an inner fibration, with
  arbitrary base, an edge is Cartesian exactly when all the comparisons are trivial fibrations.
* `SSet.Edge.isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison`: along an inner
  fibration to a quasicategory, an edge is Cartesian exactly when all the comparisons are weak
  homotopy equivalences.
* `SSet.Edge.isCoCartesian_iff_forall_rlp_relativeComparison`,
  `SSet.Edge.isCoCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison`: the dual
  criteria, in the opposite simplicial sets.
* `SSet.Edge.isEquivalence_iff_forall_isWeakHomotopyEquivalence_tgt`: the case of a point as
  base. An edge `g : y ⟶ z` of a quasicategory is an equivalence exactly when the maps from
  composition triangles to their long edges `Hom^R_X(x, g) ⟶ Hom^R_X(x, z)` are weak homotopy
  equivalences.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.3.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet.Edge

open rightMappingSpace.postcompSpace

variable {X S : SSet.{u}} {y z : X _⦋0⦌}

/-- Along an inner fibration `p`, an edge `g : y ⟶ z` is `p`-Cartesian exactly when, for every
vertex `x`, the comparison from `Hom^R_X(x, g)` to the pullback of `Hom^R_X(x, z)` and
`Hom^R_S(p x, p g)` over `Hom^R_S(p x, p z)` is a trivial fibration. The base is an arbitrary
simplicial set. -/
theorem isCartesian_iff_forall_rlp_relativeComparison (g : Edge y z) (p : X ⟶ S)
    [InnerFibration p] :
    g.IsCartesian p ↔
      ∀ x : X _⦋0⦌, (monomorphisms SSet.{u}).rlp (relativeComparison x g p) := by
  rw [isCartesian_iff, RightFibration.rlp_monomorphisms_iff_forall_rlp_monomorphisms_fiber_map _ _
    (restrictionMap_sliceTargetπ g p)]
  refine forall_congr' fun x ↦ ?_
  rw [← fiber_map_restrictionMap, (monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso,
    (monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso]

/-- **The mapping-space criterion for Cartesian edges** (HTT Proposition 2.4.4.3). Let
`p : X ⟶ S` be an inner fibration to a quasicategory. An edge `g : y ⟶ z` of `X` is `p`-Cartesian
exactly when, for every vertex `x` of `X`, the comparison from `Hom^R_X(x, g)` to the pullback of
`Hom^R_X(x, z)` and `Hom^R_S(p x, p g)` over `Hom^R_S(p x, p z)` is a weak homotopy
equivalence. -/
theorem isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison (g : Edge y z)
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] :
    g.IsCartesian p ↔ ∀ x : X _⦋0⦌, IsWeakHomotopyEquivalence (relativeComparison x g p) := by
  have := quasicategory_of_innerFibration p
  rw [isCartesian_iff_forall_rlp_relativeComparison]
  exact forall_congr' fun x ↦ rlp_monomorphisms_iff_isWeakHomotopyEquivalence _

/-- Along an inner fibration `p`, an edge `f : y ⟶ z` is `p`-coCartesian exactly when, for every
vertex `x` of `X`, the comparison of the reversed edge `z ⟶ y` along `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` at the
vertex `x` of `Xᵒᵖ` is a trivial fibration. -/
theorem isCoCartesian_iff_forall_rlp_relativeComparison (f : Edge y z) (p : X ⟶ S)
    [InnerFibration p] :
    f.IsCoCartesian p ↔ ∀ x : X _⦋0⦌, (monomorphisms SSet.{u}).rlp
      (relativeComparison (X.opObjEquiv.symm x) (opEquiv f) (opFunctor.map p)) := by
  rw [isCoCartesian_iff_isCartesian_opEquiv, isCartesian_iff_forall_rlp_relativeComparison]
  exact X.opObjEquiv.symm.surjective.forall

/-- **The mapping-space criterion for coCartesian edges**. Let `p : X ⟶ S` be an inner fibration
to a quasicategory. An edge `f : y ⟶ z` of `X` is `p`-coCartesian exactly when, for every vertex
`x` of `X`, the comparison of the reversed edge `z ⟶ y` along `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` at the vertex `x`
of `Xᵒᵖ` is a weak homotopy equivalence. -/
theorem isCoCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison (f : Edge y z)
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] :
    f.IsCoCartesian p ↔ ∀ x : X _⦋0⦌, IsWeakHomotopyEquivalence
      (relativeComparison (X.opObjEquiv.symm x) (opEquiv f) (opFunctor.map p)) := by
  rw [isCoCartesian_iff_isCartesian_opEquiv,
    isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison]
  exact X.opObjEquiv.symm.surjective.forall

/-- **An edge `g : y ⟶ z` of a quasicategory is an equivalence exactly when, for every vertex `x`,
the map `Hom^R_X(x, g) ⟶ Hom^R_X(x, z)` sending a composition triangle to its long edge is a weak
homotopy equivalence.** This is the mapping-space criterion for Cartesian edges over a point. -/
theorem isEquivalence_iff_forall_isWeakHomotopyEquivalence_tgt [Quasicategory X] (g : Edge y z) :
    g.IsEquivalence ↔ ∀ x : X _⦋0⦌, IsWeakHomotopyEquivalence (tgt x g) := by
  let p := stdSimplex.isTerminalObj₀.from X
  have : InnerFibration p :=
    (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  rw [isEquivalence_iff_isCartesian g p stdSimplex.isTerminalObj₀,
    isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison]
  refine forall_congr' fun x ↦ ?_
  -- Over a point, `tgt` is the comparison followed by an isomorphism.
  have h := relativeComparison_comp_relativeTargetIsoOfIsTerminal_hom x g p
    stdSimplex.isTerminalObj₀
  refine ⟨fun _ ↦ h ▸ inferInstance, fun _ ↦ ?_⟩
  have : IsWeakHomotopyEquivalence (relativeComparison x g p ≫
    (relativeTargetIsoOfIsTerminal x g p stdSimplex.isTerminalObj₀).hom) := h ▸ inferInstance
  exact .of_postcomp _ (relativeTargetIsoOfIsTerminal x g p stdSimplex.isTerminalObj₀).hom

end SSet.Edge
