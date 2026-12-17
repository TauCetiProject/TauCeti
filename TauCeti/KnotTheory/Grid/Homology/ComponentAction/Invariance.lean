/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.ComponentAction.Bigraded

/-!
# Invariance of `GH⁻` with one variable per link component

For a grid diagram `G` presenting a link with `ℓ` components, unblocked grid homology `GH⁻(G)` is a
module over the polynomial ring `R[V₁, …, V_ℓ]` with one variable for each link component
(`GridDiagram.unblockedHomologyComponentModule`). This file proves that this module does not
depend on the presenting diagram: grid diagrams connected by grid moves have isomorphic `GH⁻` over
the component polynomial rings, along a bijection of their components
(`GridDiagram.unblockedHomologyComponentIsomorphic_of_movesTo`). For a knot the component ring has
a single variable, which acts as `U` (`GridDiagram.IsKnot.aeval_smul_unblockedHomologyComponent`);
for links the statement keeps the variables of different components apart, which the knot form
`GridDiagram.IsKnot.unblockedHomologyIsomorphic_of_movesTo` cannot express.

The proof forgets the bigrading in the graded invariance
`GridDiagram.collapsedBigradedUnblockedHomologyIsomorphic_of_movesTo`
(`TauCeti.KnotTheory.Grid.Homology.ComponentAction.Bigraded`), which attaches to each elementary
move a specified bijective map on `GH⁻`, semilinear along the renaming of component variables by a
bijection of link components.

The relation concerns the module structure only. It does not record the Maslov grading or the
Alexander multi-grading, and it does not identify the maps attached to different move sequences.

## Main definitions

* `TauCeti.GridDiagram.UnblockedHomologyComponentIsomorphic`: `GH⁻(G)` and `GH⁻(G')` are
  isomorphic, semilinearly along the renaming of component variables by some bijection of link
  components.

## Main results

* `CollapsedBigradedUnblockedHomologyIsomorphic.unblockedHomologyComponentIsomorphic`:
  forgetting the bigrading gives the relation.
* `TauCeti.GridDiagram.unblockedHomologyComponentIsomorphic_of_movesTo`: **invariance of `GH⁻` as
  a module over one variable per component**, for grid diagrams connected by grid moves.

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Chapter 5 (invariance under grid
moves) and Chapter 8 (grid homology for links, with one variable per link component).
-/

public section

open MvPolynomial

namespace TauCeti.GridDiagram

variable {n m l : ℕ} (G : GridDiagram n) (G' : GridDiagram m) (G'' : GridDiagram l)
  (R : Type*) [CommRing R] [CharP R 2]

/-- The unblocked grid homologies of two grid diagrams are **isomorphic over the component
polynomial rings**: for some bijection `e` of link components there is an equivalence
`GH⁻(G) ≃ GH⁻(G')` that is semilinear along the renaming of component variables by `e`. The two
diagrams may have different sizes. -/
def UnblockedHomologyComponentIsomorphic : Prop :=
  letI := G.unblockedHomologyComponentModule R
  letI := G'.unblockedHomologyComponentModule R
  ∃ e : G.Components ≃ G'.Components,
    Nonempty (G.unblockedHomology R ≃ₛₗ[((renameEquiv R e).toRingEquiv :
      MvPolynomial G.Components R →+* MvPolynomial G'.Components R)] G'.unblockedHomology R)

variable {G G' G'' R}

/-- Unfold `UnblockedHomologyComponentIsomorphic` to the existence of a component bijection and a
semilinear equivalence. -/
theorem unblockedHomologyComponentIsomorphic_def :
    G.UnblockedHomologyComponentIsomorphic G' R ↔
      letI := G.unblockedHomologyComponentModule R
      letI := G'.unblockedHomologyComponentModule R
      ∃ e : G.Components ≃ G'.Components,
        Nonempty (G.unblockedHomology R ≃ₛₗ[((renameEquiv R e).toRingEquiv :
          MvPolynomial G.Components R →+* MvPolynomial G'.Components R)]
            G'.unblockedHomology R) :=
  Iff.rfl

namespace UnblockedHomologyComponentIsomorphic

variable (G R) in
/-- Every grid diagram has `GH⁻` isomorphic to itself over its component polynomial ring. -/
theorem refl : G.UnblockedHomologyComponentIsomorphic G R := by
  let _ := G.unblockedHomologyComponentModule R
  refine ⟨Equiv.refl _, ⟨{ LinearEquiv.refl R (G.unblockedHomology R) with
    map_smul' := fun q x ↦ ?_ }⟩⟩
  simp

/-- Isomorphism over the component polynomial rings is symmetric: the inverse equivalence is
semilinear along the inverse renaming. -/
theorem symm (h : G.UnblockedHomologyComponentIsomorphic G' R) :
    G'.UnblockedHomologyComponentIsomorphic G R := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  obtain ⟨e, ⟨f⟩⟩ := h
  refine ⟨e.symm, ⟨{ f.symm.toAddEquiv with map_smul' := fun q y ↦ ?_ }⟩⟩
  have hσ : (renameEquiv R e).toRingEquiv.symm q = (renameEquiv R e.symm).toRingEquiv q := by
    rw [AlgEquiv.toRingEquiv_symm, renameEquiv_symm]
  exact (f.symm.map_smulₛₗ q y).trans (congrArg (· • f.symm y) hσ)

/-- Isomorphism over the component polynomial rings is transitive: semilinear equivalences
compose along the composite renaming. -/
theorem trans (h : G.UnblockedHomologyComponentIsomorphic G' R)
    (h' : G'.UnblockedHomologyComponentIsomorphic G'' R) :
    G.UnblockedHomologyComponentIsomorphic G'' R := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  let _ := G''.unblockedHomologyComponentModule R
  obtain ⟨e, ⟨f⟩⟩ := h
  obtain ⟨e', ⟨f'⟩⟩ := h'
  refine ⟨e.trans e', ⟨{ f.toAddEquiv.trans f'.toAddEquiv with map_smul' := fun q x ↦ ?_ }⟩⟩
  simp [rename_rename, Function.comp_def]

end UnblockedHomologyComponentIsomorphic

/-- Forgetting the bigrading gives the isomorphism over the component polynomial rings. -/
theorem CollapsedBigradedUnblockedHomologyIsomorphic.unblockedHomologyComponentIsomorphic
    (h : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R) :
    G.UnblockedHomologyComponentIsomorphic G' R := by
  obtain ⟨e, f, -⟩ := collapsedBigradedUnblockedHomologyIsomorphic_def.mp h
  exact unblockedHomologyComponentIsomorphic_def.mpr ⟨e, ⟨f⟩⟩

/-- **Invariance of `GH⁻` with one variable per link component.** Grid diagrams connected by grid
moves have isomorphic unblocked grid homologies over the component polynomial rings, semilinearly
along the renaming of component variables by a bijection of their link components. -/
theorem unblockedHomologyComponentIsomorphic_of_movesTo (h : G.MovesTo G') :
    G.UnblockedHomologyComponentIsomorphic G' R :=
  (collapsedBigradedUnblockedHomologyIsomorphic_of_movesTo h).unblockedHomologyComponentIsomorphic

end TauCeti.GridDiagram
