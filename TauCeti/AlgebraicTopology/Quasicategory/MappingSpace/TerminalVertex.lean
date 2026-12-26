/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Terminal vertices through mapping spaces

A vertex `x` of a quasicategory `X` is terminal exactly when every right mapping space
`Hom^R_X(y, x)` into it is weakly contractible
(`SSet.isTerminalVertex_iff_forall_isWeaklyContractible_rightMappingSpace`, HTT
Proposition 1.2.12.4). Indeed `x` is terminal when the projection `X_{/x} ⟶ X` is a trivial
fibration, this projection is a right fibration, a right fibration is a trivial fibration exactly
when its fibres are weakly contractible, and its fibre over `y` is `Hom^R_X(y, x)`.

Postcomposition with an equivalence edge `x ⟶ x'` is a weak homotopy equivalence
`Hom^R_X(y, x) ⟶ Hom^R_X(y, x')`, so terminal vertices are invariant under equivalence: if `x` and
`x'` are joined by an equivalence, then `x` is terminal exactly when `x'` is
(`SSet.isTerminalVertex_iff_of_isEquivalence`). Passing to the opposite quasicategory gives the
same for initial vertices (`SSet.isInitialVertex_iff_of_isEquivalence`), and hence for zero
vertices (`SSet.isZeroVertex_iff_of_isEquivalence`): a vertex equivalent to a zero object of a
pointed quasicategory is again a zero object. In a pointed quasicategory, initial and terminal
vertices therefore coincide.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.4 and Corollary 1.2.12.5.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002), §4.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {X : SSet.{u}} [X.Quasicategory]

/-- **A vertex of a quasicategory is terminal exactly when every right mapping space into it is
weakly contractible** (HTT Proposition 1.2.12.4). -/
theorem isTerminalVertex_iff_forall_isWeaklyContractible_rightMappingSpace (x : X _⦋0⦌) :
    X.IsTerminalVertex x ↔
      ∀ y : X _⦋0⦌, IsWeaklyContractible (X.rightMappingSpace y x : SSet.{u}) := by
  rw [isTerminalVertex_iff_rlp_monomorphisms_π,
    RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber]
  exact forall_congr' fun y ↦
    ⟨fun _ ↦ .of_iso (rightMappingSpace.sliceFiberIso y x),
      fun _ ↦ .of_iso (rightMappingSpace.sliceFiberIso y x).symm⟩

/-- **Terminal vertices are invariant under equivalence**: if `g : x ⟶ x'` is an equivalence in a
quasicategory, then `x` is terminal exactly when `x'` is. -/
theorem isTerminalVertex_iff_of_isEquivalence {x x' : X _⦋0⦌} (g : Edge x x')
    (hg : g.IsEquivalence) : X.IsTerminalVertex x ↔ X.IsTerminalVertex x' := by
  simp only [isTerminalVertex_iff_forall_isWeaklyContractible_rightMappingSpace]
  refine forall_congr' fun y ↦ ?_
  have := rightMappingSpace.isWeakHomotopyEquivalence_postcomp y g hg
  exact isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (rightMappingSpace.postcomp y g)

/-- **Initial vertices are invariant under equivalence**: if `g : x ⟶ x'` is an equivalence in a
quasicategory, then `x` is initial exactly when `x'` is. -/
theorem isInitialVertex_iff_of_isEquivalence {x x' : X _⦋0⦌} (g : Edge x x')
    (hg : g.IsEquivalence) : X.IsInitialVertex x ↔ X.IsInitialVertex x' := by
  rw [isInitialVertex_iff_isTerminalVertex_op, isInitialVertex_iff_isTerminalVertex_op]
  exact (isTerminalVertex_iff_of_isEquivalence (Edge.opEquiv g)
    ((Edge.isEquivalence_opEquiv_iff g).2 hg)).symm

/-- **Zero vertices are invariant under equivalence**: if `g : x ⟶ x'` is an equivalence in a
quasicategory, then `x` is a zero vertex exactly when `x'` is. -/
theorem isZeroVertex_iff_of_isEquivalence {x x' : X _⦋0⦌} (g : Edge x x')
    (hg : g.IsEquivalence) : X.IsZeroVertex x ↔ X.IsZeroVertex x' := by
  rw [isZeroVertex_iff, isZeroVertex_iff, isInitialVertex_iff_of_isEquivalence g hg,
    isTerminalVertex_iff_of_isEquivalence g hg]

/-- In a pointed quasicategory (one with a zero vertex), a vertex is initial if and only if it is
terminal. -/
theorem isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsInitialVertex x ↔ X.IsTerminalVertex x := by
  obtain ⟨z, hz⟩ := (hasZeroVertex_iff (X := X)).1 hX
  constructor
  · intro hx
    obtain ⟨e⟩ := hx.nonempty_edge z
    have he : e.IsEquivalence := (hx.nonempty_invStruct hz.isInitialVertex e).some.isEquivalence
    exact (isTerminalVertex_iff_of_isEquivalence e he).2 hz.isTerminalVertex
  · intro hx
    obtain ⟨e⟩ := hx.nonempty_edge z
    have he : e.IsEquivalence := (hz.isTerminalVertex.nonempty_invStruct hx e).some.isEquivalence
    exact (isInitialVertex_iff_of_isEquivalence e he).1 hz.isInitialVertex

/-- In a pointed quasicategory, a vertex is initial if and only if it is a zero vertex. -/
theorem isInitialVertex_iff_isZeroVertex_of_hasZeroVertex
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsInitialVertex x ↔ X.IsZeroVertex x := by
  rw [isZeroVertex_iff, isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex hX, and_self]

/-- In a pointed quasicategory, a vertex is terminal if and only if it is a zero vertex. -/
theorem isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex
    (hX : X.HasZeroVertex) {x : X _⦋0⦌} :
    X.IsTerminalVertex x ↔ X.IsZeroVertex x := by
  rw [isZeroVertex_iff, ← isInitialVertex_iff_isTerminalVertex_of_hasZeroVertex hX, and_self]

end SSet
