/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.RestrictScalars.OfAlgEquiv
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.CyclicPermutation
public import TauCeti.KnotTheory.Grid.Homology.Commutation.Invariance
public import TauCeti.KnotTheory.Grid.Homology.ComponentAction.Naturality
public import TauCeti.KnotTheory.Grid.Homology.Transpose
public import TauCeti.KnotTheory.Grid.Move.Stabilization
public import TauCeti.KnotTheory.Grid.Stabilization.Bigraded
public import TauCeti.KnotTheory.Grid.Stabilization.NorthEast.Grading

/-!
# Invariance of the bigraded `GH⁻` of a link

For a grid diagram `G` presenting an `ℓ`-component link, the unblocked grid homology `GH⁻(G)` is a
module over the polynomial ring with one variable per link component
(`TauCeti.GridDiagram.unblockedHomologyComponentModule`), and it carries the (`O`-Maslov,
collapsed Alexander) bigrading (`TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyGrading`),
with collapsed Alexander grading `(M_O - M_X) / 2 - (n - ℓ) / 2`. This file proves that `GH⁻` with
both structures is an invariant of the link: grid diagrams connected by grid moves have isomorphic
`GH⁻` over the component polynomial rings, along a bijection of their link components, by an
isomorphism preserving the bigrading
(`TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyIsomorphic_of_movesTo`). This is the graded
invariance of the link form of `GH⁻` (Ozsváth–Stipsicz–Szabó, Theorem 11.1.2 with the bigrading of
Section 8.2), for any number of components; the knot case is
`TauCeti.GridDiagram.IsKnot.bigradedUnblockedHomologyIsomorphic_of_movesTo`. Forgetting the
bigrading gives the ungraded link case
`TauCeti.GridDiagram.unblockedHomologyComponentIsomorphic_of_movesTo`
(`TauCeti.KnotTheory.Grid.Homology.ComponentAction.Invariance`).

Each elementary move already has a specified map on `GH⁻`, semilinear along a renaming `κ` of the
column variables: the cyclic permutations, the pentagon map of a column commutation (along the
exchange of the two columns), the diagonal reflection (along the `O`-marking permutation), and the
two corner `X`-stabilizations (along `Fin.predAbove`, which merges the two variables of the new
block). Each move also comes with a bijection `e` of link components with
`e (componentOfColumn c) = componentOfColumn (κ c)`, so by
`TauCeti.GridDiagram.map_smul_unblockedHomologyComponent` the map is semilinear along the renaming
of component variables by `e`. A row commutation is a column commutation of the diagonal
reflections, and every stabilization is connected to one of the two corner stabilizations by cyclic
permutations and commutations (`TauCeti.GridDiagram.IsStabilization.exists_commutationMovesTo`).
Each of these maps preserves the collapsed bigrading: the cyclic permutations
(`TauCeti.GridDiagram.unblockedHomologyRelabelRowsFinRotateEquiv_mem_collapsedBigradedPiece_iff`),
the diagonal reflection
(`TauCeti.GridDiagram.unblockedHomologyTransposeEquiv_mem_collapsedBigradedPiece`), the pentagon
map of a column commutation
(`TauCeti.GridDiagram.unblockedHomologyCommutationMap_mem_collapsedBigradedPiece`) and the two
corner `X`-stabilizations (`TauCeti.GridDiagram.stabilizeXHomologyMap_mem_collapsedBigradedPiece`,
`TauCeti.GridDiagram.stabilizeXSuccHomologyMap_mem_collapsedBigradedPiece`). A bijection between
internal direct sums mapping each piece into the piece of the same degree maps it onto that piece,
so its inverse preserves the bigrading as well.

The statement concerns the isomorphism class; the maps attached to different move sequences are not
compared.

## Main definitions

* `TauCeti.GridDiagram.CollapsedBigradedUnblockedHomologyIsomorphic`: `GH⁻(G)` and `GH⁻(G')` are
  isomorphic, semilinearly along the renaming of component variables by a bijection of link
  components, by an isomorphism identifying the collapsed homogeneous pieces of every bidegree.

## Main results

* `TauCeti.GridDiagram.CollapsedBigradedUnblockedHomologyIsomorphic.of_bijective`: a bijective map
  semilinear along a renaming of column variables compatible with a bijection of components and
  preserving the collapsed bigrading gives the relation.
* `TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyIsomorphic_of_isMove`: every elementary
  grid move preserves the bigraded `GH⁻` with its component action.
* `TauCeti.GridDiagram.collapsedBigradedUnblockedHomologyIsomorphic_of_movesTo`: **invariance of the
  bigraded `GH⁻` of a link** under grid moves.
* `TauCeti.GridDiagram.CollapsedBigradedUnblockedHomologyIsomorphic.finrank_piece_eq`: connected
  grid diagrams have equal ground-ring `finrank` in every collapsed bidegree of `GH⁻`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (the collapsed bigrading) and Theorem 11.1.2 (invariance of
  grid homology of links).
-/

public section

open MvPolynomial

namespace TauCeti.GridDiagram

variable {n m l : ℕ} (G : GridDiagram n) (G' : GridDiagram m) (G'' : GridDiagram l)
  (R : Type*) [CommRing R] [CharP R 2]

/-- The unblocked grid homologies of two grid diagrams are **isomorphic as bigraded modules over the
component polynomial rings**: for some bijection `e` of link components there is an equivalence
`GH⁻(G) ≃ GH⁻(G')`, semilinear along the renaming of component variables by `e`, that identifies
the homogeneous pieces of the (`O`-Maslov, collapsed Alexander) bigrading of every bidegree. The
two diagrams may have different sizes. -/
def CollapsedBigradedUnblockedHomologyIsomorphic : Prop :=
  letI := G.unblockedHomologyComponentModule R
  letI := G'.unblockedHomologyComponentModule R
  ∃ e : G.Components ≃ G'.Components,
    ∃ f : G.unblockedHomology R ≃ₛₗ[((renameEquiv R e).toRingEquiv :
      MvPolynomial G.Components R →+* MvPolynomial G'.Components R)] G'.unblockedHomology R,
      ∀ g y, f y ∈ (G'.collapsedBigradedUnblockedHomologyGrading R).piece g ↔
        y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g

variable {G G' G'' R}

/-- Unfold `CollapsedBigradedUnblockedHomologyIsomorphic` to the existence of a component bijection
and a semilinear equivalence identifying the collapsed homogeneous pieces. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_def :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G' R ↔
      letI := G.unblockedHomologyComponentModule R
      letI := G'.unblockedHomologyComponentModule R
      ∃ e : G.Components ≃ G'.Components,
        ∃ f : G.unblockedHomology R ≃ₛₗ[((renameEquiv R e).toRingEquiv :
          MvPolynomial G.Components R →+* MvPolynomial G'.Components R)] G'.unblockedHomology R,
          ∀ g y, f y ∈ (G'.collapsedBigradedUnblockedHomologyGrading R).piece g ↔
            y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g :=
  Iff.rfl

namespace CollapsedBigradedUnblockedHomologyIsomorphic

variable (G R) in
/-- Every grid diagram has bigraded `GH⁻` isomorphic to itself. -/
theorem refl : G.CollapsedBigradedUnblockedHomologyIsomorphic G R := by
  let _ := G.unblockedHomologyComponentModule R
  refine ⟨Equiv.refl _, { LinearEquiv.refl R (G.unblockedHomology R) with
    map_smul' := fun q x ↦ ?_ }, fun _ _ ↦ Iff.rfl⟩
  simp

/-- Isomorphism of bigraded homologies is symmetric: the inverse equivalence is semilinear along
the inverse renaming and identifies the same homogeneous pieces. -/
theorem symm (h : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R) :
    G'.CollapsedBigradedUnblockedHomologyIsomorphic G R := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  obtain ⟨e, f, hf⟩ := h
  refine ⟨e.symm, { f.symm.toAddEquiv with map_smul' := fun q y ↦ ?_ }, fun g y ↦ ?_⟩
  · have hσ : (renameEquiv R e).toRingEquiv.symm q = (renameEquiv R e.symm).toRingEquiv q := by
      rw [AlgEquiv.toRingEquiv_symm, renameEquiv_symm]
    exact (f.symm.map_smulₛₗ q y).trans (congrArg (· • f.symm y) hσ)
  · -- The equivalence assembled from `f.symm` applies as `f.symm`.
    change f.symm y ∈ _ ↔ _
    rw [← hf g (f.symm y), LinearEquiv.apply_symm_apply]

/-- Isomorphism of bigraded homologies is transitive. -/
theorem trans (h : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R)
    (h' : G'.CollapsedBigradedUnblockedHomologyIsomorphic G'' R) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G'' R := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  let _ := G''.unblockedHomologyComponentModule R
  obtain ⟨e, f, hf⟩ := h
  obtain ⟨e', f', hf'⟩ := h'
  refine ⟨e.trans e', { f.toAddEquiv.trans f'.toAddEquiv with map_smul' := fun q x ↦ ?_ },
    fun g y ↦ (hf' g (f y)).trans (hf g y)⟩
  simp [rename_rename, Function.comp_def]

/-- A bijection `f : GH⁻(G) → GH⁻(G')` that is semilinear along the renaming of column variables
by `κ`, for `κ` compatible with a bijection `e` of link components, and that maps each collapsed
homogeneous piece into the piece of the same bidegree, makes the bigraded homologies isomorphic:
being bijective, it maps each piece onto the piece of the same bidegree. -/
theorem of_bijective (e : G.Components ≃ G'.Components) {κ : Fin n → Fin m}
    (he : ∀ c, e (G.componentOfColumn c) = G'.componentOfColumn (κ c))
    (f : G.unblockedHomology R →+ G'.unblockedHomology R) (hf : Function.Bijective f)
    (hsmul : ∀ (p : MvPolynomial (Fin n) R) x, f (p • x) = rename κ p • f x)
    (hg : ∀ g y, y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g →
      f y ∈ (G'.collapsedBigradedUnblockedHomologyGrading R).piece g) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G' R := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  -- Over the ground ring `f` is a linear equivalence, homogeneous of degree zero; so is its
  -- inverse, since both gradings are internal direct sum decompositions.
  let F : G.unblockedHomology R ≃ₗ[R] G'.unblockedHomology R :=
    { AddEquiv.ofBijective f hf with
      map_smul' := fun r x ↦ by
        have h := hsmul (C r) x
        rw [rename_C, ← algebraMap_eq, ← algebraMap_eq, algebraMap_smul, algebraMap_smul] at h
        exact h }
  have hF : LinearMap.IsHomogeneous F.toLinearMap
      (G.collapsedBigradedUnblockedHomologyGrading R).piece
      (G'.collapsedBigradedUnblockedHomologyGrading R).piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun g y hy ↦ by
      rw [add_zero]
      exact hg g y hy
  refine ⟨e, { AddEquiv.ofBijective f hf with map_smul' := fun q x ↦ ?_ }, fun g y ↦
    ⟨fun hy ↦ ?_, hg g y⟩⟩
  · simpa using map_smul_unblockedHomologyComponent f he hsmul q x
  · have h := hF.linearEquiv_symm.map_mem (x := F y) hy
    simpa only [add_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using h

/-- Grid diagrams with isomorphic bigraded `GH⁻` have equal ground-ring `finrank` in every
collapsed bidegree. -/
theorem finrank_piece_eq (h : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R) (g : ℤ × ℤ) :
    Module.finrank R ((G.collapsedBigradedUnblockedHomologyGrading R).piece g) =
      Module.finrank R ((G'.collapsedBigradedUnblockedHomologyGrading R).piece g) := by
  let _ := G.unblockedHomologyComponentModule R
  let _ := G'.unblockedHomologyComponentModule R
  have := G.isScalarTower_unblockedHomologyComponent R
  have := G'.isScalarTower_unblockedHomologyComponent R
  obtain ⟨e, f, hf⟩ := h
  -- The equivalence is linear over the ground ring, the constants of both component rings.
  have hF : LinearMap.IsHomogeneous
      f.restrictScalarsOfAlgEquiv.toLinearMap
      (G.collapsedBigradedUnblockedHomologyGrading R).piece
      (G'.collapsedBigradedUnblockedHomologyGrading R).piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun g y hy ↦ by
      rw [add_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_restrictScalarsOfAlgEquiv]
      exact (hf g y).mpr hy
  exact (hF.pieceEquiv g).finrank_eq

end CollapsedBigradedUnblockedHomologyIsomorphic

/-! ### The elementary moves -/

variable (G R)

/-- A cyclic permutation of the rows preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_relabelRows_finRotate :
    G.CollapsedBigradedUnblockedHomologyIsomorphic (G.relabelRows (finRotate n)) R :=
  .of_bijective (G.componentsRelabelRowsEquiv (finRotate n)) (κ := id)
    (G.componentsRelabelRowsEquiv_componentOfColumn (finRotate n))
    (G.unblockedHomologyRelabelRowsFinRotateEquiv R).toAddEquiv.toAddMonoidHom
    (G.unblockedHomologyRelabelRowsFinRotateEquiv R).bijective
    (fun p x ↦ by simp)
    fun _ _ hy ↦
      (G.unblockedHomologyRelabelRowsFinRotateEquiv_mem_collapsedBigradedPiece_iff R).mpr hy

/-- A cyclic permutation of the columns preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_relabelColumns_finRotate :
    G.CollapsedBigradedUnblockedHomologyIsomorphic (G.relabelColumns (finRotate n)) R :=
  .of_bijective (G.componentsRelabelColumnsEquiv (finRotate n)) (κ := finRotate n)
    (G.componentsRelabelColumnsEquiv_componentOfColumn (finRotate n))
    (G.unblockedHomologyRelabelColumnsFinRotateEquiv R).toAddEquiv.toAddMonoidHom
    (G.unblockedHomologyRelabelColumnsFinRotateEquiv R).bijective
    (fun p x ↦ (G.unblockedHomologyRelabelColumnsFinRotateEquiv R).map_smulₛₗ p x)
    fun _ _ hy ↦
      (G.unblockedHomologyRelabelColumnsFinRotateEquiv_mem_collapsedBigradedPiece_iff R).mpr hy

/-- The diagonal reflection preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_transpose :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G.transpose R :=
  .of_bijective G.componentsTransposeEquiv (κ := G.O.toPerm)
    G.componentsTransposeEquiv_componentOfColumn
    (G.unblockedHomologyTransposeEquiv R).toAddEquiv.toAddMonoidHom
    (G.unblockedHomologyTransposeEquiv R).bijective
    (fun p x ↦ (G.unblockedHomologyTransposeEquiv R).map_smulₛₗ p x)
    fun _ _ hy ↦ G.unblockedHomologyTransposeEquiv_mem_collapsedBigradedPiece R hy

/-- A validated column commutation preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_swapColumns (C : ColumnCommutationData G) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic
      (G.swapColumns C.column (finRotate n C.column)) R :=
  .of_bijective (G.componentsRelabelColumnsEquiv (Equiv.swap C.column (finRotate n C.column)))
    (κ := Equiv.swap C.column (finRotate n C.column))
    (G.componentsRelabelColumnsEquiv_componentOfColumn _)
    (G.unblockedHomologyCommutationMap R C).toAddMonoidHom
    (G.unblockedHomologyCommutationMap_bijective C R)
    (fun p x ↦ (G.unblockedHomologyCommutationMap R C).map_smulₛₗ p x)
    fun _ _ hy ↦ G.unblockedHomologyCommutationMap_mem_collapsedBigradedPiece R C hy

variable {G R}

/-- An elementary column commutation preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_isColumnCommutation {G' : GridDiagram n}
    (h : IsColumnCommutation G G') : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R := by
  obtain ⟨C, rfl⟩ := isColumnCommutation_iff_exists_columnCommutationData.mp h
  exact collapsedBigradedUnblockedHomologyIsomorphic_swapColumns G R C

/-- An elementary commutation preserves the bigraded `GH⁻` with its component action; a row
commutation is a column commutation of the diagonal reflections. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_isCommutation {G' : GridDiagram n}
    (h : IsCommutation G G') : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R := by
  rcases (isCommutation_iff G G').mp h with h | h
  · exact (collapsedBigradedUnblockedHomologyIsomorphic_transpose G R).trans
      ((collapsedBigradedUnblockedHomologyIsomorphic_of_isColumnCommutation
        ((isColumnCommutation_transpose G G').mpr h)).trans
        (collapsedBigradedUnblockedHomologyIsomorphic_transpose G' R).symm)
  · exact collapsedBigradedUnblockedHomologyIsomorphic_of_isColumnCommutation h

/-- Cyclic permutations and commutations preserve the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_commutationMovesTo {G' : GridDiagram n}
    (h : G.CommutationMovesTo G') : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R :=
  h.induction_on (collapsedBigradedUnblockedHomologyIsomorphic_relabelRows_finRotate · R)
    (collapsedBigradedUnblockedHomologyIsomorphic_relabelColumns_finRotate · R)
    collapsedBigradedUnblockedHomologyIsomorphic_of_isCommutation (.refl · R)
    (fun _ ih ↦ ih.symm) fun _ _ ih ih' ↦ ih.trans ih'

variable (G R)

/-- The south-west `X`-stabilization preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_stabilizeX (s : Fin n) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic
      (G.stabilizeX s.castSucc (G.X s).castSucc s) R := by
  refine (CollapsedBigradedUnblockedHomologyIsomorphic.of_bijective
    (G.componentsStabilizeXEquiv s.castSucc (G.X s).castSucc s).symm (κ := s.predAbove)
    (fun c ↦ ?_) (G.stabilizeXHomologyMap s R).toAddMonoidHom
    (G.stabilizeXHomologyMap_bijective s R)
    (fun p x ↦ (G.stabilizeXHomologyMap s R).map_smulₛₗ p x)
    fun _ _ hy ↦ G.stabilizeXHomologyMap_mem_collapsedBigradedPiece s R hy).symm
  by_cases hc : c = s.castSucc
  · subst hc
    simp
  · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hc
    simp [Fin.predAbove_succAbove]

/-- The north-east `X`-stabilization preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_stabilizeX_succ (s : Fin n) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic (G.stabilizeX s.succ (G.X s).succ s) R := by
  refine (CollapsedBigradedUnblockedHomologyIsomorphic.of_bijective
    (G.componentsStabilizeXEquiv s.succ (G.X s).succ s).symm (κ := s.predAbove)
    (fun c ↦ ?_) (G.stabilizeXSuccHomologyMap s R).toAddMonoidHom
    (G.stabilizeXSuccHomologyMap_bijective s R)
    (fun p x ↦ (G.stabilizeXSuccHomologyMap s R).map_smulₛₗ p x)
    fun _ _ hy ↦ G.stabilizeXSuccHomologyMap_mem_collapsedBigradedPiece s R hy).symm
  by_cases hc : c = s.succ
  · subst hc
    simp
  · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hc
    simp [Fin.predAbove_succ_succAbove]

variable {G R}

/-- Every elementary stabilization preserves the bigraded `GH⁻` with its component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_isStabilization {G' : GridDiagram (n + 1)}
    (h : IsStabilization G G') : G.CollapsedBigradedUnblockedHomologyIsomorphic G' R := by
  obtain ⟨s, hs | hs⟩ := h.exists_commutationMovesTo
  · exact (collapsedBigradedUnblockedHomologyIsomorphic_stabilizeX G R s).trans
      (collapsedBigradedUnblockedHomologyIsomorphic_of_commutationMovesTo hs.symm)
  · exact (collapsedBigradedUnblockedHomologyIsomorphic_stabilizeX_succ G R s).trans
      (collapsedBigradedUnblockedHomologyIsomorphic_of_commutationMovesTo hs.symm)

/-- Each elementary grid move, including a destabilization, preserves the bigraded `GH⁻` with its
component action. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_isMove (h : IsMove ⟨n, G⟩ ⟨m, G'⟩) :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G' R := by
  cases h with
  | cyclicRows h =>
    rcases h with rfl | rfl
    · exact collapsedBigradedUnblockedHomologyIsomorphic_relabelRows_finRotate G R
    · exact (collapsedBigradedUnblockedHomologyIsomorphic_relabelRows_finRotate _ R).symm
  | cyclicColumns h =>
    rcases h with rfl | rfl
    · exact collapsedBigradedUnblockedHomologyIsomorphic_relabelColumns_finRotate G R
    · exact (collapsedBigradedUnblockedHomologyIsomorphic_relabelColumns_finRotate _ R).symm
  | commutation h => exact collapsedBigradedUnblockedHomologyIsomorphic_of_isCommutation h
  | stabilization h => exact collapsedBigradedUnblockedHomologyIsomorphic_of_isStabilization h
  | destabilization h =>
    exact (collapsedBigradedUnblockedHomologyIsomorphic_of_isStabilization
      ((isDestabilization_iff_isStabilization _ _).mp h)).symm

/-- **Invariance of the bigraded `GH⁻` of a link.** Grid diagrams connected by grid moves have
isomorphic unblocked grid homologies over the component polynomial rings, semilinearly along the
renaming of component variables by a bijection of their link components, by an isomorphism
preserving the (`O`-Maslov, collapsed Alexander) bigrading. -/
theorem collapsedBigradedUnblockedHomologyIsomorphic_of_movesTo (h : G.MovesTo G') :
    G.CollapsedBigradedUnblockedHomologyIsomorphic G' R :=
  h.induction_on
    (motive := fun A B ↦ A.2.CollapsedBigradedUnblockedHomologyIsomorphic B.2 R)
    collapsedBigradedUnblockedHomologyIsomorphic_of_isMove (fun A ↦ .refl A.2 R)
    (fun _ ih ↦ ih.symm) fun _ _ ih ih' ↦ ih.trans ih'

end TauCeti.GridDiagram
