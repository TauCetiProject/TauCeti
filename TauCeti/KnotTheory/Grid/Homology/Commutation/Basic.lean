/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Commutation.InitialPentagon.Overlap.Residual.Assembly
public import TauCeti.KnotTheory.Grid.Commutation.Grading.Map
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Basic
public import TauCeti.KnotTheory.Grid.Homology.Bigraded.Collapsed
public import TauCeti.KnotTheory.Grid.Homology.Alexander
public import TauCeti.KnotTheory.Grid.Homology.KnotAlexander

/-!
# The pentagon map on unblocked grid homology

The pentagon-counting map of a column turn (`GridDiagram.ColumnTurn`) intertwines the unblocked
differentials. It therefore induces a specified map on `GH⁻`, sending the class of a cycle
to the class of its pentagon image. The map is semilinear along the transposition of the
two coefficient variables. Over any commutative ring of characteristic two, for diagrams with an
odd number of link components it raises the Maslov--Alexander bigrading by the bidegree
`GridDiagram.commutationBidegree` of the turn, which vanishes for a column commutation. For knot
grids it is linear over `R[U]` and homogeneous for the Alexander grading
(`GridDiagram.IsKnot.isHomogeneous_unblockedHomologyCommutationLinearMap`). For a diagram with
any number of components it raises the (`O`-Maslov, collapsed Alexander) bigrading by the same
bidegree (`GridDiagram.unblockedHomologyCommutationMap_mem_collapsedBigradedPiece_add`), so for a
column commutation it preserves the collapsed bigrading of `GH⁻` of a link.

The construction uses the concrete cycle quotient through `unblockedHomologyIso` and
Mathlib's `Submodule.mapQ`. It supplies the homology map itself; invertibility requires
the hexagon homotopy identities. In one direction this is recorded here: if the commutation map
`Φ` of a column turn followed by a commutation map `Ψ` back at the same columns is chain homotopic
to multiplication by a polynomial `p`, then `ΨΦ` acts on `GH⁻` as `p`
(`GridDiagram.unblockedHomologyClass_commutationMap_withTurnRow_commutationMap`).

## References

Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Section 5.1, and
Manolescu--Ozsváth--Szabó--Thurston, *On combinatorial link Floer homology*, Section 3.1
(arXiv:math/0610559).
-/

public section

namespace TauCeti

open MvPolynomial

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (R : Type*) (C : ColumnTurn n)

local notation "G'" => G.swapColumns C.column (finRotate n C.column)

section Cycles

variable [CommSemiring R] [CharP R 2]

/-- The pentagon map of a column turn sends cycles to cycles. -/
theorem commutationMap_mem_ker_unblockedDifferential {z : GridChainMinus R n}
    (hz : z ∈ LinearMap.ker (G.unblockedDifferential R)) :
    G.commutationMap R C z ∈ LinearMap.ker ((G').unblockedDifferential R) := by
  have h := LinearMap.congr_fun (G.commutationMap_comp_unblockedDifferential C R) z
  rw [LinearMap.mem_ker]
  simpa only [LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero] using h.symm

/-- Restriction of the pentagon map to cycles. -/
private noncomputable def commutationCyclesMap :
    LinearMap.ker (G.unblockedDifferential R) →ₛₗ[((renameEquiv R
      (Equiv.swap C.column (finRotate n C.column))).toRingEquiv :
      MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)]
      LinearMap.ker ((G').unblockedDifferential R) :=
  (G.commutationMap R C).restrict fun _ hz =>
    G.commutationMap_mem_ker_unblockedDifferential R C hz

@[simp]
private theorem coe_commutationCyclesMap (z : LinearMap.ker (G.unblockedDifferential R)) :
    (G.commutationCyclesMap R C z : GridChainMinus R n) = G.commutationMap R C z :=
  LinearMap.coe_restrict_apply _ _

/-- The pentagon map on cycles takes boundaries to boundaries. -/
private theorem commutationCyclesMap_mem_boundariesInKer
    {z : LinearMap.ker (G.unblockedDifferential R)}
    (hz : z ∈ (G.unblockedDifferential R).boundariesInKer) :
    G.commutationCyclesMap R C z ∈ ((G').unblockedDifferential R).boundariesInKer := by
  obtain ⟨w, hw⟩ := (LinearMap.mem_boundariesInKer _).mp hz
  apply (LinearMap.mem_boundariesInKer _).mpr
  refine ⟨G.commutationMap R C w, ?_⟩
  have h := LinearMap.congr_fun (G.commutationMap_comp_unblockedDifferential C R) w
  simpa only [LinearMap.comp_apply, hw, coe_commutationCyclesMap] using h.symm

/-- The commutation map of a column turn followed by the commutation map back, turning at the same
columns in any row `t`, sends cycles of `GC⁻(G)` to cycles of `GC⁻(G)`. -/
theorem commutationMap_withTurnRow_commutationMap_mem_ker (t : Fin n) {z : GridChainMinus R n}
    (hz : z ∈ LinearMap.ker (G.unblockedDifferential R)) :
    (G').commutationMap R (C.withTurnRow t) (G.commutationMap R C z) ∈
      LinearMap.ker (G.unblockedDifferential R) := by
  simpa only [ColumnTurn.withTurnRow_column, swapColumns_swapColumns] using
    (G').commutationMap_mem_ker_unblockedDifferential R (C.withTurnRow t)
      (G.commutationMap_mem_ker_unblockedDifferential R C hz)

end Cycles

variable [CommRing R] [CharP R 2]

private noncomputable def commutationQuotientMap :
    (G.unblockedDifferential R).homology (G.unblockedDifferential_comp_self_eq_zero R)
      →ₛₗ[((renameEquiv R (Equiv.swap C.column (finRotate n C.column))).toRingEquiv :
        MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)]
      ((G').unblockedDifferential R).homology
        ((G').unblockedDifferential_comp_self_eq_zero R) := by
  apply Submodule.mapQ _ _ (G.commutationCyclesMap R C)
  intro z hz
  exact G.commutationCyclesMap_mem_boundariesInKer R C hz

/-- The specified map on unblocked grid homology induced by the pentagon map of a column turn,
for instance that of a column commutation. It is semilinear along the renaming that exchanges the
two variables of the exchanged columns. -/
noncomputable def unblockedHomologyCommutationMap :
    G.unblockedHomology R →ₛₗ[((renameEquiv R
      (Equiv.swap C.column (finRotate n C.column))).toRingEquiv :
      MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)] (G').unblockedHomology R :=
  ((G').unblockedHomologyIso R).toLinearEquiv.symm.toLinearMap.comp
    ((G.commutationQuotientMap R C).comp (G.unblockedHomologyIso R).toLinearEquiv.toLinearMap)

/-- The commutation map sends a cycle class to the class of its pentagon image. -/
@[simp]
theorem unblockedHomologyCommutationMap_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyCommutationMap R C (G.unblockedHomologyClass R z) =
      (G').unblockedHomologyClass R
        ⟨G.commutationMap R C z, G.commutationMap_mem_ker_unblockedDifferential R C z.property⟩
            := by
  simp only [unblockedHomologyCommutationMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_eq]
  simp only [CategoryTheory.Iso.toLinearEquiv_apply (G.unblockedHomologyIso R),
    CategoryTheory.Iso.toLinearEquiv_apply ((G').unblockedHomologyIso R),
    G.unblockedHomologyIso_hom_unblockedHomologyClass R,
    (G').unblockedHomologyIso_hom_unblockedHomologyClass R, commutationQuotientMap,
    LinearMap.homologyπ_apply, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (G.coe_commutationCyclesMap R C z))

/-- **The return composite on homology.** Let `Φ` be the commutation map of the column turn `C`
and `Ψ` the commutation map back, turning at the same columns in row `t`. If `ΨΦ` is chain
homotopic to multiplication by a polynomial `p`, that is `∂H + H∂ = p + ΨΦ` over a ring of
characteristic two, then `ΨΦ` sends the class in `GH⁻(G)` of every cycle `z` to `p` times that
class. -/
theorem unblockedHomologyClass_commutationMap_withTurnRow_commutationMap (t : Fin n)
    (H : GridChainMinus R n →ₗ[MvPolynomial (Fin n) R] GridChainMinus R n)
    (p : MvPolynomial (Fin n) R)
    (hH : ∀ c, G.unblockedDifferential R (H c) + H (G.unblockedDifferential R c) =
      p • c + (G').commutationMap R (C.withTurnRow t) (G.commutationMap R C c))
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyClass R
        ⟨_, G.commutationMap_withTurnRow_commutationMap_mem_ker R C t z.property⟩ =
      p • G.unblockedHomologyClass R z := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, unblockedHomologyClass_eq_zero_iff]
  refine ⟨H z, ?_⟩
  have h := hH z
  rw [LinearMap.mem_ker.mp z.property, map_zero, add_zero] at h
  rw [h, Submodule.coe_sub, Submodule.coe_smul, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq,
    add_comm]

/-- The commutation map of a column turn `C` on `GH⁻` raises the (`O`-Maslov, collapsed Alexander)
bidegree by `G.commutationBidegree C`, for a diagram with any number of components. -/
theorem unblockedHomologyCommutationMap_mem_collapsedBigradedPiece_add {g : ℤ × ℤ}
    {y : G.unblockedHomology R} (hy : y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g) :
    G.unblockedHomologyCommutationMap R C y ∈
      ((G').collapsedBigradedUnblockedHomologyGrading R).piece (g + G.commutationBidegree C) := by
  obtain ⟨z, hz, rfl⟩ := (G.mem_collapsedBigradedUnblockedHomologyGrading_piece_iff R).mp hy
  rw [unblockedHomologyCommutationMap_unblockedHomologyClass]
  exact (G').unblockedHomologyClass_mem_collapsedBigradedUnblockedHomologyGrading_piece R
    (G.commutationMap_mem_collapsedBigradedChainMinusPiece_add R C hz)

/-- For a column commutation the commutation map on `GH⁻` preserves the (`O`-Maslov, collapsed
Alexander) bigrading, for a diagram with any number of components. -/
theorem unblockedHomologyCommutationMap_mem_collapsedBigradedPiece (D : ColumnCommutationData G)
    {g : ℤ × ℤ} {y : G.unblockedHomology R}
    (hy : y ∈ (G.collapsedBigradedUnblockedHomologyGrading R).piece g) :
    G.unblockedHomologyCommutationMap R D y ∈
      ((G.swapColumns D.column (finRotate n D.column)).collapsedBigradedUnblockedHomologyGrading
        R).piece g := by
  simpa using G.unblockedHomologyCommutationMap_mem_collapsedBigradedPiece_add R D.toColumnTurn hy

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2]

section Turn

variable (C : GridDiagram.ColumnTurn n)

/-- The commutation map of a column turn `C` on `GH⁻` raises the full Maslov--Alexander bidegree
by `G.commutationBidegree C`. -/
theorem unblockedHomologyCommutationMap_mem_bigradedUnblockedHomologyPiece_add
    {g : ℤ × ℤ} {y : G.val.unblockedHomology R}
    (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    G.val.unblockedHomologyCommutationMap R C y ∈
      (G.swapColumns C).bigradedUnblockedHomologyPiece R (g + G.val.commutationBidegree C) := by
  have hcount : (G.swapColumns C).val.componentCount = G.val.componentCount :=
    G.val.componentCount_swapColumns _ _
  rw [← collapsedBigradedUnblockedHomologyGrading_piece_add_eq] at hy ⊢
  rw [hcount, add_right_comm]
  exact G.val.unblockedHomologyCommutationMap_mem_collapsedBigradedPiece_add R C hy

/-- The commutation map of a column turn `C` on `GH⁻` raises the Alexander grading by the
Alexander component of `G.commutationBidegree C`. -/
theorem unblockedHomologyCommutationMap_mem_alexanderUnblockedHomologyGrading_piece_add
    {a : ℤ} {y : G.val.unblockedHomology R}
    (hy : y ∈ (G.alexanderUnblockedHomologyGrading R).piece a) :
    G.val.unblockedHomologyCommutationMap R C y ∈
      ((G.swapColumns C).alexanderUnblockedHomologyGrading R).piece
        (a + (G.val.commutationBidegree C).2) := by
  rw [G.mem_alexanderUnblockedHomologyGrading_piece_iff R,
    G.mem_alexanderHomologyGrading_piece_iff] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain rfl : y = G.val.unblockedHomologyClass R z := by
    apply (ModuleCat.mono_iff_injective (G.val.unblockedHomologyIso R).hom).mp inferInstance
    rw [GridDiagram.unblockedHomologyIso_hom_unblockedHomologyClass, hzy]
  rw [GridDiagram.unblockedHomologyCommutationMap_unblockedHomologyClass,
    (G.swapColumns C).mem_alexanderUnblockedHomologyGrading_piece_iff R,
    (G.swapColumns C).mem_alexanderHomologyGrading_piece_iff]
  exact ⟨_, G.commutationMap_mem_alexanderChainMinusPiece_add R C hz,
    (GridDiagram.unblockedHomologyIso_hom_unblockedHomologyClass ..).symm⟩

end Turn

variable (C : GridDiagram.ColumnCommutationData G.val)

/-- The commutation map on `GH⁻` preserves the full Maslov--Alexander bigrading. -/
theorem unblockedHomologyCommutationMap_mem_bigradedUnblockedHomologyPiece
    {g : ℤ × ℤ} {y : G.val.unblockedHomology R}
    (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    G.val.unblockedHomologyCommutationMap R C y ∈
      (G.swapColumns C).bigradedUnblockedHomologyPiece R g := by
  simpa using G.unblockedHomologyCommutationMap_mem_bigradedUnblockedHomologyPiece_add R C hy

/-- The commutation map on `GH⁻` preserves the Alexander grading. -/
theorem unblockedHomologyCommutationMap_mem_alexanderUnblockedHomologyGrading_piece
    {a : ℤ} {y : G.val.unblockedHomology R}
    (hy : y ∈ (G.alexanderUnblockedHomologyGrading R).piece a) :
    G.val.unblockedHomologyCommutationMap R C y ∈
      ((G.swapColumns C).alexanderUnblockedHomologyGrading R).piece a := by
  simpa using
    G.unblockedHomologyCommutationMap_mem_alexanderUnblockedHomologyGrading_piece_add R C hy

end OddComponentGridDiagram

namespace GridDiagram.IsKnot

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (R : Type*) [CommRing R] [CharP R 2]
  (C : ColumnTurn n)

/-- For a knot grid, the specified commutation map of a column turn is linear over `R[U]`, since
renaming the grid variables commutes with their common specialization to `U`. -/
noncomputable def unblockedHomologyCommutationLinearMap :
    letI := hG.unblockedHomologyModule R
    letI := (hG.swapColumns C.column (finRotate n C.column)).unblockedHomologyModule R
    G.unblockedHomology R →ₗ[Polynomial R]
      (G.swapColumns C.column (finRotate n C.column)).unblockedHomology R :=
  hG.unblockedHomologyLinearMapOfSemilinear R (hG.swapColumns C.column (finRotate n C.column))
    (fun p => by simp [aeval_rename, Function.comp_def]) (G.unblockedHomologyCommutationMap R C)

/-- The `R[U]`-linear map acts by the specified semilinear commutation map. -/
@[simp]
theorem unblockedHomologyCommutationLinearMap_apply (y : G.unblockedHomology R) :
    hG.unblockedHomologyCommutationLinearMap R C y =
      G.unblockedHomologyCommutationMap R C y := by
  rw [unblockedHomologyCommutationLinearMap, coe_unblockedHomologyLinearMapOfSemilinear]

open OddComponentGridDiagram in
/-- For a knot grid, the `R[U]`-linear commutation map of a column turn `C` is homogeneous for the
Alexander gradings, of degree the Alexander component of `G.commutationBidegree C`. -/
theorem isHomogeneous_unblockedHomologyCommutationLinearMap :
    letI := hG.unblockedHomologyModule R
    letI := (hG.swapColumns C.column (finRotate n C.column)).unblockedHomologyModule R
    LinearMap.IsHomogeneous (hG.unblockedHomologyCommutationLinearMap R C)
      (hG.alexanderUnblockedHomologyGrading R).piece
      ((hG.swapColumns C.column (finRotate n C.column)).alexanderUnblockedHomologyGrading R).piece
      (G.commutationBidegree C).2 := by
  let _ := hG.unblockedHomologyModule R
  let _ := (hG.swapColumns C.column (finRotate n C.column)).unblockedHomologyModule R
  refine LinearMap.isHomogeneous_def.mpr fun a y hy => ?_
  rw [mem_alexanderUnblockedHomologyGrading_piece_iff,
    ← OddComponentGridDiagram.mem_alexanderUnblockedHomologyGrading_piece_iff] at hy ⊢
  rw [unblockedHomologyCommutationLinearMap_apply]
  -- The target grading belongs to `(hG.swapColumns ..).toOddComponentGridDiagram`, which is
  -- `hG.toOddComponentGridDiagram.swapColumns C` by definition: both pair the grid
  -- `G.swapColumns C.column (finRotate n C.column)` with a proof that its component count is odd
  -- (equal by proof irrelevance), and `OddComponentGridDiagram.swapColumns` is an `abbrev` (see
  -- `val_swapColumns`). A rewrite along `Subtype.ext` is not available here, since the type of
  -- the homology class mentions that grid.
  change G.unblockedHomologyCommutationMap R C y ∈
    ((hG.toOddComponentGridDiagram.swapColumns C).alexanderUnblockedHomologyGrading R).piece
      (a + (G.commutationBidegree C).2)
  exact unblockedHomologyCommutationMap_mem_alexanderUnblockedHomologyGrading_piece_add _ R C hy

end GridDiagram.IsKnot

end TauCeti
