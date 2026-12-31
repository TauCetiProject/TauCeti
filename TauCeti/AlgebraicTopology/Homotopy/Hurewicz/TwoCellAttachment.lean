/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
public import TauCeti.AlgebraicTopology.Homotopy.Relative.TwoCellAttachment
public import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
import TauCeti.AlgebraicTopology.Cellular.AttachCells

/-!
# The relative Hurewicz classes of attached 2-cells

Let `Y = TauCeti.TwoCellAttachment γ` be obtained from a Hausdorff space `X` by attaching a 2-cell
along each loop `γ i`. The cells define classes in `π₂(Y, X, x)`
(`TauCeti.TwoCellAttachment.cellRelGenLoop`), and this file shows that their relative Hurewicz
classes form a basis of `H₂(Y, X; R)`, in the sense that they induce an isomorphism
`∐ᵢ R ≅ H₂(Y, X; R)`.

## Main definitions

* `TauCeti.TwoCellAttachment.cellPairMap`: an attached cell as a map of pairs `(D², S¹) ⟶ (Y, X)`.

## Main results

* `TauCeti.TwoCellAttachment.isIso_sigmaDesc_hurewicz_cellRelGenLoop`: the relative Hurewicz classes
  of the cells induce an isomorphism `∐ᵢ R ≅ H₂(Y, X; R)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34, and Section 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.TwoCellAttachment

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X ι : Type w} [TopologicalSpace X] {x : X} (γ : ι → Path x x)

/-- The `i`-th attached cell as a map of pairs `(D², S¹) ⟶ (Y, X)`: the relative cube
`TauCeti.TwoCellAttachment.cellRelGenLoop γ i`, read on the disk through the homeomorphism of pairs
`TauCeti.diskBoundaryPairToCube` with the square. -/
def cellPairMap (i : ι) : diskBoundaryPair.{w} 2 ⟶ (basedPair γ).pair :=
  diskBoundaryPairToCube 2 ≫ RelGenLoop.toCubeBoundaryPairHom (cellRelGenLoop γ i)

/-- On the disk, `cellPairMap γ i` is the characteristic map of the cell. -/
@[simp]
lemma cellPairMap_fst (i : ι) : TopPair.Hom.fst (cellPairMap γ i) = diskCell γ i := by
  ext z
  rw [cellPairMap, TopPair.Hom.fst_comp]
  -- The ambient space of the disk pair is `TopCat.disk 2`, and the coordinate `Fin.tail _ 0` of the
  -- square is the coordinate `1`, only up to unfolding, so the equations are composed as terms.
  refine (RelGenLoop.toCubeBoundaryPairHom_fst_apply _ _).trans ?_
  have hz := diskBoundaryPairToCube_fst_apply_down z
  refine (cellRelGenLoop_apply γ i _).trans ?_
  exact (congrArg (cell γ i) (Prod.ext (congrFun hz 0) (congrFun hz 1))).trans
    (diskCell_apply γ i z).symm

/-- On the boundary circle, `cellPairMap γ i` is the attaching map of the cell. -/
@[simp]
lemma cellPairMap_snd (i : ι) : TopPair.Hom.snd (cellPairMap γ i) = attachingMap γ i := by
  ext s
  refine (isClosedEmbedding_incl (γ := γ)).injective ?_
  -- The map of the pair `(Y, X)` is `incl γ`, and that of the disk pair is the inclusion of the
  -- boundary circle, by definition.
  refine (TopPair.Hom.w_apply (cellPairMap γ i) s).trans ?_
  rw [cellPairMap_fst]
  exact (incl_attachingMap_apply γ i s).symm

/-- The relative Hurewicz class of the `i`-th cell is the image of the generator of `H₂(D², S¹; R)`
under the characteristic map of the cell. -/
@[reassoc]
lemma hurewicz_cellRelGenLoop (i : ι) :
    RelGenLoop.hurewicz R (cellRelGenLoop γ i) =
      (singularHomologyDiskBoundaryPairIso R 2).inv ≫
        TopPair.singularHomologyMap (cellPairMap γ i) R 2 := by
  rw [RelGenLoop.hurewicz_def, singularHomologyCubeBoundaryPairIso_inv, cellPairMap,
    TopPair.singularHomologyMap_comp, Category.assoc]

/-- **The attached 2-cells form a basis of the relative homology.** If `X` is Hausdorff and
coproducts indexed by the cells are exact in the coefficient category, the relative Hurewicz
classes `R ⟶ H₂(Y, X; R)` of the attached cells induce an isomorphism `∐ᵢ R ≅ H₂(Y, X; R)`. -/
theorem isIso_sigmaDesc_hurewicz_cellRelGenLoop [T2Space X]
    [HasExactColimitsOfShape (Discrete ι) A] :
    IsIso (Sigma.desc fun i ↦ RelGenLoop.hurewicz R (cellRelGenLoop γ i)) := by
  -- By definition, the pair of `basedPair γ` is the pair of the cell attachment. So the general
  -- theorem applies to `cellPairMap γ`, and at the end its conclusion is supplied as a term.
  have := (attachCells γ).isIso_sigmaDesc_singularHomologyMap
    isClosedEmbedding_incl.isEmbedding R (attachCellsEquiv γ).symm (cellPairMap γ)
    fun i ↦ (cellPairMap_fst γ i).trans (attachCells_cell γ i).symm
  have h : (Sigma.desc fun i ↦ RelGenLoop.hurewicz R (cellRelGenLoop γ i)) =
      Limits.Sigma.map (fun _ ↦ (singularHomologyDiskBoundaryPairIso R 2).inv) ≫
        Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellPairMap γ i) R 2 := by
    ext i
    simp [hurewicz_cellRelGenLoop]
  rw [h]
  exact IsIso.comp_isIso' inferInstance this

end TauCeti.TwoCellAttachment
