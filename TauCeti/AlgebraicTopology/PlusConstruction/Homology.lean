/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.PlusConstruction.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.AttachCells
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.TwoCellAttachment

/-!
# The plus construction preserves homology

Let `X` be a Hausdorff space, let `γ i` be loops of `X` at `x` that generate a perfect normal
subgroup of `π₁(X, x)`, and let `X → X⁺` be the associated plus construction
(`TauCeti.PlusConstruction γ`). This file shows that `X → X⁺` induces isomorphisms on singular
homology in every degree, with coefficients in an arbitrary object of an abelian category with exact
coproducts, such as any module over a ring.

Let `Y ⊆ X⁺` be `X` with the 2-cells attached. The 2-cells give a basis of `H₂(Y, X)`, the 3-cells
give a basis of `H₃(X⁺, Y)`, and all other relative homology groups of the two pairs vanish. The
connecting morphism `H₃(X⁺, Y) ⟶ H₂(Y, X)` of the triple sends the class of the `i`-th 3-cell to the
image of the Hurewicz class of its attaching sphere. That sphere and the `i`-th 2-cell differ by
commutators in `π₂(Y, X, x)`, which the relative Hurewicz homomorphism kills, so the image is the
class of the `i`-th 2-cell. Hence the connecting morphism is an isomorphism, `H_*(X⁺, X)` vanishes,
and the long exact sequence of the pair gives the result.

These are constant coefficients. The same argument applies to the coverings of `X⁺` and, for `X` of
CW type, gives the stronger statement that `X → X⁺` is acyclic; see
`TauCeti.PlusConstruction.isAcyclicMap_incl` in
`TauCeti.AlgebraicTopology.PlusConstruction.Acyclic`. The cancellation of cells is stated for
arbitrary triples of spaces in `TauCeti.AlgebraicTopology.Homotopy.Hurewicz.AttachCells`.

## Main results

* `TauCeti.PlusConstruction.isIso_singularHomologyMap_incl`: `X → X⁺` induces isomorphisms on
  singular homology.
* `TauCeti.PlusConstruction.isZero_singularHomology_topPairOf_incl`: `Hₙ(X⁺, X; R) = 0`.
* `TauCeti.PlusConstruction.hurewicz_attachingSphere_comp_singularHomologyπ`: the attaching
  sphere of a 3-cell has the same class in `H₂(Y, X; R)` as its 2-cell.
* `TauCeti.PlusConstruction.singularHomologyMap_threeCellPairMap_comp_singularHomologyδ`: the
  connecting morphism of the triple `X ⊆ Y ⊆ X⁺` sends each 3-cell to its 2-cell.
* `TauCeti.PlusConstruction.isIso_singularHomologyδ_triple`: hence `H₃(X⁺, Y; R) ⟶ H₂(Y, X; R)` is
  an isomorphism.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, Proposition 4.40.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in Mathematics
  145, American Mathematical Society, 2013, Chapter IV, Section 1.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicTopology
open scoped Topology.Homotopy

universe w v u

namespace TauCeti

namespace PlusConstruction

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X ι : Type w} [TopologicalSpace X] {x : X} (γ : ι → Path x x)
  [Group.IsPerfect (TwoCellAttachment.loopNormalClosure γ)]

/-- **The attaching sphere of a 3-cell is homologous to its 2-cell relative to `X`**: the image in
`H₂(Y, X; R)` of the Hurewicz class of `attachingSphere γ i` is the relative Hurewicz class of the
`i`-th 2-cell, since the two differ by commutators in `π₂(Y, X, x)`. -/
@[reassoc]
lemma hurewicz_attachingSphere_comp_singularHomologyπ (i : ι) :
    GenLoop.hurewicz R (attachingSphere γ i) ≫
        (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2 =
      RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) :=
  hurewicz_comp_singularHomologyπ_eq_of_ofHomotopyGroup_mul_eq R
    (exists_ofHomotopyGroup_attachingSphere_mul_eq γ i)

/-- **Each 3-cell cancels its 2-cell**: the connecting morphism `H₃(X⁺, Y; R) ⟶ H₂(Y, X; R)` of the
triple sends the class of the `i`-th 3-cell to the relative Hurewicz class of the `i`-th 2-cell. -/
@[reassoc]
theorem singularHomologyMap_threeCellPairMap_comp_singularHomologyδ (i : ι) :
    TopPair.singularHomologyMap (threeCellPairMap γ i) R 3 ≫
        (triple γ).singularHomologyδ R 3 2 rfl =
      (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫
        RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) :=
  -- The inner pair of `triple γ` is the pair of `basedPair γ` (`innerPair_obj_triple`).
  singularHomologyMap_comp_singularHomologyδ_eq_hurewicz R (triple γ)
    ((threeCellPairMap_snd γ i).trans (attachingMap_def γ i))
    (exists_ofHomotopyGroup_attachingSphere_mul_eq γ i)

/-- **The 3-cells cancel the 2-cells**: the connecting morphism `H₃(X⁺, Y; R) ⟶ H₂(Y, X; R)` of the
triple is an isomorphism, as it matches the bases given by the 3-cells and the 2-cells. -/
theorem isIso_singularHomologyδ_triple [T2Space X] [HasExactColimitsOfShape (Discrete ι) A] :
    IsIso ((triple γ).singularHomologyδ R 3 2 rfl) := by
  -- The ambient space of `triple γ` is `X⁺`, by definition.
  have : T2Space (triple γ).fst := inferInstanceAs (T2Space (PlusConstruction γ))
  refine isIso_singularHomologyδ_of_cancelling_cells R (TwoCellAttachment.attachCells γ)
    (attachCells γ) (TwoCellAttachment.attachCellsEquiv γ).symm (attachCellsEquiv γ).symm
    (b := fun _ ↦ x) (TwoCellAttachment.cellRelGenLoop γ) (attachingSphere γ) (fun i ↦ ?_)
    (fun i ↦ ?_) (exists_ofHomotopyGroup_attachingSphere_mul_eq γ)
  -- The pairs and maps of `triple γ` are those of the two cell attachments, by definition.
  · rw [TwoCellAttachment.attachCells_cell, ← TwoCellAttachment.cellPairMap_fst,
      TwoCellAttachment.cellPairMap_def]
    rfl
  · rw [attachCells_cell, ← attachingMap_comp_twoCellIncl, attachingMap_def]
    rfl

/-- **The relative homology `Hₙ(X⁺, X; R)` of the plus construction vanishes** in every degree,
since the 3-cells cancel the 2-cells. -/
theorem isZero_singularHomology_topPairOf_incl [T2Space X]
    [HasExactColimitsOfShape (Discrete ι) A] (n : ℕ) :
    IsZero ((TopPair.of (TopCat.ofHom (incl γ))
      (isClosedEmbedding_incl γ).isEmbedding).singularHomology R n) := by
  have := HasExactColimitsOfShape.of_domain_equivalence A
    (Discrete.equivalence (TwoCellAttachment.attachCellsEquiv γ).symm)
  have := HasExactColimitsOfShape.of_domain_equivalence A
    (Discrete.equivalence (attachCellsEquiv γ).symm)
  have : T2Space (triple γ).fst := inferInstanceAs (T2Space (PlusConstruction γ))
  rw [← totalPair_obj_triple]
  exact isZero_singularHomology_totalPair_of_isIso_singularHomologyδ R
    (TwoCellAttachment.attachCells γ) (attachCells γ) (isIso_singularHomologyδ_triple R γ) n

/-- **The plus construction does not change homology.** If `X` is Hausdorff, the inclusion
`X → X⁺` induces an isomorphism `Hₙ(X; R) ≅ Hₙ(X⁺; R)` in every degree, for every coefficient object
`R` of an abelian category in which coproducts indexed by the attached loops are exact. -/
theorem isIso_singularHomologyMap_incl [T2Space X] [HasExactColimitsOfShape (Discrete ι) A]
    (n : ℕ) :
    IsIso (((singularHomologyFunctor A n).obj R).map (TopCat.ofHom (incl γ))) := by
  rw [singularHomologyFunctor_obj_map]
  exact (TopPair.of (TopCat.ofHom (incl γ))
    (isClosedEmbedding_incl γ).isEmbedding).isIso_homologyMap_map_of_isZero R
      (isZero_singularHomology_topPairOf_incl R γ (n + 1))
      (isZero_singularHomology_topPairOf_incl R γ n)

end PlusConstruction

end TauCeti
