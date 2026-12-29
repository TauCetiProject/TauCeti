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
import TauCeti.AlgebraicTopology.Cellular.AttachCells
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

These are constant coefficients. The acyclicity of `X → X⁺` is the stronger statement with
coefficients in local systems on `X⁺`. It is part of the predicate
`ContinuousMap.IsPlusConstruction`, and is not proved here.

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
      RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
  obtain ⟨c, hc, h⟩ := exists_ofHomotopyGroup_attachingSphere_mul_eq γ i
  have h' := congrArg (RelHomotopyGroup.hurewicz R 1) h
  rw [RelHomotopyGroup.hurewicz_mul, RelHomotopyGroup.hurewicz_eq_zero_of_mem_commutator R 0 hc,
    add_zero, RelHomotopyGroup.hurewicz_mk, RelHomotopyGroup.hurewicz_ofHomotopyGroup] at h'
  refine Eq.trans ?_ h'
  -- The spaces `Y` and `X` are those of `basedPair γ`, and the degree `2` is `0 + 1 + 1`, only up
  -- to unfolding, so the Hurewicz class of `attachingSphere γ i` is identified by a term.
  exact congrArg (· ≫ (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2) <|
    (HomotopyGroup.hurewicz_mk R 1 _).symm.trans (congrArg (HomotopyGroup.hurewicz R 1)
      ((HomotopyGroup.congrEquiv (finSuccEquiv 1)).symm_apply_apply ⟦attachingSphere γ i⟧)).symm

/-- **Each 3-cell cancels its 2-cell**: the connecting morphism `H₃(X⁺, Y; R) ⟶ H₂(Y, X; R)` of the
triple sends the class of the `i`-th 3-cell to the relative Hurewicz class of the `i`-th 2-cell. -/
@[reassoc]
theorem singularHomologyMap_threeCellPairMap_comp_singularHomologyδ (i : ι) :
    TopPair.singularHomologyMap (threeCellPairMap γ i) R 3 ≫
        (triple γ).singularHomologyδ R 3 2 rfl =
      (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫
        RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
  let φ := SSet.homologyMap (TopCat.toSSet.map (attachingMap γ i)) R 2
  -- By naturality of the connecting morphism, both sides are `δ ≫ φ ≫ π`.
  have hl : TopPair.singularHomologyMap (threeCellPairMap γ i) R 3 ≫
      (TopTriple.outerPair.obj (triple γ)).singularHomologyδ R 3 2 rfl =
        (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ := by
    rw [← TopPair.singularHomologyδ_naturality R (threeCellPairMap γ i) 3 2 rfl,
      threeCellPairMap_snd]
  have hr : (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom ≫
      GenLoop.hurewicz R (attachingSphere γ i) =
        (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ := by
    simp only [φ, attachingMap_def]
    rw [GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp]
    exact singularHomologyDiskBoundaryPairHurewiczIso_hom_comp_hurewicz_assoc 1 R _
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ R 3 2 rfl,
    ← hurewicz_attachingSphere_comp_singularHomologyπ]
  -- The inner pair of `triple γ` is the pair of `basedPair γ` (`innerPair_obj_triple`), and the
  -- homology of `Y` is the target of `δ` and the source of `π`, only up to unfolding, so the
  -- composite is reassociated as a term.
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2)
      (hl.trans hr.symm)).trans (Category.assoc _ _ _)

/-- **The 3-cells cancel the 2-cells**: the connecting morphism `H₃(X⁺, Y; R) ⟶ H₂(Y, X; R)` of the
triple is an isomorphism, as it matches the bases given by the 3-cells and the 2-cells. -/
theorem isIso_singularHomologyδ_triple [T2Space X] [HasExactColimitsOfShape (Discrete ι) A] :
    IsIso ((triple γ).singularHomologyδ R 3 2 rfl) := by
  -- The outer pair of `triple γ` is that of the attachment of the 3-cells (`outerPair_obj_triple`).
  have h₃ : IsIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (threeCellPairMap γ i) R 3) :=
    (attachCells γ).isIso_sigmaDesc_singularHomologyMap
      (isClosedEmbedding_twoCellIncl γ).isEmbedding R (attachCellsEquiv γ).symm (threeCellPairMap γ)
      fun i ↦ (threeCellPairMap_fst γ i).trans (attachCells_cell γ i).symm
  have h₂ := TwoCellAttachment.isIso_sigmaDesc_hurewicz_cellRelGenLoop R γ
  have hfac : (Sigma.desc fun i ↦ TopPair.singularHomologyMap (threeCellPairMap γ i) R 3) ≫
      (triple γ).singularHomologyδ R 3 2 rfl =
        Limits.Sigma.map (fun _ ↦ (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom) ≫
          Sigma.desc fun i ↦ RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    have h {B B' C : A} (f : B ⟶ B') (g : ι → (B' ⟶ C)) :
        Sigma.ι (fun _ ↦ B) i ≫ Limits.Sigma.map (fun _ ↦ f) ≫ Sigma.desc g = f ≫ g i := by
      simp
    -- The degrees `1 + 2` and `3`, and the two forms of the pair `(Y, X)` (`innerPair_obj_triple`),
    -- agree only up to unfolding, so the equations are composed as terms.
    exact (Sigma.ι_comp_desc_assoc _ _ _).trans <|
      (singularHomologyMap_threeCellPairMap_comp_singularHomologyδ R γ i).trans
        (h (singularHomologyDiskBoundaryPairHurewiczIso.{w} 1 R).hom fun i ↦
          RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i)).symm
  have : IsIso ((Sigma.desc fun i ↦ TopPair.singularHomologyMap (threeCellPairMap γ i) R 3) ≫
      (triple γ).singularHomologyδ R 3 2 rfl) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left
    (Sigma.desc fun i ↦ TopPair.singularHomologyMap (threeCellPairMap γ i) R 3)
    ((triple γ).singularHomologyδ R 3 2 rfl)

/-- **The relative homology `Hₙ(X⁺, X; R)` of the plus construction vanishes** in every degree,
since the 3-cells cancel the 2-cells. -/
theorem isZero_singularHomology_topPairOf_incl [T2Space X]
    [HasExactColimitsOfShape (Discrete ι) A] (n : ℕ) :
    IsZero ((TopPair.of (TopCat.ofHom (incl γ))
      (isClosedEmbedding_incl γ).isEmbedding).singularHomology R n) := by
  rw [← totalPair_obj_triple]
  have hδ := isIso_singularHomologyδ_triple R γ
  -- By definition, the inner and outer pairs of `triple γ` are those of the two cell attachments.
  have h₂ {k : ℕ} (hk : k ≠ 2) :
      IsZero ((TopTriple.innerPair.obj (triple γ)).singularHomology R k) :=
    (TwoCellAttachment.attachCells γ).isZero_singularHomology_topPairOf_of_ne _ R
      (TwoCellAttachment.attachCellsEquiv γ).symm hk
  have h₃ {k : ℕ} (hk : k ≠ 3) :
      IsZero ((TopTriple.outerPair.obj (triple γ)).singularHomology R k) :=
    (attachCells γ).isZero_singularHomology_topPairOf_of_ne _ R (attachCellsEquiv γ).symm hk
  refine ((triple γ).singularHomology_exact_total R n).isZero_X₂ ?_ ?_
  · obtain rfl | hn := eq_or_ne n 2
    · exact (cancel_epi ((triple γ).singularHomologyδ R 3 2 rfl)).1
        (((triple γ).singularHomologyδ_comp R 3 2 rfl).trans comp_zero.symm)
    · exact (h₂ hn).eq_of_src _ _
  · obtain rfl | hn := eq_or_ne n 3
    · exact (cancel_mono ((triple γ).singularHomologyδ R 3 2 rfl)).1
        (((triple γ).comp_singularHomologyδ R 3 2 rfl).trans zero_comp.symm)
    · exact (h₃ hn).eq_of_tgt _ _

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
