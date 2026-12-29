/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.PlusConstruction.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz
import TauCeti.AlgebraicTopology.Cellular.AttachCells
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.TwoCellAttachment
import TauCeti.AlgebraicTopology.Singular.Triple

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
coefficients in local systems on `X⁺`, which is not proved here.

## Main results

* `TauCeti.PlusConstruction.isIso_singularHomologyMap_incl`: `X → X⁺` induces isomorphisms on
  singular homology.
* `TauCeti.PlusConstruction.isZero_singularHomology`: `Hₙ(X⁺, X; R) = 0`.
* `TauCeti.PlusConstruction.hurewicz_attachingSphere`: the attaching sphere of a 3-cell has the same
  class in `H₂(Y, X; R)` as its 2-cell.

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
lemma hurewicz_attachingSphere (i : ι) :
    GenLoop.hurewicz R (attachingSphere γ i) ≫
        (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2 =
      RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
  obtain ⟨c, hc, h⟩ := exists_ofHomotopyGroup_attachingSphere_mul_eq γ i
  have h' := congrArg (RelHomotopyGroup.hurewicz R 1) h
  rw [RelHomotopyGroup.hurewicz_mul, RelHomotopyGroup.hurewicz_eq_zero_of_mem_commutator R 0 hc,
    add_zero, RelHomotopyGroup.hurewicz_mk, RelHomotopyGroup.hurewicz_ofHomotopyGroup] at h'
  refine Eq.trans ?_ h'
  exact congrArg (· ≫ (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2) <|
    (HomotopyGroup.hurewicz_mk R 1 _).symm.trans (congrArg (HomotopyGroup.hurewicz R 1)
      ((HomotopyGroup.congrEquiv (finSuccEquiv 1)).symm_apply_apply ⟦attachingSphere γ i⟧)).symm

/-- The triple `X ⊆ Y ⊆ Z` of the plus construction `Z`, where `Y` is `X` with the 2-cells
attached. -/
private abbrev triple : TopTriple.{w} :=
  .of (TopCat.ofHom (TwoCellAttachment.incl γ)) (TopCat.ofHom (twoCellIncl γ))
    TwoCellAttachment.isClosedEmbedding_incl.isEmbedding
    (isClosedEmbedding_twoCellIncl γ).isEmbedding

/-- The `i`-th 3-cell as a map of pairs `(D³, S²) ⟶ (Z, Y)`. -/
private def cellPairMap (i : ι) :
    diskBoundaryPair.{w} 3 ⟶ TopTriple.outerPair.obj (triple γ) :=
  TopPair.ofHom (threeCell γ i) (attachingMap γ i) (attachingMap_comp_twoCellIncl γ i)

/-- The identification `H₃(D³, S²; R) ≅ H₂(S²; R) ≅ R` by the connecting morphism and the Hurewicz
class of the tautological generalized loop of `S²`. -/
private def diskGeneratorIso : (diskBoundaryPair.{w} 3).singularHomology R 3 ≅ R :=
  have : IsIso ((diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl) := by
    have : IsIso ((reducedSingularHomologyι R 2).app (TopCat.diskBoundary.{w} 3)) := by
      rw [reducedSingularHomologyι_succ_app]
      infer_instance
    rw [← isIso_comp_left_iff (singularHomologyDiskBoundaryPairIso R 3).inv,
      singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ]
    exact IsIso.comp_isIso' inferInstance this
  have : IsIso (GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2)) :=
    isIso_hurewicz_diskBoundaryGenLoop.{w} 1 R
  asIso ((diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl) ≪≫
    (asIso (GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2))).symm

private lemma diskGeneratorIso_hom_comp_hurewicz :
    (diskGeneratorIso.{w} R).hom ≫ GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2) =
      (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl := by
  have : IsIso (GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2)) :=
    isIso_hurewicz_diskBoundaryGenLoop.{w} 1 R
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (IsIso.inv_hom_id (GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2)))).trans
      (Category.comp_id _)

/-- **Each 3-cell cancels its 2-cell**: the connecting morphism of the triple sends the class of the
`i`-th 3-cell to the relative Hurewicz class of the `i`-th 2-cell. -/
private lemma singularHomologyMap_cellPairMap_comp_singularHomologyδ (i : ι) :
    TopPair.singularHomologyMap (cellPairMap γ i) R 3 ≫ (triple γ).singularHomologyδ R 3 2 rfl =
      (diskGeneratorIso.{w} R).hom ≫
        RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
  let π := (TwoCellAttachment.basedPair γ).pair.singularHomologyπ R 2
  let φ := SSet.homologyMap (TopCat.toSSet.map (attachingMap γ i)) R 2
  have h : GenLoop.hurewicz R (attachingSphere γ i) =
      GenLoop.hurewicz R (diskBoundaryGenLoop.{w} 2) ≫ φ :=
    GenLoop.hurewicz_eq_hurewicz_diskBoundaryGenLoop_comp R (attachingSphere γ i)
  -- By naturality of the connecting morphism, both sides are `δ ≫ φ ≫ π`.
  have hl : TopPair.singularHomologyMap (cellPairMap γ i) R 3 ≫
      (TopTriple.outerPair.obj (triple γ)).singularHomologyδ R 3 2 rfl =
        (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ :=
    (TopPair.singularHomologyδ_naturality R (cellPairMap γ i) 3 2 rfl).symm
  have hr : (diskGeneratorIso.{w} R).hom ≫ GenLoop.hurewicz R (attachingSphere γ i) =
      (diskBoundaryPair.{w} 3).singularHomologyδ R 3 2 rfl ≫ φ := by
    rw [h, ← diskGeneratorIso_hom_comp_hurewicz]
    exact (Category.assoc _ _ _).symm
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ R 3 2 rfl,
    ← hurewicz_attachingSphere]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) (hl.trans hr.symm))).trans
    (Category.assoc _ _ _)

/-- The connecting morphism `H₃(Z, Y; R) ⟶ H₂(Y, X; R)` is an isomorphism, as it matches the bases
given by the 3-cells and the 2-cells. -/
private theorem isIso_singularHomologyδ [T2Space X] [HasExactColimitsOfShape (Discrete ι) A] :
    IsIso ((triple γ).singularHomologyδ R 3 2 rfl) := by
  have h₃ : IsIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellPairMap γ i) R 3) :=
    (attachCells γ).isIso_sigmaDesc_singularHomologyMap
      (isClosedEmbedding_twoCellIncl γ).isEmbedding R (attachCellsEquiv γ).symm (cellPairMap γ)
      fun i ↦ (attachCells_cell γ i).symm
  have h₂ := TwoCellAttachment.isIso_sigmaDesc_hurewicz_cellRelGenLoop R γ
  have hfac : (Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellPairMap γ i) R 3) ≫
      (triple γ).singularHomologyδ R 3 2 rfl =
        Limits.Sigma.map (fun _ ↦ (diskGeneratorIso.{w} R).hom) ≫
          Sigma.desc fun i ↦ RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    have h {B B' C : A} (f : B ⟶ B') (g : ι → (B' ⟶ C)) :
        Sigma.ι (fun _ ↦ B) i ≫ Limits.Sigma.map (fun _ ↦ f) ≫ Sigma.desc g = f ≫ g i := by
      simp
    exact (Sigma.ι_comp_desc_assoc _ _ _).trans <|
      (singularHomologyMap_cellPairMap_comp_singularHomologyδ R γ i).trans
        (h (diskGeneratorIso.{w} R).hom fun i ↦
          RelGenLoop.hurewicz R (TwoCellAttachment.cellRelGenLoop γ i)).symm
  have : IsIso ((Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellPairMap γ i) R 3) ≫
      (triple γ).singularHomologyδ R 3 2 rfl) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance h₂
  exact IsIso.of_isIso_comp_left
    (Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellPairMap γ i) R 3)
    ((triple γ).singularHomologyδ R 3 2 rfl)

/-- The relative homology of `(Z, X)` vanishes, since the 3-cells cancel the 2-cells. -/
private theorem isZero_singularHomology_totalPair [T2Space X]
    [HasExactColimitsOfShape (Discrete ι) A] (n : ℕ) :
    IsZero ((TopTriple.totalPair.obj (triple γ)).singularHomology R n) := by
  have hδ := isIso_singularHomologyδ R γ
  have h₂ {k : ℕ} (hk : k ≠ 2) :
      IsZero ((TopTriple.innerPair.obj (triple γ)).singularHomology R k) :=
    (TwoCellAttachment.attachCells γ).isZero_singularHomology_of_ne _ R
      (TwoCellAttachment.attachCellsEquiv γ).symm hk
  have h₃ {k : ℕ} (hk : k ≠ 3) :
      IsZero ((TopTriple.outerPair.obj (triple γ)).singularHomology R k) :=
    (attachCells γ).isZero_singularHomology_of_ne _ R (attachCellsEquiv γ).symm hk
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
  rw [← twoCellIncl_comp_incl, TopCat.ofHom_comp]
  exact (TopTriple.totalPair.obj (triple γ)).isIso_homologyMap_map_of_isZero R
    (isZero_singularHomology_totalPair R γ (n + 1)) (isZero_singularHomology_totalPair R γ n)

/-- The relative homology `Hₙ(X⁺, X; R)` of the plus construction vanishes in every degree. -/
theorem isZero_singularHomology [T2Space X] [HasExactColimitsOfShape (Discrete ι) A] (n : ℕ) :
    IsZero ((TopPair.of (TopCat.ofHom (incl γ))
      (isClosedEmbedding_incl γ).isEmbedding).singularHomology R n) := by
  have h (k : ℕ) := isIso_singularHomologyMap_incl R γ k
  cases n with
  | zero => exact TopPair.isZero_singularHomology_zero_of_epi _ R (h 0).epi_of_iso
  | succ n =>
    exact TopPair.isZero_singularHomology_of_epi_of_mono _ R rfl (h (n + 1)).epi_of_iso
      (h n).mono_of_iso

end PlusConstruction

end TauCeti
