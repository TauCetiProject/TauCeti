/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# Representing chain systems of oriented fundamental classes

Let `M x y` be compact Hausdorff spaces, indexed by pairs of elements of a finite set `P` graded by
`ind`, each containing an oriented manifold `N x y` of dimension `ind x - ind y - 1` as an open
subset whose complement `∂M x y` is collared, such as the compactified trajectory spaces of a Morse
function with their orientations. Their relative fundamental classes `[M x y, ∂M x y]`, read in
integral normalized cubical homology (`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`),
are represented by a twisting chain system
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`) as soon as, on the
interior of each face `M x z × M z y` of the boundary `∂M x y`, a closed manifold glued along the
composition maps, the product orientation of `N x z × N z y` is `(-1) ^ (ind x - ind z)` times the
boundary orientation of `∂M x y` (`TauCeti.HomologicalOrientation.boundary`). The fundamental
chains relative to the boundary can then be chosen so that the boundary of each is the signed sum
of the cross products of the fundamental chains of its faces, with integral coefficients.

With coefficients in a ring whose only unit is `1`, such as `ZMod 2`, no orientations enter and the
face condition is automatic
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`). Over `ℤ` this file
discharges the face condition of `TauCeti.TwistingChainSystem.exists_isRepresenting_of_faces` at
each interior point `a` of a face, in the local homology of `∂M x y` at `a` read with integral
singular homology:

* the cross product of the relative fundamental classes of the two factors, carried along the face
  map, is the local orientation of the product orientation
  (`TauCeti.HomologicalOrientation.coe_prod_apply`) carried along the face map, since the Künneth
  map is natural and each relative fundamental class restricts to the local orientation at an
  interior point
  (`TauCeti.HomologicalOrientation.localHomologyRestriction_uliftInt_fundamentalClassRel`);
* the image of the boundary `∂[M x y, ∂M x y]` is the local orientation of the boundary orientation
  (`TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`).

The same discharge gives the other chain systems built on twisting chain systems, as in the
`ZMod 2` case of `TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem`.
Over two representing twisting chain systems, the integral relative fundamental classes of the
compactified spaces of continuation trajectories are represented by a continuation chain system
when the left faces `M x z × N z y` carry the boundary orientation and the right faces
`N x w × M' w y` carry `(-1) ^ (ind x - indQ w - 1)` times it
(`TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`). The integral
relative fundamental classes of the compactified unstable manifolds are represented by a cell chain
system when the faces `M x y × U y` carry the boundary orientation
(`TauCeti.CellChainSystem.exists_isRepresenting_of_boundaryOrientation`). For the spaces of
trajectories of a one-parameter family of homotopies there are, besides the faces, the two ends,
the spaces of continuation trajectories of the homotopies at the ends of the family. An end carries
no cross product: its relative fundamental class, carried into the boundary, is the local
orientation of its own orientation, which must be `-1` times the boundary orientation on the first
end and the boundary orientation on the second
(`TauCeti.HomologicalOrientation.end_eq_negOnePow_smul_boundary`,
`TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_boundaryOrientation`).

The same discharge gives a single fundamental chain glued from product faces: if the signed sum of
the cross products of fundamental chains of the faces of a compact space `X`, with an oriented
open manifold and collared complement, is a cycle, it bounds a chain representing `[X, ∂X]`
(`TauCeti.HomologicalOrientation.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces`).
There the hypothesis that each face map carries the boundary of its source off the interior of its
face is proved rather than assumed (`TauCeti.mapsTo_prodSubspace_compl_preimage_range`).

## Main results

* `TauCeti.HomologicalOrientation.face_eq_negOnePow_smul_boundary`: the face condition at an
  interior point of a single face, when the product orientation along the face map is a sign
  times the boundary orientation.
* `TauCeti.HomologicalOrientation.end_eq_negOnePow_smul_boundary`: the end condition at an interior
  point of an end, when the orientation of the end along its inclusion is a sign times the boundary
  orientation.
* `TauCeti.HomologicalOrientation.face_eq_boundary`,
  `TauCeti.HomologicalOrientation.end_eq_boundary`: the same conditions when there is no sign.
* `TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`: integral
  representing twisting chain systems of the relative fundamental classes exist when the boundary
  orientation of each face is `(-1) ^ (ind x - ind z)` times its product orientation.
* `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation`,
  `TauCeti.ParametrizedChainSystem.exists_isRepresenting_of_boundaryOrientation`,
  `TauCeti.CellChainSystem.exists_isRepresenting_of_boundaryOrientation`: so do integral
  representing continuation, parametrized and cell chain systems, under the corresponding
  comparisons of the face orientations with the boundary orientations.
* `TauCeti.mapsTo_prodSubspace_compl_preimage_range`: a face map which is an open embedding on the
  product of the interiors carries the boundary of the product off the interior of its face.
* `TauCeti.HomologicalOrientation.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces`:
  a cycle glued from the signed cross products of fundamental chains of product faces, whose
  product orientations are the boundary orientation up to the same signs, bounds a chain
  representing the relative fundamental class.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and the
  orientation relation (5.11), the representing chain systems of compactified trajectory spaces
  with orientations; Chapter 6, the fundamental chains of the spaces of continuation trajectories
  and of their one-parameter families; Chapter 7, the Latour cells.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), Lemma 2.2, the representing chain systems over `ℤ/2`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Module TopPair HomologicalComplex MonoidalCategory
open scoped TensorProduct

namespace TauCeti

namespace HomologicalOrientation

/-- The interior `ι(M)` is the complement of the boundary `X ∖ ι(M)`, the image of its inclusion. -/
private lemma range_eq_compl_range_subtypeVal {X M : Type*} (ι : M → X) :
    range ι = (range (Subtype.val : ↥(range ι)ᶜ → X))ᶜ := by
  rw [Subtype.range_coe, compl_compl]

/-- The image of the boundary `∂[X, ∂X]` of the cubical relative fundamental class in the local
cubical homology of `∂X` at `z` is the local orientation of the boundary orientation at `z`, read
with coefficients `ℤ` and carried to cubical homology by the cubical–singular comparison. -/
private theorem homologyMap_cubicalHomologyδ_cubicalFundamentalClassRel
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {N : Type} [TopologicalSpace N]
    [T2Space N] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N] {n m : ℕ} (o : HomologicalOrientation N F n) (hn : finrank ℝ F = n)
    {ι : N → X} (hι : IsOpenEmbedding ι) (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X))
    (hnm : m + 1 = n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range ι)ᶜ] (z : ↥(range ι)ᶜ) :
    (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
        (TopPair.ofSubset ({z}ᶜ : Set ↥(range ι)ᶜ)).map)) m).hom
      (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n m hnm).hom
        (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol)) =
      (TopPair.singularCubicalHomologyIso ℤ
        (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m).hom.hom
        ((TopPair.uliftIntSingularHomologyIso
          (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m).hom
          (o.boundary hn hι (range_eq_compl_range_subtypeVal ι) hcol hnm (F := E) z).val) := by
  have hδ := o.uliftIntSingularHomologyIso_hom_coe_boundary_apply hn hι
    (range_eq_compl_range_subtypeVal ι) hcol hnm (F := E) z
  -- The cubical–singular comparison commutes with the connecting morphism and with the map to the
  -- local homology at `z`.
  have e₁ := congr(($(TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv ℤ
    (TopPair.ofSubset (X := TopCat.of ↥(range ι)ᶜ) {z}ᶜ) m)).hom
      (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n m hnm).hom
        (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol)))
  have e₂ := congr(($(TopPair.singularCubicalHomologyIso_inv_singularHomologyδ ℤ
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) n m hnm)).hom
      (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [singularCubicalHomologyIso_inv_cubicalFundamentalClassRel] at e₂
  apply (TopPair.singularCubicalHomologyIso ℤ
    (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m).toLinearEquiv.symm.injective
  simp only [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom, Iso.hom_inv_id_apply]
  refine e₁.trans ?_
  exact (hδ.trans ((singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).trans
    (congrArg _ e₂))).symm


section Face

variable {X₁ X₂ N₁ N₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace N₁]
  [TopologicalSpace N₂] [TopologicalSpace Y] [T2Space X₁] [T2Space X₂] [CompactSpace X₁]
  [CompactSpace X₂] [T2Space N₁] [T2Space N₂] [T1Space Y]
  {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [ChartedSpace F₁ N₁] [ChartedSpace F₂ N₂] {p q : ℕ}
  (o₁ : HomologicalOrientation N₁ F₁ p) (o₂ : HomologicalOrientation N₂ F₂ q)
  (hp : finrank ℝ F₁ = p) (hq : finrank ℝ F₂ = q)
  {ι₁ : N₁ → X₁} {ι₂ : N₂ → X₂} (hι₁ : IsOpenEmbedding ι₁) (hι₂ : IsOpenEmbedding ι₂)
  (hcol₁ : IsCollared (Subtype.val : ↥(range ι₁)ᶜ → X₁))
  (hcol₂ : IsCollared (Subtype.val : ↥(range ι₂)ᶜ → X₂))

omit [TopologicalSpace X₁] [TopologicalSpace X₂] [T2Space X₁] [T2Space X₂] [CompactSpace X₁]
  [CompactSpace X₂] [T2Space N₁] [T2Space N₂] in
/-- Read with coefficients `ℤ`, the local cross product of two local classes at `r`, carried to the
local homology of `Y` at `φ r` by an open embedding `φ : N₁ × N₂ → Y`, is the image under `φ` of
their Künneth class. -/
private theorem localHomologyCross_comp_localHomologyIsoOfIsOpenEmbedding_hom_comp_uliftInt
    {φ : N₁ × N₂ → Y} (hφ : IsOpenEmbedding φ) (r : N₁ × N₂)
    (hmφ : MapsTo (TopCat.ofHom ⟨φ, hφ.continuous⟩ : TopCat.of (N₁ × N₂) ⟶ TopCat.of Y)
      ({r}ᶜ : Set (N₁ × N₂)) ({φ r}ᶜ : Set Y)) :
    localHomologyCross {r.1} {r.2} p q ≫
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (p + q) ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (p + q)).hom ≫
      (TopPair.uliftIntSingularHomologyIso _ (p + q)).hom =
      ((TopPair.uliftIntSingularHomologyIso _ p).hom ⊗ₘ
        (TopPair.uliftIntSingularHomologyIso _ q).hom) ≫
      GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (ofSubset ({r.1}ᶜ : Set (TopCat.of N₁))).singularHomology (ModuleCat.of ℤ ℤ) p)
        (fun q ↦ (ofSubset ({r.2}ᶜ : Set (TopCat.of N₂))).singularHomology (ModuleCat.of ℤ ℤ) q)
        p q (p + q) rfl ≫
      singularHomologyKunnethPair ℤ ({r.1}ᶜ : Set (TopCat.of N₁)) ({r.2}ᶜ : Set (TopCat.of N₂))
        (p + q) ≫
      TopPair.singularHomologyMap (prodPairIso {r.1} {r.2}).hom (ModuleCat.of ℤ ℤ) (p + q) ≫
      localHomologyRestriction (ModuleCat.of ℤ ℤ) singleton_prod_singleton.ge (p + q) ≫
      TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom ⟨φ, hφ.continuous⟩) hmφ)
        (ModuleCat.of ℤ ℤ) (p + q) := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_def,
    localHomologyRestriction_def, localHomologyRestriction_def,
    TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom_assoc,
    localHomologyCross_comp_uliftIntSingularHomologyIso_hom_assoc]

omit [TopologicalSpace Y] [T1Space Y] in
/-- Read with coefficients `ℤ`, the singular Künneth class of the restrictions of two relative
fundamental classes to interior points `ι₁ r.1` and `ι₂ r.2` is the image under `ι₁ × ι₂` of the
Künneth class of the local orientations at `r.1` and `r.2`. -/
private theorem singularHomologyKunnethPair_localHomologyRestriction_uliftInt_fundamentalClassRel
    (r : N₁ × N₂)
    (hm₁ : MapsTo (TopCat.ofHom ⟨ι₁, hι₁.continuous⟩ : TopCat.of N₁ ⟶ TopCat.of X₁)
      ({r.1}ᶜ : Set N₁) ({ι₁ r.1}ᶜ : Set X₁))
    (hm₂ : MapsTo (TopCat.ofHom ⟨ι₂, hι₂.continuous⟩ : TopCat.of N₂ ⟶ TopCat.of X₂)
      ({r.2}ᶜ : Set N₂) ({ι₂ r.2}ᶜ : Set X₂)) :
    (GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (ofSubset ({ι₁ r.1}ᶜ : Set (TopCat.of X₁))).singularHomology (ModuleCat.of ℤ ℤ) p)
        (fun q ↦ (ofSubset ({ι₂ r.2}ᶜ : Set (TopCat.of X₂))).singularHomology (ModuleCat.of ℤ ℤ) q)
        p q (p + q) rfl ≫
      singularHomologyKunnethPair ℤ ({ι₁ r.1}ᶜ : Set (TopCat.of X₁))
        ({ι₂ r.2}ᶜ : Set (TopCat.of X₂)) (p + q)).hom
      (localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self r.1)) p
          ((TopPair.uliftIntSingularHomologyIso _ p).hom
            (o₁.fundamentalClassRel hp hι₁ (range_eq_compl_range_subtypeVal ι₁) hcol₁)) ⊗ₜ
        localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self r.2)) q
          ((TopPair.uliftIntSingularHomologyIso _ q).hom
            (o₂.fundamentalClassRel hq hι₂ (range_eq_compl_range_subtypeVal ι₂) hcol₂))) =
      (TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom ⟨ι₁, hι₁.continuous⟩ ⊗ₘ
          TopCat.ofHom ⟨ι₂, hι₂.continuous⟩) (TopCat.mapsTo_tensorHom_preimage_union _ _ hm₁ hm₂))
          (ModuleCat.of ℤ ℤ) (p + q)).hom
        ((GradedObject.Monoidal.ιTensorObj
          (fun p ↦ (ofSubset ({r.1}ᶜ : Set (TopCat.of N₁))).singularHomology (ModuleCat.of ℤ ℤ) p)
          (fun q ↦ (ofSubset ({r.2}ᶜ : Set (TopCat.of N₂))).singularHomology (ModuleCat.of ℤ ℤ) q)
          p q (p + q) rfl ≫ singularHomologyKunnethPair ℤ ({r.1}ᶜ : Set (TopCat.of N₁))
            ({r.2}ᶜ : Set (TopCat.of N₂)) (p + q)).hom
          ((TopPair.uliftIntSingularHomologyIso _ p).hom (o₁ r.1).val ⊗ₜ
            (TopPair.uliftIntSingularHomologyIso _ q).hom (o₂ r.2).val)) := by
  rw [o₁.localHomologyRestriction_uliftInt_fundamentalClassRel hp hι₁
      (range_eq_compl_range_subtypeVal ι₁) hcol₁ r.1,
    o₂.localHomologyRestriction_uliftInt_fundamentalClassRel hq hι₂
      (range_eq_compl_range_subtypeVal ι₂) hcol₂ r.2]
  -- The Künneth map is natural in the maps `ι₁` and `ι₂` of local pairs.
  have hK := GradedObject.Monoidal.ιTensorObj
      (fun p ↦ (ofSubset ({r.1}ᶜ : Set (TopCat.of N₁))).singularHomology (ModuleCat.of ℤ ℤ) p)
      (fun q ↦ (ofSubset ({r.2}ᶜ : Set (TopCat.of N₂))).singularHomology (ModuleCat.of ℤ ℤ) q)
      p q (p + q) rfl ≫=
    singularHomologyKunnethPair_naturality ℤ _ _ _ _ hm₁ hm₂ (p + q)
  rw [GradedObject.Monoidal.ι_tensorHom_assoc] at hK
  have hK' := congr(($hK).hom ((TopPair.uliftIntSingularHomologyIso _ p).hom (o₁ r.1).val ⊗ₜ
    (TopPair.uliftIntSingularHomologyIso _ q).hom (o₂ r.2).val))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hK'
  rw [localHomologyMap_def, localHomologyMap_def]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact hK'

/-- **The cross product of two relative fundamental classes at an interior point of a face, with
coefficients `ℤ`.** Let `g : X₁ × X₂ → Y` be an open embedding `φ` on `N₁ × N₂`, sending every
point other than `(ι₁ r.1, ι₂ r.2)` off `g (ι₁ r.1, ι₂ r.2)`. The singular Künneth class of the
restrictions of the two relative fundamental classes to the local homology at `ι₁ r.1` and at
`ι₂ r.2`, carried by `g`, is the image under `φ` of the local orientation of the product orientation
at `r` (`TauCeti.HomologicalOrientation.coe_prod_apply`). -/
private theorem singularHomologyMap_singularHomologyKunnethPair_fundamentalClassRel
    (g : C(X₁ × X₂, Y)) (hφ : IsOpenEmbedding fun r : N₁ × N₂ ↦ g (ι₁ r.1, ι₂ r.2))
    (r : N₁ × N₂)
    (h : MapsTo (TopCat.ofHom g : TopCat.of X₁ ⊗ TopCat.of X₂ ⟶ TopCat.of Y)
      (CartesianMonoidalCategory.fst (TopCat.of X₁) (TopCat.of X₂) ⁻¹' ({ι₁ r.1}ᶜ : Set X₁) ∪
        CartesianMonoidalCategory.snd (TopCat.of X₁) (TopCat.of X₂) ⁻¹' ({ι₂ r.2}ᶜ : Set X₂))
      {g (ι₁ r.1, ι₂ r.2)}ᶜ) :
    (TopPair.singularHomologyMap (ofSubsetMap (X := TopCat.of X₁ ⊗ TopCat.of X₂)
        (TopCat.ofHom g) h) (ModuleCat.of ℤ ℤ) (p + q)).hom
      ((GradedObject.Monoidal.ιTensorObj
          (fun p ↦ (ofSubset ({ι₁ r.1}ᶜ : Set (TopCat.of X₁))).singularHomology
            (ModuleCat.of ℤ ℤ) p)
          (fun q ↦ (ofSubset ({ι₂ r.2}ᶜ : Set (TopCat.of X₂))).singularHomology
            (ModuleCat.of ℤ ℤ) q) p q (p + q) rfl ≫
        singularHomologyKunnethPair ℤ ({ι₁ r.1}ᶜ : Set (TopCat.of X₁))
          ({ι₂ r.2}ᶜ : Set (TopCat.of X₂)) (p + q)).hom
        (localHomologyRestriction (ModuleCat.of ℤ ℤ)
            (singleton_subset_iff.2 (mem_range_self r.1)) p
            ((TopPair.uliftIntSingularHomologyIso _ p).hom
              (o₁.fundamentalClassRel hp hι₁ (range_eq_compl_range_subtypeVal ι₁) hcol₁)) ⊗ₜ
          localHomologyRestriction (ModuleCat.of ℤ ℤ)
            (singleton_subset_iff.2 (mem_range_self r.2)) q
            ((TopPair.uliftIntSingularHomologyIso _ q).hom
              (o₂.fundamentalClassRel hq hι₂ (range_eq_compl_range_subtypeVal ι₂) hcol₂)))) =
      (TopPair.uliftIntSingularHomologyIso (ofSubset (X := TopCat.of Y) {g (ι₁ r.1, ι₂ r.2)}ᶜ)
        (p + q)).hom ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
          (p + q)).hom (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
            singleton_prod_singleton.ge (p + q)
            (localHomologyCross {r.1} {r.2} p q ((o₁ r.1).val ⊗ₜ (o₂ r.2).val)))) := by
  have hm₁ : MapsTo (TopCat.ofHom ⟨ι₁, hι₁.continuous⟩ : TopCat.of N₁ ⟶ TopCat.of X₁)
      ({r.1}ᶜ : Set N₁) ({ι₁ r.1}ᶜ : Set X₁) := fun z hz hz' ↦ hz (hι₁.injective hz')
  have hm₂ : MapsTo (TopCat.ofHom ⟨ι₂, hι₂.continuous⟩ : TopCat.of N₂ ⟶ TopCat.of X₂)
      ({r.2}ᶜ : Set N₂) ({ι₂ r.2}ᶜ : Set X₂) := fun z hz hz' ↦ hz (hι₂.injective hz')
  rw [singularHomologyKunnethPair_localHomologyRestriction_uliftInt_fundamentalClassRel o₁ o₂ hp
    hq hι₁ hι₂ hcol₁ hcol₂ r hm₁ hm₂]
  have hmφ : MapsTo (TopCat.ofHom ⟨fun r : N₁ × N₂ ↦ g (ι₁ r.1, ι₂ r.2), hφ.continuous⟩ :
      TopCat.of (N₁ × N₂) ⟶ TopCat.of Y) ({r}ᶜ : Set (N₁ × N₂)) ({g (ι₁ r.1, ι₂ r.2)}ᶜ : Set Y) :=
    fun _ hz hz' ↦ hz (hφ.injective hz')
  -- Read with coefficients `ℤ`, the transported product orientation is the image of the Künneth
  -- class of the two local orientations under the face map.
  have hR' := congr(($(localHomologyCross_comp_localHomologyIsoOfIsOpenEmbedding_hom_comp_uliftInt
    hφ r hmφ)).hom ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hR'
  refine Eq.trans ?_ hR'.symm
  -- Both sides are the Künneth class of the local orientations carried along the same map of
  -- pairs, whose ambient map is `r ↦ g (ι₁ r.1, ι₂ r.2)`.
  have hM : TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom ⟨ι₁, hι₁.continuous⟩ ⊗ₘ
        TopCat.ofHom ⟨ι₂, hι₂.continuous⟩) (TopCat.mapsTo_tensorHom_preimage_union _ _ hm₁ hm₂))
        (ModuleCat.of ℤ ℤ) (p + q) ≫
      TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom g) h) (ModuleCat.of ℤ ℤ) (p + q) =
      TopPair.singularHomologyMap (prodPairIso {r.1} {r.2}).hom (ModuleCat.of ℤ ℤ) (p + q) ≫
      localHomologyRestriction (ModuleCat.of ℤ ℤ) singleton_prod_singleton.ge (p + q) ≫
      TopPair.singularHomologyMap (ofSubsetMap (TopCat.ofHom ⟨_, hφ.continuous⟩) hmφ)
        (ModuleCat.of ℤ ℤ) (p + q) := by
    rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp]
    -- The composite on the left is only well typed up to unfolding the ambient space `X₁ ⊗ X₂`
    -- of the product pair, so it is folded by `erw`.
    erw [← TopPair.singularHomologyMap_comp]
    exact congrArg (TopPair.singularHomologyMap · _ _) (TopPair.hom_ext_of_fst _ (by
      simp only [Hom.fst_comp, ofSubsetMap_fst, prodPairIso_hom_fst]
      -- `simp` leaves the composite on the left, typed through the product pair, and the identity
      -- of `N₁ × N₂` on the right: `Hom.fst_comp` and `ofSubsetMap_fst` only match them up to
      -- unfolding these ambient spaces, so they are applied by `erw`.
      erw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst]
      -- Both sides are now `r ↦ g (ι₁ r.1, ι₂ r.2)`, one through `ι₁ ⊗ ι₂` and `g`, the other
      -- through `Homeomorph.refl` and the identity, equal pointwise by unfolding.
      ext z
      rfl))
  exact congr(($hM).hom ((GradedObject.Monoidal.ιTensorObj
      (fun p ↦ (ofSubset ({r.1}ᶜ : Set (TopCat.of N₁))).singularHomology (ModuleCat.of ℤ ℤ) p)
      (fun q ↦ (ofSubset ({r.2}ᶜ : Set (TopCat.of N₂))).singularHomology (ModuleCat.of ℤ ℤ) q)
      p q (p + q) rfl ≫ singularHomologyKunnethPair ℤ ({r.1}ᶜ : Set (TopCat.of N₁))
        ({r.2}ᶜ : Set (TopCat.of N₂)) (p + q)).hom
      ((TopPair.uliftIntSingularHomologyIso _ p).hom (o₁ r.1).val ⊗ₜ
        (TopPair.uliftIntSingularHomologyIso _ q).hom (o₂ r.2).val)))

/-- **The face condition at an interior point of a face, from orientations.** Let `X₁`, `X₂` and
`X` be compact Hausdorff spaces containing oriented manifolds `N₁`, `N₂` and `N`, of dimensions
`p`, `q` and `n = p + q + 1`, as open subsets with collared complements, and let `∂X` be a
manifold of dimension `m = p + q`. Let the face map `f : X₁ × X₂ → ∂X` be an open embedding `φ` on
`N₁ × N₂`, along which the product orientation is `(-1) ^ e` times the boundary orientation. Then
at a point `a` of the interior of the face, the cross product of the cubical relative fundamental
classes of `X₁` and `X₂`, carried by `f` to the local homology of `∂X` at `a`, is `(-1) ^ e` times
the image of the boundary of the cubical relative fundamental class of `X`. -/
theorem face_eq_negOnePow_smul_boundary (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {N : Type} [TopologicalSpace N] [T2Space N] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N] {n m : ℕ}
    (o : HomologicalOrientation N F n) (hn : finrank ℝ F = n) {ι : N → X} (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X)) (hnm : m + 1 = n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range ι)ᶜ] (hpq : p + q = m)
    (f : C(X₁ × X₂, X)) (hf : ∀ r, f r ∈ (range ι)ᶜ)
    (hφ : IsOpenEmbedding fun r : N₁ × N₂ ↦ f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))
    (e : ℤ)
    (hor : ∀ r : N₁ × N₂, (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
        (p + q)).hom (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          singleton_prod_singleton.ge (p + q)
          (localHomologyCross {r.1} {r.2} p q ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))) =
      e.negOnePow • (o.boundary hn hι (by rw [Subtype.range_coe, compl_compl]) hcol (m := p + q)
        (by omega) (F := E) (f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))).val)
    {a : ↥(range ι)ᶜ} (ha : (a : X) ∈ range fun r : N₁ × N₂ ↦ f (ι₁ r.1, ι₂ r.2))
    (h : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).fst ⊗
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))).fst)) (f.codRestrict (range ι)ᶜ hf))
      ((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).prodSubspace
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))))
      ({a}ᶜ : Set ↥(range ι)ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ h)) m).hom
        ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ
          (TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁)))
            (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂)))) m).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ hpq ≫ cubicalHomologyKunnethPair ℤ _ _ _).hom
            (o₁.cubicalFundamentalClassRel hp hι₁ (by rw [Subtype.range_coe, compl_compl])
                hcol₁ ⊗ₜ
              o₂.cubicalFundamentalClassRel hq hι₂ (by rw [Subtype.range_coe, compl_compl])
                hcol₂))) =
      e.negOnePow • (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range ι)ᶜ)).map)) m).hom
        (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n m hnm).hom
          (o.cubicalFundamentalClassRel hn hι (by rw [Subtype.range_coe, compl_compl]) hcol)) := by
  subst hpq
  obtain ⟨r, hr⟩ := ha
  obtain rfl : a = f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2) :=
    Subtype.ext (hr.symm.trans (ContinuousMap.coe_codRestrict_apply _ _ _ _).symm)
  -- Compare both sides in singular local homology with coefficients `ℤ`.
  apply (TopPair.singularCubicalHomologyIso ℤ (TopPair.ofSubset (X := TopCat.of ↥(range ι)ᶜ)
    {f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2)}ᶜ) (p + q)).toLinearEquiv.symm.injective
  -- The cross product of the two relative fundamental classes is the transported product
  -- orientation, which is `(-1) ^ e` times the boundary orientation by hypothesis.
  have hL :=
    singularCubicalHomologyIso_inv_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair
      (k := ℤ) (X₁ := TopCat.of X₁) (X₂ := TopCat.of X₂) (j₁ := ι₁) (j₂ := ι₂) rfl
      (o₁.cubicalFundamentalClassRel hp hι₁ (range_eq_compl_range_subtypeVal ι₁) hcol₁)
      (o₂.cubicalFundamentalClassRel hq hι₂ (range_eq_compl_range_subtypeVal ι₂) hcol₂)
      (f.codRestrict (range ι)ᶜ hf) hφ.injective r h
  rw [singularCubicalHomologyIso_inv_cubicalFundamentalClassRel,
    singularCubicalHomologyIso_inv_cubicalFundamentalClassRel] at hL
  have hR := singularHomologyMap_singularHomologyKunnethPair_fundamentalClassRel o₁ o₂ hp hq hι₁
    hι₂ hcol₁ hcol₂ (f.codRestrict (range ι)ᶜ hf) hφ r
    (mapsTo_compl_singleton_of_mapsTo_prodSubspace _ hφ.injective r h)
  rw [hor r] at hR
  simp only [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom, map_zsmul_unit]
  refine (hL.trans hR).trans ?_
  -- The boundary of the relative fundamental class of `X` is the boundary orientation.
  rw [map_zsmul_unit, homologyMap_cubicalHomologyδ_cubicalFundamentalClassRel (E := E),
    Iso.hom_inv_id_apply]

/-- **The face condition at an interior point of a face, from orientations, without a sign.** The
case `e = 0` of `TauCeti.HomologicalOrientation.face_eq_negOnePow_smul_boundary`: when the product
orientation of `N₁ × N₂` is the boundary orientation along `φ`, the cross product of the cubical
relative fundamental classes of `X₁` and `X₂`, carried by `f` to the local homology of `∂X` at `a`,
is the image of the boundary of the cubical relative fundamental class of `X`. -/
theorem face_eq_boundary (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {N : Type} [TopologicalSpace N] [T2Space N] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N] {n m : ℕ}
    (o : HomologicalOrientation N F n) (hn : finrank ℝ F = n) {ι : N → X} (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X)) (hnm : m + 1 = n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range ι)ᶜ] (hpq : p + q = m)
    (f : C(X₁ × X₂, X)) (hf : ∀ r, f r ∈ (range ι)ᶜ)
    (hφ : IsOpenEmbedding fun r : N₁ × N₂ ↦ f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))
    (hor : ∀ r : N₁ × N₂, (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
        (p + q)).hom (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          singleton_prod_singleton.ge (p + q)
          (localHomologyCross {r.1} {r.2} p q ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))) =
      (o.boundary hn hι (by rw [Subtype.range_coe, compl_compl]) hcol (m := p + q)
        (by omega) (F := E) (f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))).val)
    {a : ↥(range ι)ᶜ} (ha : (a : X) ∈ range fun r : N₁ × N₂ ↦ f (ι₁ r.1, ι₂ r.2))
    (h : MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).fst ⊗
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))).fst)) (f.codRestrict (range ι)ᶜ hf))
      ((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).prodSubspace
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))))
      ({a}ᶜ : Set ↥(range ι)ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ h)) m).hom
        ((homologyMap (TopPair.cubicalChainComplexProdComparison ℤ
          (TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁)))
            (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂)))) m).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ _ _ _ hpq ≫ cubicalHomologyKunnethPair ℤ _ _ _).hom
            (o₁.cubicalFundamentalClassRel hp hι₁ (by rw [Subtype.range_coe, compl_compl])
                hcol₁ ⊗ₜ
              o₂.cubicalFundamentalClassRel hq hι₂ (by rw [Subtype.range_coe, compl_compl])
                hcol₂))) =
      (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range ι)ᶜ)).map)) m).hom
        (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n m hnm).hom
          (o.cubicalFundamentalClassRel hn hι (by rw [Subtype.range_coe, compl_compl]) hcol)) := by
  simpa only [Int.negOnePow_zero, one_smul] using
    face_eq_negOnePow_smul_boundary o₁ o₂ hp hq hι₁ hι₂ hcol₁ hcol₂ X o hn hι hcol hnm hpq f hf hφ 0
      (fun r ↦ by simpa only [Int.negOnePow_zero, one_smul] using hor r) ha h

/-- **The end condition at an interior point of an end, from orientations.** Let `X₁` and `X` be
compact Hausdorff spaces containing oriented manifolds `N₁` and `N`, of dimensions `p` and
`n = p + 1`, as open subsets with collared complements, and let `∂X` be a manifold of dimension
`p`. Let the map `f : X₁ → ∂X` be an open embedding `φ` on `N₁`, along which the orientation of
`N₁` is `(-1) ^ e` times the boundary orientation. Then at a point `a` of the image of `N₁`, the
cubical relative fundamental class of `X₁`, carried by `f` to the local homology of `∂X` at `a`, is
`(-1) ^ e` times the image of the boundary of the cubical relative fundamental class of `X`. -/
theorem end_eq_negOnePow_smul_boundary (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {N : Type} [TopologicalSpace N] [T2Space N] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N] {n : ℕ}
    (o : HomologicalOrientation N F n) (hn : finrank ℝ F = n) {ι : N → X} (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X)) (hpn : p + 1 = n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range ι)ᶜ] (f : C(X₁, X)) (hf : ∀ r, f r ∈ (range ι)ᶜ)
    (hφ : IsOpenEmbedding fun r : N₁ ↦ f.codRestrict (range ι)ᶜ hf (ι₁ r)) (e : ℤ)
    (hor : ∀ r : N₁, (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r p).hom
        (o₁ r).val =
      e.negOnePow • (o.boundary hn hι (by rw [Subtype.range_coe, compl_compl]) hcol hpn (F := E)
        (f.codRestrict (range ι)ᶜ hf (ι₁ r))).val)
    {a : ↥(range ι)ᶜ} (ha : (a : X) ∈ range fun r : N₁ ↦ f (ι₁ r))
    (h : MapsTo (TopCat.ofHom (X := X₁) (f.codRestrict (range ι)ᶜ hf)) (range ι₁)ᶜ
      ({a}ᶜ : Set ↥(range ι)ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ h)) p).hom
        (o₁.cubicalFundamentalClassRel hp hι₁ (by rw [Subtype.range_coe, compl_compl]) hcol₁) =
      e.negOnePow • (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range ι)ᶜ)).map)) p).hom
        (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n p hpn).hom
          (o.cubicalFundamentalClassRel hn hι (by rw [Subtype.range_coe, compl_compl]) hcol)) := by
  obtain ⟨r, hr⟩ := ha
  obtain rfl : a = f.codRestrict (range ι)ᶜ hf (ι₁ r) :=
    Subtype.ext (hr.symm.trans (ContinuousMap.coe_codRestrict_apply _ _ _ _).symm)
  -- The boundary of the relative fundamental class of `X` is the boundary orientation, which is
  -- `(-1) ^ e` times the transported orientation of `N₁`.
  rw [homologyMap_cubicalHomologyδ_cubicalFundamentalClassRel (E := E), ← map_zsmul_unit,
    ← map_zsmul_unit, ← hor r, ← Iso.inv_hom_id_apply (TopPair.singularCubicalHomologyIso ℤ _ p)
      (o₁.cubicalFundamentalClassRel _ _ _ _),
    singularCubicalHomologyIso_inv_cubicalFundamentalClassRel, ← ModuleCat.comp_apply,
    TopPair.singularCubicalHomologyIso_hom_naturality, ModuleCat.comp_apply]
  congr 1
  -- In singular homology, `f` factors through the local homology of `X₁` at `ι₁ r`, where the
  -- relative fundamental class restricts to the local orientation at `r`.
  have h' : f.codRestrict (range ι)ᶜ hf ⁻¹' {f.codRestrict (range ι)ᶜ hf (ι₁ r)} ⊆ {ι₁ r} := by
    intro x hx
    by_cases hxι : x ∈ range ι₁
    · obtain ⟨s, rfl⟩ := hxι
      exact congrArg ι₁ (hφ.injective hx)
    · exact (h hxι hx).elim
  have hfac : TopPair.singularHomologyMap (TopPair.ofSubsetMap _ h) (ModuleCat.of ℤ ℤ) p =
      localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self r)) p ≫
        localHomologyMap (ModuleCat.of ℤ ℤ) (f.codRestrict (range ι)ᶜ hf) h' p := by
    rw [localHomologyRestriction_comp_localHomologyMap, localHomologyMap_def]
  rw [hfac, ModuleCat.comp_apply,
    o₁.localHomologyRestriction_uliftInt_fundamentalClassRel hp hι₁ _ hcol₁ r,
    ← ModuleCat.comp_apply, localHomologyMap_comp, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_def, localHomologyMap_def,
    ← ModuleCat.comp_apply (g := (TopPair.uliftIntSingularHomologyIso _ p).hom),
    TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom]
  -- Both sides are now the same map of pairs, with ambient map `f ∘ ι₁` written once as the
  -- composite `ContinuousMap.comp` and once as the bundled map `fun r ↦ f (ι₁ r)` of `hφ`; these
  -- agree by unfolding `ContinuousMap.comp`.
  rfl

/-- **The end condition at an interior point of an end, from orientations, without a sign.** The
case `e = 0` of `TauCeti.HomologicalOrientation.end_eq_negOnePow_smul_boundary`: when the
orientation of `N₁` is the boundary orientation along `φ`, the cubical relative fundamental class
of `X₁`, carried by `f` to the local homology of `∂X` at `a`, is the image of the boundary of the
cubical relative fundamental class of `X`. -/
theorem end_eq_boundary (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {N : Type} [TopologicalSpace N] [T2Space N] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N] {n : ℕ}
    (o : HomologicalOrientation N F n) (hn : finrank ℝ F = n) {ι : N → X} (hι : IsOpenEmbedding ι)
    (hcol : IsCollared (Subtype.val : ↥(range ι)ᶜ → X)) (hpn : p + 1 = n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range ι)ᶜ] (f : C(X₁, X)) (hf : ∀ r, f r ∈ (range ι)ᶜ)
    (hφ : IsOpenEmbedding fun r : N₁ ↦ f.codRestrict (range ι)ᶜ hf (ι₁ r))
    (hor : ∀ r : N₁, (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r p).hom
        (o₁ r).val =
      (o.boundary hn hι (by rw [Subtype.range_coe, compl_compl]) hcol hpn (F := E)
        (f.codRestrict (range ι)ᶜ hf (ι₁ r))).val)
    {a : ↥(range ι)ᶜ} (ha : (a : X) ∈ range fun r : N₁ ↦ f (ι₁ r))
    (h : MapsTo (TopCat.ofHom (X := X₁) (f.codRestrict (range ι)ᶜ hf)) (range ι₁)ᶜ
      ({a}ᶜ : Set ↥(range ι)ᶜ)) :
    (homologyMap (TopPair.cubicalChainComplexMap ℤ (TopPair.ofSubsetMap _ h)) p).hom
        (o₁.cubicalFundamentalClassRel hp hι₁ (by rw [Subtype.range_coe, compl_compl]) hcol₁) =
      (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range ι)ᶜ)).map)) p).hom
        (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n p hpn).hom
          (o.cubicalFundamentalClassRel hn hι (by rw [Subtype.range_coe, compl_compl]) hcol)) := by
  simpa only [Int.negOnePow_zero, one_smul] using
    end_eq_negOnePow_smul_boundary o₁ hp hι₁ hcol₁ X o hn hι hcol hpn f hf hφ 0
      (fun r ↦ by simpa only [Int.negOnePow_zero, one_smul] using hor r) ha h

end Face

end HomologicalOrientation

/-- **The product of two weighted point classes along a face map.** For an open embedding
`φ : N₁ × N₂ → Y` into a `T₁` space, a point `r` of `N₁ × N₂` and integers `s` and `t`, the local
cross product of `s` times the class of `r.1` and `t` times the class of `r.2`, restricted to `{r}`
and carried along `φ`, is `s * t` times the class of `φ r`. This is the product orientation along a
face of two zero-dimensional orientations by signs, the left side of the face conditions
`TauCeti.HomologicalOrientation.face_eq_negOnePow_smul_boundary` and
`TauCeti.HomologicalOrientation.face_eq_boundary` for them. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_zsmul_localHomologyPointClass
    {N₁ N₂ Y : Type} [TopologicalSpace N₁] [TopologicalSpace N₂] [TopologicalSpace Y] [T1Space Y]
    {φ : N₁ × N₂ → Y} (hφ : IsOpenEmbedding φ) (r : N₁ × N₂) (s t : ℤ) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (0 + 0)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} 0 0
            ((s • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1) ⊗ₜ
              (t • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1)))) =
      (s * t) • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (φ r) 1 := by
  rw [← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    localHomologyPointClass_restriction_apply, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, smul_mul_smul_comm, mul_one, map_zsmul,
    ContinuousMap.coe_mk]

/-- **A face map carries the boundary of its source off the interior of its face.** Let `X₁` and
`X₂` be Hausdorff spaces containing manifolds `N₁` and `N₂` as open subsets `ι₁(N₁)` and `ι₂(N₂)`
with collared complements, and let `f : X₁ × X₂ → X` land in a set `B` and be an open embedding
into `B` on `N₁ × N₂`. Then `f` carries the boundary `∂X₁ × X₂ ∪ X₁ × ∂X₂` of the product off the
interior `f(ι₁(N₁) × ι₂(N₂))` of its face: the interiors of `X₁` and `X₂` are dense, since their
complements are collared, and locally compact, since they are manifolds
(`TauCeti.mapsTo_prodSubspace_compl_range`). This is the hypothesis `h` of
`TauCeti.HomologicalOrientation.face_eq_negOnePow_smul_boundary` at every interior point of the
face. -/
theorem mapsTo_prodSubspace_compl_preimage_range {X₁ X₂ N₁ N₂ F₁ F₂ X : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [T2Space X₁] [T2Space X₂] [TopologicalSpace N₁]
    [TopologicalSpace N₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] [ChartedSpace F₁ N₁]
    [ChartedSpace F₂ N₂] [TopologicalSpace X] {ι₁ : N₁ → X₁} {ι₂ : N₂ → X₂}
    (hι₁ : IsOpenEmbedding ι₁) (hι₂ : IsOpenEmbedding ι₂)
    (hcol₁ : IsCollared (Subtype.val : ↥(range ι₁)ᶜ → X₁))
    (hcol₂ : IsCollared (Subtype.val : ↥(range ι₂)ᶜ → X₂)) {B : Set X} (f : C(X₁ × X₂, X))
    (hf : ∀ r, f r ∈ B)
    (hφ : IsOpenEmbedding fun r : N₁ × N₂ ↦ f.codRestrict B hf (ι₁ r.1, ι₂ r.2)) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).fst ⊗
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))).fst)) (f.codRestrict B hf))
      ((TopPair.ofSubset ((range ι₁)ᶜ : Set (TopCat.of X₁))).prodSubspace
        (TopPair.ofSubset ((range ι₂)ᶜ : Set (TopCat.of X₂))))
      (Subtype.val ⁻¹' range fun r : N₁ × N₂ ↦ f (ι₁ r.1, ι₂ r.2))ᶜ := by
  have := ChartedSpace.locallyCompactSpace F₁ N₁
  have := ChartedSpace.locallyCompactSpace F₂ N₂
  have hd₁ := hcol₁.dense_compl_range
  have hd₂ := hcol₂.dense_compl_range
  rw [Subtype.range_coe, compl_compl] at hd₁ hd₂
  refine (mapsTo_prodSubspace_compl_range (X₁ := TopCat.of X₁) (X₂ := TopCat.of X₂)
    hι₁.continuous hι₂.continuous hd₁ hd₂ _ hφ).mono_right (compl_subset_compl.2 ?_)
  rintro z ⟨r, hr⟩
  exact ⟨r, Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ _).trans hr)⟩

/-- **Oriented fundamental chains glued from product faces** (the inductive step of Barraud and
Cornea, Lemma 2.2, with the orientations of Barraud, Damian, Humilière and Oancea, Proposition
5.2.6). Let `X` be a compact Hausdorff space containing an oriented manifold `N` of dimension
`n + 1` as an open subset `j(N)`, whose complement `∂X` is collared and is a manifold modelled on
`E` of dimension `n`, oriented by the boundary orientation of `o`
(`TauCeti.HomologicalOrientation.boundary`), and let `[X, ∂X]` be the integral relative fundamental
class of `o` in normalized cubical homology
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`).

Let the faces of `X`, indexed by a finite type, be the images of maps `gᵢ : X₁ᵢ × X₂ᵢ → ∂X`, where
each `Xⱼᵢ` is a compact Hausdorff space containing an open copy `jⱼᵢ(Nⱼᵢ)` of an oriented manifold,
of dimensions `pᵢ` and `qᵢ` with `pᵢ + qᵢ = n`, whose complement `∂Xⱼᵢ` is collared. Suppose that:

* `gᵢ` is an open embedding into `∂X` on `N₁ᵢ × N₂ᵢ`, the interior of the face, along which the
  product orientation is `(-1) ^ eᵢ` times the boundary orientation;
* the interiors of the faces are together dense in `∂X`, and every other face misses the interior
  of the face `i`;
* `s₁ᵢ` and `s₂ᵢ` are chains representing the relative fundamental classes of `X₁ᵢ` and `X₂ᵢ`, and
  the signed sum `∑ᵢ (-1) ^ eᵢ gᵢ*(s₁ᵢ × s₂ᵢ)` of their cross products, pushed forward to `X`, is a
  cycle.

Then some chain of `X` represents `[X, ∂X]` and has differential that signed sum. Nothing is
checked at the corners, where several faces meet. -/
theorem HomologicalOrientation.exists_isRepresentingChain_cubicalFundamentalClassRel_of_faces
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {N : Type} [TopologicalSpace N]
    [T2Space N] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N] {n : ℕ} (o : HomologicalOrientation N F (n + 1)) (hn : finrank ℝ F = n + 1)
    {j : N → X} (hj : IsOpenEmbedding j) (hcol : IsCollared (Subtype.val : ↥(range j)ᶜ → X))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E ↥(range j)ᶜ] (hE : finrank ℝ E = n)
    {ι : Type*} [Fintype ι] {p q : ι → ℕ} (hpq : ∀ i, p i + q i = n)
    {X₁ X₂ N₁ N₂ : ι → Type} [∀ i, TopologicalSpace (X₁ i)] [∀ i, TopologicalSpace (X₂ i)]
    [∀ i, T2Space (X₁ i)] [∀ i, T2Space (X₂ i)] [∀ i, CompactSpace (X₁ i)]
    [∀ i, CompactSpace (X₂ i)] [∀ i, TopologicalSpace (N₁ i)] [∀ i, TopologicalSpace (N₂ i)]
    [∀ i, T2Space (N₁ i)] [∀ i, T2Space (N₂ i)] {F₁ F₂ : ι → Type}
    [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)] [∀ i, FiniteDimensional ℝ (F₁ i)]
    [∀ i, NormedAddCommGroup (F₂ i)] [∀ i, NormedSpace ℝ (F₂ i)] [∀ i, FiniteDimensional ℝ (F₂ i)]
    [∀ i, ChartedSpace (F₁ i) (N₁ i)] [∀ i, ChartedSpace (F₂ i) (N₂ i)]
    (o₁ : ∀ i, HomologicalOrientation (N₁ i) (F₁ i) (p i))
    (o₂ : ∀ i, HomologicalOrientation (N₂ i) (F₂ i) (q i))
    (hp : ∀ i, finrank ℝ (F₁ i) = p i) (hq : ∀ i, finrank ℝ (F₂ i) = q i)
    {j₁ : ∀ i, N₁ i → X₁ i} {j₂ : ∀ i, N₂ i → X₂ i} (hj₁ : ∀ i, IsOpenEmbedding (j₁ i))
    (hj₂ : ∀ i, IsOpenEmbedding (j₂ i))
    (hcol₁ : ∀ i, IsCollared (Subtype.val : ↥(range (j₁ i))ᶜ → X₁ i))
    (hcol₂ : ∀ i, IsCollared (Subtype.val : ↥(range (j₂ i))ᶜ → X₂ i))
    (g : ∀ i, C(X₁ i × X₂ i, X)) (hg : ∀ i r, g i r ∈ (range j)ᶜ)
    (hgj : ∀ i, IsOpenEmbedding fun r : N₁ i × N₂ i ↦
      (g i).codRestrict _ (hg i) (j₁ i r.1, j₂ i r.2))
    (e : ι → ℤ)
    (hor : ∀ i (r : N₁ i × N₂ i),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hgj i) r
          (p i + q i)).hom (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
            singleton_prod_singleton.ge (p i + q i)
            (localHomologyCross {r.1} {r.2} (p i) (q i) ((o₁ i r.1).val ⊗ₜ (o₂ i r.2).val))) =
        (e i).negOnePow • (o.boundary hn hj (by rw [Subtype.range_coe, compl_compl]) hcol
          (m := p i + q i) (by rw [hpq i]) (F := E)
          ((g i).codRestrict _ (hg i) (j₁ i r.1, j₂ i r.2))).val)
    (hU : Dense {a : ↥(range j)ᶜ |
      ∃ i, (a : X) ∈ range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2)})
    (hUg : ∀ i i', i' ≠ i →
      Disjoint (range (g i')) (range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2)))
    {s₁ : ∀ i, normalizedCubicalChainAlgebra (X₁ i) ℤ}
    {s₂ : ∀ i, normalizedCubicalChainAlgebra (X₂ i) ℤ}
    (hs₁ : ∀ i, IsRepresentingChain (X := TopCat.of (X₁ i)) (s₁ i)
      ((o₁ i).cubicalFundamentalClassRel (hp i) (hj₁ i) (by rw [Subtype.range_coe, compl_compl])
        (hcol₁ i)))
    (hs₂ : ∀ i, IsRepresentingChain (X := TopCat.of (X₂ i)) (s₂ i)
      ((o₂ i).cubicalFundamentalClassRel (hq i) (hj₂ i) (by rw [Subtype.range_coe, compl_compl])
        (hcol₂ i)))
    (hcyc : cubicalChainDifferential (TopCat.of X) ℤ
      (∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i)) = 0) :
    ∃ s : normalizedCubicalChainAlgebra (TopCat.of X) ℤ,
      IsRepresentingChain s
        (o.cubicalFundamentalClassRel hn hj (by rw [Subtype.range_coe, compl_compl]) hcol) ∧
      cubicalChainDifferential (TopCat.of X) ℤ s =
        ∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i) := by
  have : CompactSpace ↥(range j)ᶜ :=
    isCompact_iff_compactSpace.1 hj.isOpen_range.isClosed_compl.isCompact
  -- Relative cycles representing the classes of the two factors of each face.
  choose a ha ha' using fun i ↦ (isRepresentingChain_iff _ _).1 (hs₁ i)
  choose b hb hb' using fun i ↦ (isRepresentingChain_iff _ _).1 (hs₂ i)
  -- The face chains: the signed cross products of the representatives, carried to `∂X`.
  let c (i : ι) : NormalizedCubicalChain ↥(range j)ᶜ ℤ n :=
    (e i).negOnePow • NormalizedCubicalChain.map ℤ ((g i).codRestrict _ (hg i)) n
      (NormalizedCubicalChain.cast ℤ (hpq i)
        (NormalizedCubicalChain.crossProduct _ _ ℤ _ _ (a i) (b i)))
  -- The signed sum of the pairings is the sum of the face chains, pushed forward from `∂X`.
  have hsum : ∑ i, (e i).negOnePow • cubicalChainSumPairing ℤ (g i) (s₁ i) (s₂ i) =
      cubicalChainLof _ ℤ n (NormalizedCubicalChain.map ℤ (ContinuousMap.subtypeVal _) n
        (∑ i, c i)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ha i, ← hb i, cubicalChainSumPairing_lof_lof_eq_subtypeVal _ _ (hg i) (hpq i),
      map_zsmul_unit, map_zsmul_unit]
  rw [hsum] at hcyc ⊢
  refine (isRepresentingCycle_map_sum (X := TopCat.of X) (A := (range j)ᶜ) (E := E) hE c hcyc
    (F := fun i ↦ range ((g i).codRestrict _ (hg i)))
    (U := fun i ↦ Subtype.val ⁻¹' range fun r : N₁ i × N₂ i ↦ g i (j₁ i r.1, j₂ i r.2))
    (fun i ↦ ?_) (fun i i' hi ↦ Set.disjoint_left.2 ?_) (Dense.mono ?_ hU)
    (fun i z hz ↦ ?_)).exists_isRepresentingChain rfl
  · simp only [c, Units.smul_def]
    exact zsmul_mem (NormalizedCubicalChain.map_mem_supportedIn_range ℤ _ _) _
  · rintro _ ⟨r, rfl⟩ hr
    exact Set.disjoint_left.1 (hUg i i' hi) ⟨r, rfl⟩ (by simpa using hr)
  · rintro z ⟨i, hz⟩
    exact Set.mem_iUnion.2 ⟨i, hz⟩
  · -- On the interior of the face, the cross product of the fundamental classes of the factors is
    -- `(-1) ^ eᵢ` times the image of `∂[X, ∂X]`, since the product orientation is `(-1) ^ eᵢ` times
    -- the boundary orientation; the sign of the face chain cancels that sign.
    have hm := (mapsTo_prodSubspace_compl_preimage_range (F₁ := F₁ i) (F₂ := F₂ i) (hj₁ i)
      (hj₂ i) (hcol₁ i) (hcol₂ i) (g i) (hg i) (hgj i)).mono_right
        (compl_subset_compl.2 (singleton_subset_iff.2 hz))
    exact isCubicalRepresentative_zsmul_map_crossProduct (hpq i) (ha' i) (hb' i) _ hm _
      (face_eq_negOnePow_smul_boundary (o₁ i) (o₂ i) (hp i) (hq i) (hj₁ i) (hj₂ i) (hcol₁ i)
        (hcol₂ i) X o hn hj hcol rfl (hpq i) (g i) (hg i) (hgj i) (e i) (hor i) hz hm)

/-- **Representing chain systems of oriented fundamental classes.** Suppose that:

* each `M x y` is a compact Hausdorff space containing an open subset `j x y (N x y)`, a copy of
  `N x y`, whose complement is the boundary `∂M x y`; when `ind y < ind x`, `N x y` is a manifold of
  dimension `ind x - ind y - 1` with an orientation `o x y` and `∂M x y` is collared, and when
  `ind y + 1 < ind x`, `∂M x y` is a manifold of dimension `ind x - ind y - 2`;
* when `ind y < ind x`, `μ x y` is the integral relative fundamental class `[M x y, ∂M x y]` of
  `o x y`, read in normalized cubical homology;
* the composition maps `ι x z y : M x z × M z y → M x y` are associative, land in `∂M x y`, and are
  open embeddings `φ` into `∂M x y` on the interiors `N x z × N z y`;
* the interiors of the faces are together dense in `∂M x y`, the face of every other `z'` misses
  the interior of the face of `z`, and `ι x z y` carries the boundary of the product off the
  interior of its face;
* at each point `r` of `N x z × N z y`, the local orientation of the product orientation of
  `o x z` and `o z y` (`TauCeti.HomologicalOrientation.coe_prod_apply`), carried along `φ`, is
  `(-1) ^ (ind x - ind z)` times the local orientation of the boundary orientation of `∂M x y` at
  `φ r` (`TauCeti.HomologicalOrientation.boundary`).

Then some twisting chain system with integral coefficients represents the classes `μ`. For the
compactified trajectory spaces of a Morse function, once their face orientations are shown to
satisfy relation (5.11), this gives the integral representing chain systems of BDHO,
Proposition 5.2.6. -/
theorem TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation
    {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type} [∀ x y, TopologicalSpace (M x y)]
    [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {N : P → P → Type} [∀ x y, TopologicalSpace (N x y)] [∀ x y, T2Space (N x y)]
    {j : ∀ x y, N x y → M x y} (hj : ∀ x y, IsOpenEmbedding (j x y))
    {F : P → P → Type} [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)] [∀ x y, ChartedSpace (F x y) (N x y)]
    (hF : ∀ x y, ind y < ind x → finrank ℝ (F x y) = (ind x - ind y - 1).toNat)
    {E : P → P → Type} [∀ x y, NormedAddCommGroup (E x y)] [∀ x y, NormedSpace ℝ (E x y)]
    [∀ x y, FiniteDimensional ℝ (E x y)] [∀ x y, ChartedSpace (E x y) ↥(range (j x y))ᶜ]
    (hE : ∀ x y, ind y + 1 < ind x → finrank ℝ (E x y) = (ind x - ind y - 2).toNat)
    (hcol : ∀ x y, ind y < ind x → IsCollared (Subtype.val : ↥(range (j x y))ᶜ → M x y))
    (o : ∀ x y, ind y < ind x →
      HomologicalOrientation (N x y) (F x y) (ind x - ind y - 1).toNat)
    {μ : ∀ x y, ((TopPair.ofSubset ((range (j x y))ᶜ : Set (TopCat.of (M x y)))).cubicalChainComplex
      ℤ).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y (h : ind y < ind x),
      μ x y = (o x y h).cubicalFundamentalClassRel (hF x y h) (hj x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcol x y h))
    (hι : ∀ x w z y (a : M x w) (b : M w z) (c : M z y),
      ι x z y (ι x w z (a, b), c) = ι x w y (a, ι w z y (b, c)))
    (hιA : ∀ x z y, ind y < ind z → ind z < ind x → ∀ p, ι x z y p ∈ (range (j x y))ᶜ)
    (hιj : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x),
      IsOpenEmbedding fun r : N x z × N z y ↦
        (ι x z y).codRestrict (range (j x y))ᶜ (hιA x z y hyz hzx) (j x z r.1, j z y r.2))
    (hU : ∀ x y, ind y + 1 < ind x → Dense {a : ↥(range (j x y))ᶜ | ∃ z, ind y < ind z ∧
      ind z < ind x ∧ (a : M x y) ∈ range fun r : N x z × N z y ↦ ι x z y (j x z r.1, j z y r.2)})
    (hUι : ∀ x z z' y, ind y < ind z' → ind z' < ind x → z' ≠ z →
      Disjoint (range (ι x z' y)) (range fun r : N x z × N z y ↦ ι x z y (j x z r.1, j z y r.2)))
    (hUA : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (j x z))ᶜ : Set (TopCat.of (M x z)))).fst ⊗
            (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (M z y)))).fst))
          ((ι x z y).codRestrict (range (j x y))ᶜ (hιA x z y hyz hzx)))
        ((TopPair.ofSubset ((range (j x z))ᶜ : Set (TopCat.of (M x z)))).prodSubspace
          (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (M z y)))))
        (Subtype.val ⁻¹' range fun r : N x z × N z y ↦ ι x z y (j x z r.1, j z y r.2))ᶜ)
    (hor : ∀ x z y (hyz : ind y < ind z) (hzx : ind z < ind x) (r : N x z × N z y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hιj x z y hyz hzx) r
          ((ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
      (ind x - ind z).negOnePow •
        ((o x y (by omega)).boundary (hF x y (by omega)) (hj x y)
          (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega))
          (m := (ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat) (by omega) (F := E x y)
          ((ι x z y).codRestrict _ (hιA x z y hyz hzx) (j x z r.1, j z y r.2))).val) :
    ∃ S : TwistingChainSystem ind ι ℤ,
      S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (j x y))ᶜ) μ := by
  have (x y : P) : CompactSpace ↥(range (j x y))ᶜ :=
    isCompact_iff_compactSpace.1 (hj x y).isOpen_range.isClosed_compl.isCompact
  refine TwistingChainSystem.exists_isRepresenting_of_faces (M := fun x y ↦ TopCat.of (M x y))
    (E := E) hE hι hιA
    (fun x z y ↦ range fun r : N x z × N z y ↦ ι x z y (j x z r.1, j z y r.2)) hU hUι hUA
    fun x z y hyz hzx a ha ↦ ?_
  rw [hμ x z hzx, hμ z y hyz, hμ x y (by omega)]
  exact HomologicalOrientation.face_eq_negOnePow_smul_boundary (o x z hzx) (o z y hyz)
    (hF x z hzx) (hF z y hyz) (hj x z) (hj z y) (hcol x z hzx) (hcol z y hyz) (M x y)
    (o x y (by omega)) _ (hj x y) (hcol x y (by omega)) _ _ (ι x z y) (hιA x z y hyz hzx)
    (hιj x z y hyz hzx) _ (hor x z y hyz hzx) ha _

/-- **Representing continuation chain systems of oriented fundamental classes.** Let `S` and `S'`
be twisting chain systems with integral coefficients representing the relative fundamental classes
`μ x y = [M x y, ∂M x y]` and `μ' x y = [M' x y, ∂M' x y]` of orientations `σ x y` and `σ' x y` of
open subsets `o x y (O x y)` and `o' x y (O' x y)`, of dimensions `ind x - ind y - 1` and
`indQ x - indQ y - 1`, with collared complements. Suppose that:

* each `N x y` is a compact Hausdorff space containing an open subset `j x y (W x y)`, a copy of
  `W x y`, whose complement is the boundary `∂N x y`; when `indQ y ≤ ind x`, `W x y` is a manifold
  of dimension `ind x - indQ y` with an orientation `τ x y`, `∂N x y` is collared and `ν x y` is the
  integral relative fundamental class `[N x y, ∂N x y]` of `τ x y`, read in normalized cubical
  homology, and when `indQ y < ind x`, `∂N x y` is a manifold of dimension `ind x - indQ y - 1`;
* the composition maps `κ x z y : M x z × N z y → N x y` and `κ' x w y : N x w × M' w y → N x y`
  are associative, land in `∂N x y` for `indQ y ≤ ind z < ind x` and `indQ y < indQ w ≤ ind x`,
  and are open embeddings `φ` into `∂N x y` on the interiors `O x z × W z y` and `W x w × O' w y`;
* the interiors of the faces are together dense in `∂N x y`, the face of every other `z'` or `w'`
  misses the interior of each face, and each face map carries the boundary of its source off the
  interior of its face;
* at each point `r` of `O x z × W z y`, the local orientation of the product orientation of
  `σ x z` and `τ z y` (`TauCeti.HomologicalOrientation.coe_prod_apply`), carried along `φ`, is the
  local orientation of the boundary orientation of `∂N x y` at `φ r`
  (`TauCeti.HomologicalOrientation.boundary`), and at each point `r` of `W x w × O' w y` that of the
  product orientation of `τ x w` and `σ' w y` is `(-1) ^ (ind x - indQ w - 1)` times it.

Then some continuation chain system from `S` to `S'` with integral coefficients represents the
classes `ν`. For the compactified spaces of continuation trajectories of a homotopy between two
Morse functions, once their face orientations are shown to satisfy these relations, this gives the
integral fundamental chains whose push-forwards form the continuation cocycle between the
Barraud–Cornea cocycles of the two functions (BDHO, Chapter 6). -/
theorem ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation
    {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type} [∀ x y, TopologicalSpace (M x y)]
    [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type} [∀ x y, TopologicalSpace (M' x y)]
    [∀ x y, T2Space (M' x y)] [∀ x y, CompactSpace (M' x y)]
    {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)} {N : P → Q → Type}
    [∀ x y, TopologicalSpace (N x y)] [∀ x y, T2Space (N x y)] [∀ x y, CompactSpace (N x y)]
    {κ : ∀ x y z, C(M x y × N y z, N x z)} {κ' : ∀ x y z, C(N x y × M' y z, N x z)}
    {S : TwistingChainSystem ind ι ℤ} {S' : TwistingChainSystem indQ ι' ℤ}
    {O : P → P → Type} [∀ x y, TopologicalSpace (O x y)] [∀ x y, T2Space (O x y)]
    {o : ∀ x y, O x y → M x y} (ho : ∀ x y, IsOpenEmbedding (o x y))
    {F : P → P → Type} [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)] [∀ x y, ChartedSpace (F x y) (O x y)]
    (hF : ∀ x y, ind y < ind x → finrank ℝ (F x y) = (ind x - ind y - 1).toNat)
    (hcolO : ∀ x y, ind y < ind x → IsCollared (Subtype.val : ↥(range (o x y))ᶜ → M x y))
    (σ : ∀ x y, ind y < ind x →
      HomologicalOrientation (O x y) (F x y) (ind x - ind y - 1).toNat)
    {μ : ∀ x y, ((TopPair.ofSubset ((range (o x y))ᶜ : Set (TopCat.of (M x y)))).cubicalChainComplex
      ℤ).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y (h : ind y < ind x),
      μ x y = (σ x y h).cubicalFundamentalClassRel (hF x y h) (ho x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO x y h))
    (hS : S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (o x y))ᶜ) μ)
    {O' : Q → Q → Type} [∀ x y, TopologicalSpace (O' x y)] [∀ x y, T2Space (O' x y)]
    {o' : ∀ x y, O' x y → M' x y} (ho' : ∀ x y, IsOpenEmbedding (o' x y))
    {F' : Q → Q → Type} [∀ x y, NormedAddCommGroup (F' x y)] [∀ x y, NormedSpace ℝ (F' x y)]
    [∀ x y, FiniteDimensional ℝ (F' x y)] [∀ x y, ChartedSpace (F' x y) (O' x y)]
    (hF' : ∀ x y, indQ y < indQ x → finrank ℝ (F' x y) = (indQ x - indQ y - 1).toNat)
    (hcolO' : ∀ x y, indQ y < indQ x → IsCollared (Subtype.val : ↥(range (o' x y))ᶜ → M' x y))
    (σ' : ∀ x y, indQ y < indQ x →
      HomologicalOrientation (O' x y) (F' x y) (indQ x - indQ y - 1).toNat)
    {μ' : ∀ x y, ((TopPair.ofSubset
      ((range (o' x y))ᶜ : Set (TopCat.of (M' x y)))).cubicalChainComplex ℤ).homology
      (indQ x - indQ y - 1).toNat}
    (hμ' : ∀ x y (h : indQ y < indQ x),
      μ' x y = (σ' x y h).cubicalFundamentalClassRel (hF' x y h) (ho' x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO' x y h))
    (hS' : S'.IsRepresenting (M := fun x y ↦ TopCat.of (M' x y)) (fun x y ↦ (range (o' x y))ᶜ)
      μ')
    {W : P → Q → Type} [∀ x y, TopologicalSpace (W x y)] [∀ x y, T2Space (W x y)]
    {j : ∀ x y, W x y → N x y} (hj : ∀ x y, IsOpenEmbedding (j x y))
    {G : P → Q → Type} [∀ x y, NormedAddCommGroup (G x y)] [∀ x y, NormedSpace ℝ (G x y)]
    [∀ x y, FiniteDimensional ℝ (G x y)] [∀ x y, ChartedSpace (G x y) (W x y)]
    (hG : ∀ x y, indQ y ≤ ind x → finrank ℝ (G x y) = (ind x - indQ y).toNat)
    {E : P → Q → Type} [∀ x y, NormedAddCommGroup (E x y)] [∀ x y, NormedSpace ℝ (E x y)]
    [∀ x y, FiniteDimensional ℝ (E x y)] [∀ x y, ChartedSpace (E x y) ↥(range (j x y))ᶜ]
    (hE : ∀ x y, indQ y < ind x → finrank ℝ (E x y) = (ind x - indQ y - 1).toNat)
    (hcol : ∀ x y, indQ y ≤ ind x → IsCollared (Subtype.val : ↥(range (j x y))ᶜ → N x y))
    (τ : ∀ x y, indQ y ≤ ind x → HomologicalOrientation (W x y) (G x y) (ind x - indQ y).toNat)
    {ν : ∀ x y, ((TopPair.ofSubset ((range (j x y))ᶜ : Set (TopCat.of (N x y)))).cubicalChainComplex
      ℤ).homology (ind x - indQ y).toNat}
    (hν : ∀ x y (h : indQ y ≤ ind x),
      ν x y = (τ x y h).cubicalFundamentalClassRel (hG x y h) (hj x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcol x y h))
    (hκ : ∀ x w z y (a : M x w) (b : M w z) (c : N z y),
      κ x z y (ι x w z (a, b), c) = κ x w y (a, κ w z y (b, c)))
    (hκκ' : ∀ x w z y (a : M x w) (b : N w z) (c : M' z y),
      κ' x z y (κ x w z (a, b), c) = κ x w y (a, κ' w z y (b, c)))
    (hκ' : ∀ x w z y (a : N x w) (b : M' w z) (c : M' z y),
      κ' x z y (κ' x w z (a, b), c) = κ' x w y (a, ι' w z y (b, c)))
    (hκB : ∀ x z y, indQ y ≤ ind z → ind z < ind x → ∀ p, κ x z y p ∈ (range (j x y))ᶜ)
    (hκ'B : ∀ x w y, indQ y < indQ w → indQ w ≤ ind x → ∀ p, κ' x w y p ∈ (range (j x y))ᶜ)
    (hκj : ∀ x z y (hyz : indQ y ≤ ind z) (hzx : ind z < ind x),
      IsOpenEmbedding fun r : O x z × W z y ↦
        (κ x z y).codRestrict (range (j x y))ᶜ (hκB x z y hyz hzx) (o x z r.1, j z y r.2))
    (hκ'j : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x),
      IsOpenEmbedding fun r : W x w × O' w y ↦
        (κ' x w y).codRestrict (range (j x y))ᶜ (hκ'B x w y hyw hwx) (j x w r.1, o' w y r.2))
    (hU : ∀ x y, indQ y < ind x → Dense {a : ↥(range (j x y))ᶜ |
      (∃ z, indQ y ≤ ind z ∧ ind z < ind x ∧
        (a : N x y) ∈ range fun r : O x z × W z y ↦ κ x z y (o x z r.1, j z y r.2)) ∨
      ∃ w, indQ y < indQ w ∧ indQ w ≤ ind x ∧
        (a : N x y) ∈ range fun r : W x w × O' w y ↦ κ' x w y (j x w r.1, o' w y r.2)})
    (hUκ : ∀ x z z' y, indQ y ≤ ind z' → ind z' < ind x → z' ≠ z →
      Disjoint (range (κ x z' y)) (range fun r : O x z × W z y ↦ κ x z y (o x z r.1, j z y r.2)))
    (hUκ' : ∀ x z w y, indQ y < indQ w → indQ w ≤ ind x →
      Disjoint (range (κ' x w y)) (range fun r : O x z × W z y ↦ κ x z y (o x z r.1, j z y r.2)))
    (hU'κ : ∀ x w z y, indQ y ≤ ind z → ind z < ind x →
      Disjoint (range (κ x z y))
        (range fun r : W x w × O' w y ↦ κ' x w y (j x w r.1, o' w y r.2)))
    (hU'κ' : ∀ x w w' y, indQ y < indQ w' → indQ w' ≤ ind x → w' ≠ w →
      Disjoint (range (κ' x w' y))
        (range fun r : W x w × O' w y ↦ κ' x w y (j x w r.1, o' w y r.2)))
    (hUB : ∀ x z y (hyz : indQ y ≤ ind z) (hzx : ind z < ind x),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (o x z))ᶜ : Set (TopCat.of (M x z)))).fst ⊗
            (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (N z y)))).fst))
          ((κ x z y).codRestrict (range (j x y))ᶜ (hκB x z y hyz hzx)))
        ((TopPair.ofSubset ((range (o x z))ᶜ : Set (TopCat.of (M x z)))).prodSubspace
          (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (N z y)))))
        (Subtype.val ⁻¹' range fun r : O x z × W z y ↦ κ x z y (o x z r.1, j z y r.2))ᶜ)
    (hU'B : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (j x w))ᶜ : Set (TopCat.of (N x w)))).fst ⊗
            (TopPair.ofSubset ((range (o' w y))ᶜ : Set (TopCat.of (M' w y)))).fst))
          ((κ' x w y).codRestrict (range (j x y))ᶜ (hκ'B x w y hyw hwx)))
        ((TopPair.ofSubset ((range (j x w))ᶜ : Set (TopCat.of (N x w)))).prodSubspace
          (TopPair.ofSubset ((range (o' w y))ᶜ : Set (TopCat.of (M' w y)))))
        (Subtype.val ⁻¹' range fun r : W x w × O' w y ↦ κ' x w y (j x w r.1, o' w y r.2))ᶜ)
    (hor : ∀ x z y (hyz : indQ y ≤ ind z) (hzx : ind z < ind x) (r : O x z × W z y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hκj x z y hyz hzx) r
          ((ind x - ind z - 1).toNat + (ind z - indQ y).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((σ x z hzx r.1).val ⊗ₜ (τ z y hyz r.2).val))) =
        ((τ x y (by omega)).boundary (hG x y (by omega)) (hj x y)
          (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega))
          (m := (ind x - ind z - 1).toNat + (ind z - indQ y).toNat) (by omega) (F := E x y)
          ((κ x z y).codRestrict _ (hκB x z y hyz hzx) (o x z r.1, j z y r.2))).val)
    (hor' : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x) (r : W x w × O' w y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hκ'j x w y hyw hwx) r
          ((ind x - indQ w).toNat + (indQ w - indQ y - 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((τ x w hwx r.1).val ⊗ₜ (σ' w y hyw r.2).val))) =
        (ind x - indQ w - 1).negOnePow •
          ((τ x y (by omega)).boundary (hG x y (by omega)) (hj x y)
            (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega))
            (m := (ind x - indQ w).toNat + (indQ w - indQ y - 1).toNat) (by omega) (F := E x y)
            ((κ' x w y).codRestrict _ (hκ'B x w y hyw hwx) (j x w r.1, o' w y r.2))).val) :
    ∃ T : ContinuationChainSystem κ κ' S S',
      T.IsRepresenting (N := fun x y ↦ TopCat.of (N x y)) (fun x y ↦ (range (j x y))ᶜ) ν := by
  have (x : P) (y : Q) : CompactSpace ↥(range (j x y))ᶜ :=
    isCompact_iff_compactSpace.1 (hj x y).isOpen_range.isClosed_compl.isCompact
  refine ContinuationChainSystem.exists_isRepresenting_of_faces (M := fun x y ↦ TopCat.of (M x y))
    (M' := fun x y ↦ TopCat.of (M' x y)) (N := fun x y ↦ TopCat.of (N x y)) hS hS' (E := E) hE
    hκ hκκ' hκ' hκB hκ'B (fun x z y ↦ range fun r : O x z × W z y ↦ κ x z y (o x z r.1, j z y r.2))
    (fun x w y ↦ range fun r : W x w × O' w y ↦ κ' x w y (j x w r.1, o' w y r.2)) hU hUκ hUκ'
    hU'κ hU'κ' hUB hU'B (fun x z y hyz hzx a ha ↦ ?_) fun x w y hyw hwx a ha ↦ ?_
  · -- On a left face there is no sign.
    rw [hμ x z hzx, hν z y hyz, hν x y (by omega)]
    exact HomologicalOrientation.face_eq_boundary (σ x z hzx) (τ z y hyz)
      (hF x z hzx) (hG z y hyz) (ho x z) (hj z y) (hcolO x z hzx) (hcol z y hyz) (N x y)
      (τ x y (by omega)) (hG x y (by omega)) (hj x y) (hcol x y (by omega))
      (m := (ind x - indQ y - 1).toNat)
      (by omega) (E := E x y) (by omega) (κ x z y) (hκB x z y hyz hzx) (hκj x z y hyz hzx)
      (hor x z y hyz hzx) ha _
  · rw [hμ' w y hyw, hν x w hwx, hν x y (by omega)]
    exact HomologicalOrientation.face_eq_negOnePow_smul_boundary (τ x w hwx) (σ' w y hyw)
      (hG x w hwx) (hF' w y hyw) (hj x w) (ho' w y) (hcol x w hwx) (hcolO' w y hyw) (N x y)
      (τ x y (by omega)) _ (hj x y) (hcol x y (by omega)) _ _ (κ' x w y) (hκ'B x w y hyw hwx)
      (hκ'j x w y hyw hwx) _ (hor' x w y hyw hwx) ha _

/-- **Representing cell chain systems of oriented fundamental classes.** Let `S` be a twisting chain
system with integral coefficients representing the relative fundamental classes
`μ x y = [M x y, ∂M x y]` of orientations `σ x y` of open subsets `o x y (O x y)`, of dimension
`ind x - ind y - 1`, with collared complements. Suppose that:

* each `U x` is a compact Hausdorff space containing an open subset `j x (W x)`, a copy of `W x`,
  whose complement is the boundary `∂U x`; when `0 ≤ ind x`, `W x` is a manifold of dimension
  `ind x` with an orientation `τ x`, `∂U x` is collared and `ν x` is the integral relative
  fundamental class `[U x, ∂U x]` of `τ x`, read in normalized cubical homology, and when
  `0 < ind x`, `∂U x` is a manifold of dimension `ind x - 1`;
* the composition maps `κ x y : M x y × U y → U x` are associative, land in `∂U x` for
  `0 ≤ ind y < ind x`, and are open embeddings `φ` into `∂U x` on the interiors `O x y × W y`;
* the interiors of the faces are together dense in `∂U x`, the face of every other `y'` misses the
  interior of the face of `y`, and `κ x y` carries the boundary of the product off the interior of
  its face;
* at each point `r` of `O x y × W y`, the local orientation of the product orientation of `σ x y`
  and `τ y` (`TauCeti.HomologicalOrientation.coe_prod_apply`), carried along `φ`, is the local
  orientation of the boundary orientation of `∂U x` at `φ r`
  (`TauCeti.HomologicalOrientation.boundary`).

Then some cell chain system over `S` with integral coefficients represents the classes `ν`. For the
compactified unstable manifolds of a Morse function, the Latour cells, once their face orientations
are shown to satisfy this relation, this gives integral fundamental chains rel boundary whose
boundaries are the sums of the products of the representing chains of the trajectory spaces with
the chains of the smaller cells (BDHO, Chapter 7). -/
theorem CellChainSystem.exists_isRepresenting_of_boundaryOrientation
    {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type} [∀ x y, TopologicalSpace (M x y)]
    [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {U : P → Type} [∀ x, TopologicalSpace (U x)] [∀ x, T2Space (U x)] [∀ x, CompactSpace (U x)]
    {κ : ∀ x y, C(M x y × U y, U x)} {S : TwistingChainSystem ind ι ℤ}
    {O : P → P → Type} [∀ x y, TopologicalSpace (O x y)] [∀ x y, T2Space (O x y)]
    {o : ∀ x y, O x y → M x y} (ho : ∀ x y, IsOpenEmbedding (o x y))
    {F : P → P → Type} [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)] [∀ x y, ChartedSpace (F x y) (O x y)]
    (hF : ∀ x y, ind y < ind x → finrank ℝ (F x y) = (ind x - ind y - 1).toNat)
    (hcolO : ∀ x y, ind y < ind x → IsCollared (Subtype.val : ↥(range (o x y))ᶜ → M x y))
    (σ : ∀ x y, ind y < ind x →
      HomologicalOrientation (O x y) (F x y) (ind x - ind y - 1).toNat)
    {μ : ∀ x y, ((TopPair.ofSubset ((range (o x y))ᶜ : Set (TopCat.of (M x y)))).cubicalChainComplex
      ℤ).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y (h : ind y < ind x),
      μ x y = (σ x y h).cubicalFundamentalClassRel (hF x y h) (ho x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO x y h))
    (hS : S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (o x y))ᶜ) μ)
    {W : P → Type} [∀ x, TopologicalSpace (W x)] [∀ x, T2Space (W x)]
    {j : ∀ x, W x → U x} (hj : ∀ x, IsOpenEmbedding (j x))
    {G : P → Type} [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℝ (G x)]
    [∀ x, FiniteDimensional ℝ (G x)] [∀ x, ChartedSpace (G x) (W x)]
    (hG : ∀ x, 0 ≤ ind x → finrank ℝ (G x) = (ind x).toNat)
    {E : P → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)] [∀ x, ChartedSpace (E x) ↥(range (j x))ᶜ]
    (hE : ∀ x, 0 < ind x → finrank ℝ (E x) = (ind x - 1).toNat)
    (hcol : ∀ x, 0 ≤ ind x → IsCollared (Subtype.val : ↥(range (j x))ᶜ → U x))
    (τ : ∀ x, 0 ≤ ind x → HomologicalOrientation (W x) (G x) (ind x).toNat)
    {ν : ∀ x, ((TopPair.ofSubset ((range (j x))ᶜ : Set (TopCat.of (U x)))).cubicalChainComplex
      ℤ).homology (ind x).toNat}
    (hν : ∀ x (h : 0 ≤ ind x),
      ν x = (τ x h).cubicalFundamentalClassRel (hG x h) (hj x)
        (by rw [Subtype.range_coe, compl_compl]) (hcol x h))
    (hκ : ∀ x y z (a : M x y) (b : M y z) (c : U z),
      κ x z (ι x y z (a, b), c) = κ x y (a, κ y z (b, c)))
    (hκB : ∀ x y, 0 ≤ ind y → ind y < ind x → ∀ p, κ x y p ∈ (range (j x))ᶜ)
    (hκj : ∀ x y (h₀ : 0 ≤ ind y) (hyx : ind y < ind x),
      IsOpenEmbedding fun r : O x y × W y ↦
        (κ x y).codRestrict (range (j x))ᶜ (hκB x y h₀ hyx) (o x y r.1, j y r.2))
    (hU : ∀ x, 0 < ind x → Dense {a : ↥(range (j x))ᶜ | ∃ y, 0 ≤ ind y ∧ ind y < ind x ∧
      (a : U x) ∈ range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2)})
    (hUκ : ∀ x y y', 0 ≤ ind y' → ind y' < ind x → y' ≠ y →
      Disjoint (range (κ x y')) (range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2)))
    (hUB : ∀ x y (h₀ : 0 ≤ ind y) (hyx : ind y < ind x),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (o x y))ᶜ : Set (TopCat.of (M x y)))).fst ⊗
            (TopPair.ofSubset ((range (j y))ᶜ : Set (TopCat.of (U y)))).fst))
          ((κ x y).codRestrict (range (j x))ᶜ (hκB x y h₀ hyx)))
        ((TopPair.ofSubset ((range (o x y))ᶜ : Set (TopCat.of (M x y)))).prodSubspace
          (TopPair.ofSubset ((range (j y))ᶜ : Set (TopCat.of (U y)))))
        (Subtype.val ⁻¹' range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2))ᶜ)
    (hor : ∀ x y (h₀ : 0 ≤ ind y) (hyx : ind y < ind x) (r : O x y × W y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hκj x y h₀ hyx) r
          ((ind x - ind y - 1).toNat + (ind y).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((σ x y hyx r.1).val ⊗ₜ (τ y h₀ r.2).val))) =
        ((τ x (by omega)).boundary (hG x (by omega)) (hj x)
          (by rw [Subtype.range_coe, compl_compl]) (hcol x (by omega))
          (m := (ind x - ind y - 1).toNat + (ind y).toNat) (by omega) (F := E x)
          ((κ x y).codRestrict _ (hκB x y h₀ hyx) (o x y r.1, j y r.2))).val) :
    ∃ C : CellChainSystem κ S,
      C.IsRepresenting (U := fun x ↦ TopCat.of (U x)) (fun x ↦ (range (j x))ᶜ) ν := by
  have (x : P) : CompactSpace ↥(range (j x))ᶜ :=
    isCompact_iff_compactSpace.1 (hj x).isOpen_range.isClosed_compl.isCompact
  refine CellChainSystem.exists_isRepresenting_of_faces (M := fun x y ↦ TopCat.of (M x y))
    (U := fun x ↦ TopCat.of (U x)) hS (E := E) hE hκ hκB
    (fun x y ↦ range fun r : O x y × W y ↦ κ x y (o x y r.1, j y r.2)) hU hUκ hUB
    fun x y h₀ hyx a ha ↦ ?_
  -- On a face there is no sign.
  rw [hμ x y hyx, hν y h₀, hν x (by omega)]
  exact HomologicalOrientation.face_eq_boundary (σ x y hyx) (τ y h₀)
    (hF x y hyx) (hG y h₀) (ho x y) (hj y) (hcolO x y hyx) (hcol y h₀) (U x)
    (τ x (by omega)) (hG x (by omega)) (hj x) (hcol x (by omega)) (m := (ind x - 1).toNat)
    (by omega) (E := E x) (by omega) (κ x y) (hκB x y h₀ hyx) (hκj x y h₀ hyx)
    (hor x y h₀ hyx) ha _

section Parametrized

variable
    {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type} [∀ x y, TopologicalSpace (M x y)]
    [∀ x y, T2Space (M x y)] [∀ x y, CompactSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)}
    {Q : Type*} [Fintype Q] {indQ : Q → ℤ} {M' : Q → Q → Type} [∀ x y, TopologicalSpace (M' x y)]
    [∀ x y, T2Space (M' x y)] [∀ x y, CompactSpace (M' x y)]
    {ι' : ∀ x y z, C(M' x y × M' y z, M' x z)} {N₀ N₁ H : P → Q → Type}
    [∀ x y, TopologicalSpace (N₀ x y)] [∀ x y, T2Space (N₀ x y)] [∀ x y, CompactSpace (N₀ x y)]
    [∀ x y, TopologicalSpace (N₁ x y)] [∀ x y, T2Space (N₁ x y)] [∀ x y, CompactSpace (N₁ x y)]
    [∀ x y, TopologicalSpace (H x y)] [∀ x y, T2Space (H x y)] [∀ x y, CompactSpace (H x y)]
    {κ₀ : ∀ x y z, C(M x y × N₀ y z, N₀ x z)} {κ₀' : ∀ x y z, C(N₀ x y × M' y z, N₀ x z)}
    {κ₁ : ∀ x y z, C(M x y × N₁ y z, N₁ x z)} {κ₁' : ∀ x y z, C(N₁ x y × M' y z, N₁ x z)}
    {κH : ∀ x y z, C(M x y × H y z, H x z)} {κH' : ∀ x y z, C(H x y × M' y z, H x z)}
    {j₀ : ∀ x y, C(N₀ x y, H x y)} {j₁ : ∀ x y, C(N₁ x y, H x y)}
    {S : TwistingChainSystem ind ι ℤ} {S' : TwistingChainSystem indQ ι' ℤ}
    {T₀ : ContinuationChainSystem κ₀ κ₀' S S'} {T₁ : ContinuationChainSystem κ₁ κ₁' S S'}
    {O : P → P → Type} [∀ x y, TopologicalSpace (O x y)] [∀ x y, T2Space (O x y)]
    {o : ∀ x y, O x y → M x y} (ho : ∀ x y, IsOpenEmbedding (o x y))
    {F : P → P → Type} [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)] [∀ x y, ChartedSpace (F x y) (O x y)]
    (hF : ∀ x y, ind y < ind x → finrank ℝ (F x y) = (ind x - ind y - 1).toNat)
    (hcolO : ∀ x y, ind y < ind x → IsCollared (Subtype.val : ↥(range (o x y))ᶜ → M x y))
    (σ : ∀ x y, ind y < ind x →
      HomologicalOrientation (O x y) (F x y) (ind x - ind y - 1).toNat)
    {μ : ∀ x y, ((TopPair.ofSubset ((range (o x y))ᶜ : Set (TopCat.of (M x y)))).cubicalChainComplex
      ℤ).homology (ind x - ind y - 1).toNat}
    (hμ : ∀ x y (h : ind y < ind x),
      μ x y = (σ x y h).cubicalFundamentalClassRel (hF x y h) (ho x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO x y h))
    (hS : S.IsRepresenting (M := fun x y ↦ TopCat.of (M x y)) (fun x y ↦ (range (o x y))ᶜ) μ)
    {O' : Q → Q → Type} [∀ x y, TopologicalSpace (O' x y)] [∀ x y, T2Space (O' x y)]
    {o' : ∀ x y, O' x y → M' x y} (ho' : ∀ x y, IsOpenEmbedding (o' x y))
    {F' : Q → Q → Type} [∀ x y, NormedAddCommGroup (F' x y)] [∀ x y, NormedSpace ℝ (F' x y)]
    [∀ x y, FiniteDimensional ℝ (F' x y)] [∀ x y, ChartedSpace (F' x y) (O' x y)]
    (hF' : ∀ x y, indQ y < indQ x → finrank ℝ (F' x y) = (indQ x - indQ y - 1).toNat)
    (hcolO' : ∀ x y, indQ y < indQ x → IsCollared (Subtype.val : ↥(range (o' x y))ᶜ → M' x y))
    (σ' : ∀ x y, indQ y < indQ x →
      HomologicalOrientation (O' x y) (F' x y) (indQ x - indQ y - 1).toNat)
    {μ' : ∀ x y, ((TopPair.ofSubset
      ((range (o' x y))ᶜ : Set (TopCat.of (M' x y)))).cubicalChainComplex ℤ).homology
      (indQ x - indQ y - 1).toNat}
    (hμ' : ∀ x y (h : indQ y < indQ x),
      μ' x y = (σ' x y h).cubicalFundamentalClassRel (hF' x y h) (ho' x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO' x y h))
    (hS' : S'.IsRepresenting (M := fun x y ↦ TopCat.of (M' x y)) (fun x y ↦ (range (o' x y))ᶜ)
      μ')
    {O₀ : P → Q → Type} [∀ x y, TopologicalSpace (O₀ x y)] [∀ x y, T2Space (O₀ x y)]
    {o₀ : ∀ x y, O₀ x y → N₀ x y} (ho₀ : ∀ x y, IsOpenEmbedding (o₀ x y))
    {F₀ : P → Q → Type} [∀ x y, NormedAddCommGroup (F₀ x y)] [∀ x y, NormedSpace ℝ (F₀ x y)]
    [∀ x y, FiniteDimensional ℝ (F₀ x y)] [∀ x y, ChartedSpace (F₀ x y) (O₀ x y)]
    (hF₀ : ∀ x y, indQ y ≤ ind x → finrank ℝ (F₀ x y) = (ind x - indQ y).toNat)
    (hcolO₀ : ∀ x y, indQ y ≤ ind x → IsCollared (Subtype.val : ↥(range (o₀ x y))ᶜ → N₀ x y))
    (τ₀ : ∀ x y, indQ y ≤ ind x → HomologicalOrientation (O₀ x y) (F₀ x y) (ind x - indQ y).toNat)
    {ν₀ : ∀ x y, ((TopPair.ofSubset
      ((range (o₀ x y))ᶜ : Set (TopCat.of (N₀ x y)))).cubicalChainComplex ℤ).homology
      (ind x - indQ y).toNat}
    (hν₀ : ∀ x y (h : indQ y ≤ ind x),
      ν₀ x y = (τ₀ x y h).cubicalFundamentalClassRel (hF₀ x y h) (ho₀ x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO₀ x y h))
    (hT₀ : T₀.IsRepresenting (N := fun x y ↦ TopCat.of (N₀ x y)) (fun x y ↦ (range (o₀ x y))ᶜ) ν₀)
    {O₁ : P → Q → Type} [∀ x y, TopologicalSpace (O₁ x y)] [∀ x y, T2Space (O₁ x y)]
    {o₁ : ∀ x y, O₁ x y → N₁ x y} (ho₁ : ∀ x y, IsOpenEmbedding (o₁ x y))
    {F₁ : P → Q → Type} [∀ x y, NormedAddCommGroup (F₁ x y)] [∀ x y, NormedSpace ℝ (F₁ x y)]
    [∀ x y, FiniteDimensional ℝ (F₁ x y)] [∀ x y, ChartedSpace (F₁ x y) (O₁ x y)]
    (hF₁ : ∀ x y, indQ y ≤ ind x → finrank ℝ (F₁ x y) = (ind x - indQ y).toNat)
    (hcolO₁ : ∀ x y, indQ y ≤ ind x → IsCollared (Subtype.val : ↥(range (o₁ x y))ᶜ → N₁ x y))
    (τ₁ : ∀ x y, indQ y ≤ ind x → HomologicalOrientation (O₁ x y) (F₁ x y) (ind x - indQ y).toNat)
    {ν₁ : ∀ x y, ((TopPair.ofSubset
      ((range (o₁ x y))ᶜ : Set (TopCat.of (N₁ x y)))).cubicalChainComplex ℤ).homology
      (ind x - indQ y).toNat}
    (hν₁ : ∀ x y (h : indQ y ≤ ind x),
      ν₁ x y = (τ₁ x y h).cubicalFundamentalClassRel (hF₁ x y h) (ho₁ x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcolO₁ x y h))
    (hT₁ : T₁.IsRepresenting (N := fun x y ↦ TopCat.of (N₁ x y)) (fun x y ↦ (range (o₁ x y))ᶜ) ν₁)

include ho hF hcolO σ hμ hS ho' hF' hcolO' σ' hμ' hS' ho₀ hF₀ hcolO₀ τ₀ hν₀ hT₀ ho₁ hF₁ hcolO₁ τ₁
  hν₁ hT₁

/-- **Representing parametrized chain systems of oriented fundamental classes.** Let `S` and `S'`
be twisting chain systems with integral coefficients representing the relative fundamental classes
`μ x y = [M x y, ∂M x y]` and `μ' x y = [M' x y, ∂M' x y]` of orientations `σ x y` and `σ' x y`
of open subsets `o x y (O x y)` and `o' x y (O' x y)`, and let `T₀` and `T₁` be continuation chain
systems from `S` to `S'` representing the relative fundamental classes
`ν₀ x y = [N₀ x y, ∂N₀ x y]` and `ν₁ x y = [N₁ x y, ∂N₁ x y]` of orientations `τ₀ x y` and
`τ₁ x y` of open subsets `o₀ x y (O₀ x y)` and `o₁ x y (O₁ x y)`, all with collared complements
and of dimensions `ind x - ind y - 1`, `indQ x - indQ y - 1`, `ind x - indQ y` and
`ind x - indQ y`. Suppose that:

* each `H x y` is a compact Hausdorff space containing an open subset `j x y (W x y)`, a copy of
  `W x y`, whose complement is the boundary `∂H x y`; when `indQ y ≤ ind x + 1`, `W x y` is a
  manifold of dimension `ind x - indQ y + 1` with an orientation `ρ x y`, `∂H x y` is collared and
  `θ x y` is the integral relative fundamental class `[H x y, ∂H x y]` of `ρ x y`, read in
  normalized cubical homology, and when `indQ y ≤ ind x`, `∂H x y` is a manifold of dimension
  `ind x - indQ y`;
* the composition maps `κH x z y : M x z × H z y → H x y` and `κH' x w y : H x w × M' w y → H x y`
  are associative, the inclusions `j₀ x y : N₀ x y → H x y` and `j₁ x y : N₁ x y → H x y` of the
  two ends are compatible with the composition maps, and for `indQ y ≤ ind x` the ends, the left
  faces with `indQ y ≤ ind z + 1` and `ind z < ind x`, and the right faces with `indQ y < indQ w`
  and `indQ w ≤ ind x + 1` land in `∂H x y` and are open embeddings `φ` into `∂H x y` on the
  interiors `O₀ x y`, `O₁ x y`, `O x z × W z y` and `W x w × O' w y`;
* the interiors of the faces are together dense in `∂H x y`, each face misses the interior of
  every other face, and each face map carries the boundary of its source off the interior of its
  face;
* at each point `r` of the interior of a face, the local orientation of the orientation of that
  interior, carried along `φ`, is a sign times the local orientation of the boundary orientation of
  `∂H x y` at `φ r` (`TauCeti.HomologicalOrientation.boundary`): the sign is `-1` for `τ₀ x y` on
  the end `j₀`, `+1` for `τ₁ x y` on the end `j₁`, `(-1) ^ (ind x - ind z)` for the product
  orientation of `σ x z` and `ρ z y` on a left face, and `(-1) ^ (ind x - indQ w)` for the product
  orientation of `ρ x w` and `σ' w y` on a right face.

Then some parametrized chain system between `T₀` and `T₁` with integral coefficients represents the
classes `θ`. For the compactified spaces of trajectories of a one-parameter family of homotopies
between two Morse functions, once their face orientations are shown to satisfy these relations,
this gives the integral fundamental chains whose push-forwards form the parametrized cocycle, and so
the chain homotopy, between the continuation cocycles of the two homotopies at the ends of the
family (BDHO, Chapter 6). -/
theorem ParametrizedChainSystem.exists_isRepresenting_of_boundaryOrientation
    {W : P → Q → Type} [∀ x y, TopologicalSpace (W x y)] [∀ x y, T2Space (W x y)]
    {j : ∀ x y, W x y → H x y} (hj : ∀ x y, IsOpenEmbedding (j x y))
    {G : P → Q → Type} [∀ x y, NormedAddCommGroup (G x y)] [∀ x y, NormedSpace ℝ (G x y)]
    [∀ x y, FiniteDimensional ℝ (G x y)] [∀ x y, ChartedSpace (G x y) (W x y)]
    (hG : ∀ x y, indQ y ≤ ind x + 1 → finrank ℝ (G x y) = (ind x - indQ y + 1).toNat)
    {E : P → Q → Type} [∀ x y, NormedAddCommGroup (E x y)] [∀ x y, NormedSpace ℝ (E x y)]
    [∀ x y, FiniteDimensional ℝ (E x y)] [∀ x y, ChartedSpace (E x y) ↥(range (j x y))ᶜ]
    (hE : ∀ x y, indQ y ≤ ind x → finrank ℝ (E x y) = (ind x - indQ y).toNat)
    (hcol : ∀ x y, indQ y ≤ ind x + 1 → IsCollared (Subtype.val : ↥(range (j x y))ᶜ → H x y))
    (ρ : ∀ x y, indQ y ≤ ind x + 1 →
      HomologicalOrientation (W x y) (G x y) (ind x - indQ y + 1).toNat)
    {θ : ∀ x y, ((TopPair.ofSubset ((range (j x y))ᶜ : Set (TopCat.of (H x y)))).cubicalChainComplex
      ℤ).homology (ind x - indQ y + 1).toNat}
    (hθ : ∀ x y (h : indQ y ≤ ind x + 1),
      θ x y = (ρ x y h).cubicalFundamentalClassRel (hG x y h) (hj x y)
        (by rw [Subtype.range_coe, compl_compl]) (hcol x y h))
    (hκH : ∀ x w z y (a : M x w) (b : M w z) (c : H z y),
      κH x z y (ι x w z (a, b), c) = κH x w y (a, κH w z y (b, c)))
    (hκHκH' : ∀ x w z y (a : M x w) (b : H w z) (c : M' z y),
      κH' x z y (κH x w z (a, b), c) = κH x w y (a, κH' w z y (b, c)))
    (hκH' : ∀ x w z y (a : H x w) (b : M' w z) (c : M' z y),
      κH' x z y (κH' x w z (a, b), c) = κH' x w y (a, ι' w z y (b, c)))
    (hj₀κ : ∀ x z y (u : M x z) (v : N₀ z y), j₀ x y (κ₀ x z y (u, v)) = κH x z y (u, j₀ z y v))
    (hj₀κ' : ∀ x z y (u : N₀ x z) (v : M' z y),
      j₀ x y (κ₀' x z y (u, v)) = κH' x z y (j₀ x z u, v))
    (hj₁κ : ∀ x z y (u : M x z) (v : N₁ z y), j₁ x y (κ₁ x z y (u, v)) = κH x z y (u, j₁ z y v))
    (hj₁κ' : ∀ x z y (u : N₁ x z) (v : M' z y),
      j₁ x y (κ₁' x z y (u, v)) = κH' x z y (j₁ x z u, v))
    (hj₀C : ∀ x y, indQ y ≤ ind x → ∀ p, j₀ x y p ∈ (range (j x y))ᶜ)
    (hj₁C : ∀ x y, indQ y ≤ ind x → ∀ p, j₁ x y p ∈ (range (j x y))ᶜ)
    (hκHC : ∀ x z y, indQ y ≤ ind z + 1 → ind z < ind x → ∀ p, κH x z y p ∈ (range (j x y))ᶜ)
    (hκH'C : ∀ x w y, indQ y < indQ w → indQ w ≤ ind x + 1 → ∀ p,
      κH' x w y p ∈ (range (j x y))ᶜ)
    (hj₀j : ∀ x y (hxy : indQ y ≤ ind x), IsOpenEmbedding fun r : O₀ x y ↦
      (j₀ x y).codRestrict (range (j x y))ᶜ (hj₀C x y hxy) (o₀ x y r))
    (hj₁j : ∀ x y (hxy : indQ y ≤ ind x), IsOpenEmbedding fun r : O₁ x y ↦
      (j₁ x y).codRestrict (range (j x y))ᶜ (hj₁C x y hxy) (o₁ x y r))
    (hκHj : ∀ x z y (hyz : indQ y ≤ ind z + 1) (hzx : ind z < ind x),
      IsOpenEmbedding fun r : O x z × W z y ↦
        (κH x z y).codRestrict (range (j x y))ᶜ (hκHC x z y hyz hzx) (o x z r.1, j z y r.2))
    (hκH'j : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x + 1),
      IsOpenEmbedding fun r : W x w × O' w y ↦
        (κH' x w y).codRestrict (range (j x y))ᶜ (hκH'C x w y hyw hwx) (j x w r.1, o' w y r.2))
    (hU : ∀ x y, indQ y ≤ ind x → Dense {a : ↥(range (j x y))ᶜ |
      (a : H x y) ∈ (range fun r : O₀ x y ↦ j₀ x y (o₀ x y r)) ∨
        (a : H x y) ∈ (range fun r : O₁ x y ↦ j₁ x y (o₁ x y r)) ∨
        (∃ z, indQ y ≤ ind z + 1 ∧ ind z < ind x ∧
          (a : H x y) ∈ range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2)) ∨
        ∃ w, indQ y < indQ w ∧ indQ w ≤ ind x + 1 ∧
          (a : H x y) ∈ range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)})
    (hV₀j₁ : ∀ x y, indQ y ≤ ind x →
      Disjoint (range (j₁ x y)) (range fun r : O₀ x y ↦ j₀ x y (o₀ x y r)))
    (hV₀κH : ∀ x z y, indQ y ≤ ind z + 1 → ind z < ind x →
      Disjoint (range (κH x z y)) (range fun r : O₀ x y ↦ j₀ x y (o₀ x y r)))
    (hV₀κH' : ∀ x w y, indQ y < indQ w → indQ w ≤ ind x + 1 →
      Disjoint (range (κH' x w y)) (range fun r : O₀ x y ↦ j₀ x y (o₀ x y r)))
    (hV₁j₀ : ∀ x y, indQ y ≤ ind x →
      Disjoint (range (j₀ x y)) (range fun r : O₁ x y ↦ j₁ x y (o₁ x y r)))
    (hV₁κH : ∀ x z y, indQ y ≤ ind z + 1 → ind z < ind x →
      Disjoint (range (κH x z y)) (range fun r : O₁ x y ↦ j₁ x y (o₁ x y r)))
    (hV₁κH' : ∀ x w y, indQ y < indQ w → indQ w ≤ ind x + 1 →
      Disjoint (range (κH' x w y)) (range fun r : O₁ x y ↦ j₁ x y (o₁ x y r)))
    (hUj₀ : ∀ x z y, indQ y ≤ ind x → Disjoint (range (j₀ x y))
      (range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2)))
    (hUj₁ : ∀ x z y, indQ y ≤ ind x → Disjoint (range (j₁ x y))
      (range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2)))
    (hUκH : ∀ x z z' y, indQ y ≤ ind z' + 1 → ind z' < ind x → z' ≠ z →
      Disjoint (range (κH x z' y)) (range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2)))
    (hUκH' : ∀ x z w y, indQ y < indQ w → indQ w ≤ ind x + 1 →
      Disjoint (range (κH' x w y))
        (range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2)))
    (hU'j₀ : ∀ x w y, indQ y ≤ ind x → Disjoint (range (j₀ x y))
      (range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)))
    (hU'j₁ : ∀ x w y, indQ y ≤ ind x → Disjoint (range (j₁ x y))
      (range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)))
    (hU'κH : ∀ x w z y, indQ y ≤ ind z + 1 → ind z < ind x →
      Disjoint (range (κH x z y))
        (range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)))
    (hU'κH' : ∀ x w w' y, indQ y < indQ w' → indQ w' ≤ ind x + 1 → w' ≠ w →
      Disjoint (range (κH' x w' y))
        (range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)))
    (hV₀B : ∀ x y (hxy : indQ y ≤ ind x),
      MapsTo (TopCat.ofHom (X := N₀ x y)
          ((j₀ x y).codRestrict (range (j x y))ᶜ (hj₀C x y hxy)))
        (range (o₀ x y))ᶜ (Subtype.val ⁻¹' range fun r : O₀ x y ↦ j₀ x y (o₀ x y r))ᶜ)
    (hV₁B : ∀ x y (hxy : indQ y ≤ ind x),
      MapsTo (TopCat.ofHom (X := N₁ x y)
          ((j₁ x y).codRestrict (range (j x y))ᶜ (hj₁C x y hxy)))
        (range (o₁ x y))ᶜ (Subtype.val ⁻¹' range fun r : O₁ x y ↦ j₁ x y (o₁ x y r))ᶜ)
    (hUC : ∀ x z y (hyz : indQ y ≤ ind z + 1) (hzx : ind z < ind x),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (o x z))ᶜ : Set (TopCat.of (M x z)))).fst ⊗
            (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (H z y)))).fst))
          ((κH x z y).codRestrict (range (j x y))ᶜ (hκHC x z y hyz hzx)))
        ((TopPair.ofSubset ((range (o x z))ᶜ : Set (TopCat.of (M x z)))).prodSubspace
          (TopPair.ofSubset ((range (j z y))ᶜ : Set (TopCat.of (H z y)))))
        (Subtype.val ⁻¹' range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2))ᶜ)
    (hU'C : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x + 1),
      MapsTo (TopCat.ofHom
          (X := ↑((TopPair.ofSubset ((range (j x w))ᶜ : Set (TopCat.of (H x w)))).fst ⊗
            (TopPair.ofSubset ((range (o' w y))ᶜ : Set (TopCat.of (M' w y)))).fst))
          ((κH' x w y).codRestrict (range (j x y))ᶜ (hκH'C x w y hyw hwx)))
        ((TopPair.ofSubset ((range (j x w))ᶜ : Set (TopCat.of (H x w)))).prodSubspace
          (TopPair.ofSubset ((range (o' w y))ᶜ : Set (TopCat.of (M' w y)))))
        (Subtype.val ⁻¹' range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2))ᶜ)
    (hor₀ : ∀ x y (hxy : indQ y ≤ ind x) (r : O₀ x y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hj₀j x y hxy) r
          (ind x - indQ y).toNat).hom (τ₀ x y hxy r).val =
        (1 : ℤ).negOnePow • ((ρ x y (Int.le_add_one hxy)).boundary (hG x y (Int.le_add_one hxy))
          (hj x y) (by rw [Subtype.range_coe, compl_compl]) (hcol x y (Int.le_add_one hxy))
          (m := (ind x - indQ y).toNat)
          (Int.toNat_add_nat (sub_nonneg.2 hxy) 1).symm (F := E x y)
          ((j₀ x y).codRestrict _ (hj₀C x y hxy) (o₀ x y r))).val)
    (hor₁ : ∀ x y (hxy : indQ y ≤ ind x) (r : O₁ x y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hj₁j x y hxy) r
          (ind x - indQ y).toNat).hom (τ₁ x y hxy r).val =
        ((ρ x y (Int.le_add_one hxy)).boundary (hG x y (Int.le_add_one hxy)) (hj x y)
          (by rw [Subtype.range_coe, compl_compl]) (hcol x y (Int.le_add_one hxy))
          (m := (ind x - indQ y).toNat)
          (Int.toNat_add_nat (sub_nonneg.2 hxy) 1).symm (F := E x y)
          ((j₁ x y).codRestrict _ (hj₁C x y hxy) (o₁ x y r))).val)
    (hor : ∀ x z y (hyz : indQ y ≤ ind z + 1) (hzx : ind z < ind x) (r : O x z × W z y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hκHj x z y hyz hzx) r
          ((ind x - ind z - 1).toNat + (ind z - indQ y + 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((σ x z hzx r.1).val ⊗ₜ (ρ z y hyz r.2).val))) =
        (ind x - ind z).negOnePow •
          ((ρ x y (by omega)).boundary (hG x y (by omega)) (hj x y)
            (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega))
            (m := (ind x - ind z - 1).toNat + (ind z - indQ y + 1).toNat) (by omega)
            (F := E x y)
            ((κH x z y).codRestrict _ (hκHC x z y hyz hzx) (o x z r.1, j z y r.2))).val)
    (hor' : ∀ x w y (hyw : indQ y < indQ w) (hwx : indQ w ≤ ind x + 1) (r : W x w × O' w y),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) (hκH'j x w y hyw hwx) r
          ((ind x - indQ w + 1).toNat + (indQ w - indQ y - 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((ρ x w hwx r.1).val ⊗ₜ (σ' w y hyw r.2).val))) =
        (ind x - indQ w).negOnePow •
          ((ρ x y (by omega)).boundary (hG x y (by omega)) (hj x y)
            (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega))
            (m := (ind x - indQ w + 1).toNat + (indQ w - indQ y - 1).toNat) (by omega)
            (F := E x y)
            ((κH' x w y).codRestrict _ (hκH'C x w y hyw hwx) (j x w r.1, o' w y r.2))).val) :
    ∃ η : ParametrizedChainSystem κH κH' j₀ j₁ T₀ T₁,
      η.IsRepresenting (H := fun x y ↦ TopCat.of (H x y)) (fun x y ↦ (range (j x y))ᶜ) θ := by
  have (x : P) (y : Q) : CompactSpace ↥(range (j x y))ᶜ :=
    isCompact_iff_compactSpace.1 (hj x y).isOpen_range.isClosed_compl.isCompact
  refine ParametrizedChainSystem.exists_isRepresenting_of_faces
    (M := fun x y ↦ TopCat.of (M x y)) (M' := fun x y ↦ TopCat.of (M' x y))
    (N₀ := fun x y ↦ TopCat.of (N₀ x y)) (N₁ := fun x y ↦ TopCat.of (N₁ x y))
    (H := fun x y ↦ TopCat.of (H x y)) hS hS' hT₀ hT₁ (E := E) hE hκH hκHκH' hκH' hj₀κ hj₀κ' hj₁κ
    hj₁κ' hj₀C hj₁C hκHC hκH'C (fun x y ↦ range fun r : O₀ x y ↦ j₀ x y (o₀ x y r))
    (fun x y ↦ range fun r : O₁ x y ↦ j₁ x y (o₁ x y r))
    (fun x z y ↦ range fun r : O x z × W z y ↦ κH x z y (o x z r.1, j z y r.2))
    (fun x w y ↦ range fun r : W x w × O' w y ↦ κH' x w y (j x w r.1, o' w y r.2)) hU hV₀j₁
    hV₀κH hV₀κH' hV₁j₀ hV₁κH hV₁κH' hUj₀ hUj₁ hUκH hUκH' hU'j₀ hU'j₁ hU'κH hU'κH' hV₀B hV₁B
    hUC hU'C (fun x y hxy a ha ↦ ?_) (fun x y hxy a ha ↦ ?_) (fun x z y hyz hzx a ha ↦ ?_)
    fun x w y hyw hwx a ha ↦ ?_
  · -- On the end `j₀` the sign is `-1`.
    rw [hν₀ x y hxy, hθ x y (by omega)]
    refine (HomologicalOrientation.end_eq_negOnePow_smul_boundary (τ₀ x y hxy) (hF₀ x y hxy)
      (ho₀ x y) (hcolO₀ x y hxy) (H x y) (ρ x y (by omega)) (hG x y (by omega)) (hj x y)
      (hcol x y (by omega)) (by omega) (E := E x y) (j₀ x y) (hj₀C x y hxy) (hj₀j x y hxy) 1
      (hor₀ x y hxy) ha _).trans ?_
    simp [Units.smul_def]
  · rw [hν₁ x y hxy, hθ x y (by omega)]
    exact HomologicalOrientation.end_eq_boundary (τ₁ x y hxy) (hF₁ x y hxy)
      (ho₁ x y) (hcolO₁ x y hxy) (H x y) (ρ x y (by omega)) (hG x y (by omega)) (hj x y)
      (hcol x y (by omega)) (by omega) (E := E x y) (j₁ x y) (hj₁C x y hxy) (hj₁j x y hxy)
      (hor₁ x y hxy) ha _
  · rw [hμ x z hzx, hθ z y hyz, hθ x y (by omega)]
    exact HomologicalOrientation.face_eq_negOnePow_smul_boundary (σ x z hzx) (ρ z y hyz)
      (hF x z hzx) (hG z y hyz) (ho x z) (hj z y) (hcolO x z hzx) (hcol z y hyz) (H x y)
      (ρ x y (by omega)) _ (hj x y) (hcol x y (by omega)) _ _ (κH x z y) (hκHC x z y hyz hzx)
      (hκHj x z y hyz hzx) _ (hor x z y hyz hzx) ha _
  · rw [hμ' w y hyw, hθ x w hwx, hθ x y (by omega)]
    exact HomologicalOrientation.face_eq_negOnePow_smul_boundary (ρ x w hwx) (σ' w y hyw)
      (hG x w hwx) (hF' w y hyw) (hj x w) (ho' w y) (hcol x w hwx) (hcolO' w y hyw) (H x y)
      (ρ x y (by omega)) _ (hj x y) (hcol x y (by omega)) _ _ (κH' x w y) (hκH'C x w y hyw hwx)
      (hκH'j x w y hyw hwx) _ (hor' x w y hyw hwx) ha _

end Parametrized

end TauCeti
