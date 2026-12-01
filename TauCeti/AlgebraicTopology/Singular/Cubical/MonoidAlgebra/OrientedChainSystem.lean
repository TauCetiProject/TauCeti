/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FaceGluing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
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

## Main definitions

* `TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`: the relative fundamental class in
  integral relative cubical homology.

## Main results

* `TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`: integral
  representing twisting chain systems of the relative fundamental classes exist when the boundary
  orientation of each face is `(-1) ^ (ind x - ind z)` times its product orientation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and the
  orientation relation (5.11), the representing chain systems of compactified trajectory spaces
  with orientations.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), Lemma 2.2, the representing chain systems over `ℤ/2`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Module TopPair HomologicalComplex MonoidalCategory
open scoped TensorProduct

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M] {n : ℕ}
  (o : HomologicalOrientation M F n) (hn : finrank ℝ F = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The relative fundamental class in relative cubical homology.** The relative fundamental class
`[X, ∂X]` of `TauCeti.HomologicalOrientation.fundamentalClassRel`, read with coefficients `ℤ` and
carried to the normalized cubical homology `Hₙ(X, ∂X; ℤ)` by the cubical–singular comparison. -/
def cubicalFundamentalClassRel :
    ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalChainComplex ℤ).homology n :=
  (TopPair.singularCubicalHomologyIso ℤ _ n).hom
    ((TopPair.uliftIntSingularHomologyIso _ n).hom (o.fundamentalClassRel hn hι hιf hf))

/-- Read in singular homology through the cubical–singular comparison, the cubical relative
fundamental class is the relative fundamental class with coefficients `ℤ`. -/
theorem singularCubicalHomologyIso_inv_cubicalFundamentalClassRel :
    (TopPair.singularCubicalHomologyIso ℤ _ n).inv.hom
        (o.cubicalFundamentalClassRel hn hι hιf hf) =
      (TopPair.uliftIntSingularHomologyIso _ n).hom (o.fundamentalClassRel hn hι hιf hf) := by
  rw [cubicalFundamentalClassRel, Iso.hom_inv_id_apply]

/-- The interior `ι(M)` is the complement of the boundary `X ∖ ι(M)`, the image of its inclusion. -/
private lemma range_eq_compl_range_subtypeVal {X M : Type*} (ι : M → X) :
    range ι = (range (Subtype.val : ↥(range ι)ᶜ → X))ᶜ := by
  rw [Subtype.range_coe, compl_compl]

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
  have h₁ : (⟨ι₁, hι₁.continuous⟩ : C(N₁, X₁)) ⁻¹' {ι₁ r.1} ⊆ {r.1} := by
    rw [ContinuousMap.coe_mk, ← image_singleton, hι₁.injective.preimage_image]
  have h₂ : (⟨ι₂, hι₂.continuous⟩ : C(N₂, X₂)) ⁻¹' {ι₂ r.2} ⊆ {r.2} := by
    rw [ContinuousMap.coe_mk, ← image_singleton, hι₂.injective.preimage_image]
  rw [o₁.localHomologyRestriction_uliftInt_fundamentalClassRel hp hι₁
      (range_eq_compl_range_subtypeVal ι₁) hcol₁ r.1 h₁,
    o₂.localHomologyRestriction_uliftInt_fundamentalClassRel hq hι₂
      (range_eq_compl_range_subtypeVal ι₂) hcol₂ r.2 h₂]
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
      erw [Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst]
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
private theorem face_eq_negOnePow_smul_boundary (X : Type) [TopologicalSpace X] [T2Space X]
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
      e.negOnePow • hpq ▸ (o.boundary hn hι (range_eq_compl_range_subtypeVal ι) hcol hnm (E := E)
        (f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))).val)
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
            (o₁.cubicalFundamentalClassRel hp hι₁ (range_eq_compl_range_subtypeVal ι₁) hcol₁ ⊗ₜ
              o₂.cubicalFundamentalClassRel hq hι₂ (range_eq_compl_range_subtypeVal ι₂) hcol₂))) =
      e.negOnePow • (homologyMap (cokernel.π ((normalizedCubicalChainComplex ℤ).map
          (TopPair.ofSubset ({a}ᶜ : Set ↥(range ι)ᶜ)).map)) m).hom
        (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n m hnm).hom
          (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol)) := by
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
  simp only [cubicalFundamentalClassRel, Iso.hom_inv_id_apply] at hL
  have hR := singularHomologyMap_singularHomologyKunnethPair_fundamentalClassRel o₁ o₂ hp hq hι₁
    hι₂ hcol₁ hcol₂ (f.codRestrict (range ι)ᶜ hf) hφ r
    (mapsTo_compl_singleton_of_mapsTo_prodSubspace _ hφ.injective r h)
  rw [hor r] at hR
  -- The boundary of the relative fundamental class of `X` is the boundary orientation.
  have hδ := o.uliftIntSingularHomologyIso_hom_coe_boundary_apply hn hι
    (range_eq_compl_range_subtypeVal ι) hcol hnm (E := E)
    (f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2))
  have e₁ := congr(($(TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv ℤ
    (TopPair.ofSubset (X := TopCat.of ↥(range ι)ᶜ) {f.codRestrict (range ι)ᶜ hf (ι₁ r.1, ι₂ r.2)}ᶜ)
      (p + q))).hom (((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).cubicalHomologyδ ℤ n
        (p + q) hnm).hom
          (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol)))
  have e₂ := congr(($(TopPair.singularCubicalHomologyIso_inv_singularHomologyδ ℤ
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) n (p + q) hnm)).hom
      (o.cubicalFundamentalClassRel hn hι (range_eq_compl_range_subtypeVal ι) hcol))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [cubicalFundamentalClassRel, Iso.hom_inv_id_apply] at e₂
  simp only [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom, map_zsmul_unit]
  refine (hL.trans hR).trans ?_
  rw [map_zsmul_unit]
  congr 1
  refine Eq.trans ?_ e₁.symm
  rw [cubicalFundamentalClassRel]
  exact hδ.trans ((singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).trans
    (congrArg _ e₂))

end Face

end HomologicalOrientation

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
compactified trajectory spaces of a Morse function this is the existence of integral representing
chain systems (BDHO, Proposition 5.2.6, with the orientations of relation (5.11)). -/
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
      (ind x - ind z).negOnePow • (show (ind x - ind z - 1).toNat + (ind z - ind y - 1).toNat =
          (ind x - ind y - 2).toNat by omega) ▸
        ((o x y (by omega)).boundary (hF x y (by omega)) (hj x y)
          (by rw [Subtype.range_coe, compl_compl]) (hcol x y (by omega)) (E := E x y)
          (show (ind x - ind y - 2).toNat + 1 = (ind x - ind y - 1).toNat by omega)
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

end TauCeti
