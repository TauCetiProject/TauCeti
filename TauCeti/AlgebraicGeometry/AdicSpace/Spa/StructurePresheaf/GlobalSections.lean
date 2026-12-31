/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial

/-!
# Global sections of the presentation limit are `A`

Let `A` be a complete Hausdorff Huber ring and `A⁺` a subring of power-bounded elements. This file
identifies the value of `presentationLimitPresheaf` on the whole adic spectrum `X = Spa(A,A⁺)`
with `A` itself, as an isomorphism of complete separated topological rings, and says which map
realises it: the canonical map from `A` to the sections over an open. This is Wedhorn's
`𝒪_X(X) = A` for a complete affinoid ring, stated for `presentationLimit`.

## The argument

The restriction morphisms of refinements are compatible with the structure maps `A → A⟨p⟩` of the
presentations `p`. These therefore induce a continuous ring homomorphism from `A` to the sections
over any open `V`, `toPresentationLimitTopHom`, for which `A` need not be complete. For complete
Hausdorff `A` it is a morphism `toPresentationLimit : A ⟶ presentationLimit V` of
`CompleteSeparatedTopCommRingCat`.

At `V = ⊤` take the trivial presentation `({1}, 1)`. Its rational subset `R({1}/1)` is the whole
spectrum (`rationalSubset_singleton_one`), so the projection of the limit at it is an isomorphism
(`isIso_presentationLimitπ`); and for complete Hausdorff `A` its structure map `A → A⟨1/1⟩` is an
isomorphism (`toCompletionLocHomeomorphDenomOne`, a consequence of the universal property of
`A⟨T/s⟩`). Since `toPresentationLimit` followed by that projection is that structure map, it is
itself an isomorphism.

## Main definitions

* `TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom` : the structure map
  `A → A⟨p⟩` as a morphism of `CompleteSeparatedTopCommRingCat`.
* `TauCeti.ValuationSpectrum.toPresentationLimitTopHom` : the canonical continuous ring homomorphism
  `A → presentationLimit V`, for a Huber ring `A`, not necessarily complete.
* `TauCeti.ValuationSpectrum.toPresentationLimit` : the canonical map `A ⟶ presentationLimit V` for
  complete Hausdorff `A`.
* `TauCeti.ValuationSpectrum.presentationLimitTopIso` : the isomorphism
  `presentationLimit Aplus ⊤ ≅ A`.

## Main results

* `TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_completionLocObjHom`
  and `TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_restrictionHom` :
  comparison and restriction morphisms commute with the structure maps.
* `TauCeti.ValuationSpectrum.toPresentationLimitTopHom_comp_presentationLimitPresheaf_map` : the
  canonical map is compatible with the restriction maps of `presentationLimitPresheaf`.
* `TauCeti.ValuationSpectrum.toPresentationLimit_comp_πToPresentation` and
  `TauCeti.ValuationSpectrum.toPresentationLimit_comp_presentationLimitMap` : the canonical map
  projects to the structure maps and commutes with restriction.
* `TauCeti.ValuationSpectrum.toCompletionLocTopHom_comp_presentationLimitRationalIso_inv` : over a
  rational open `R(p)`, the canonical map is the structure map `A → A⟨p⟩`; for complete Hausdorff
  `A` this is `toCompletionLocObjHom_comp_presentationLimitRationalIso_inv`.
* `TauCeti.ValuationSpectrum.presentationLimit_spaBasicOpen_hom_ext` : morphisms out of the
  sections over a rational open are determined by their composites with the canonical map from `A`,
  which need not be complete.
* `TauCeti.ValuationSpectrum.isIso_toPresentationLimit_top` : on the whole spectrum the canonical
  map is an isomorphism.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1, where `𝒪_X(X) = A` for a
  complete affinoid ring is the case `U = X = R({1}/1)` of `𝒪_X(U) = A_U`.
-/

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace

public section

universe v

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

/-! ### The canonical map from a Huber ring, not necessarily complete -/

section TopHom

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} (Aplus : Subring A)

/-- **The canonical map `A → presentationLimit V`** as a continuous ring homomorphism, for a Huber
ring `A`, not necessarily complete: it is induced by the structure maps `A → A⟨T/s⟩` of the
presentations refining `V`. For complete Hausdorff `A` it is `toPresentationLimit`
(`toPresentationLimit_hom`). -/
noncomputable def toPresentationLimitTopHom (V : Opens ↥(spa Aplus)) :
    TopCommRingCat.of A ⟶ (presentationLimit (P := P) Aplus V).obj :=
  presentationLimitLiftTopHom (fun i ↦ i.pres.toCompletionLocTopHom)
    fun f ↦ Presentation.toCompletionLocTopHom_comp_restrictionHom f.le

/-- The canonical map projects to the structure maps `A → A⟨T/s⟩`. -/
@[reassoc (attr := simp)]
theorem toPresentationLimitTopHom_comp_πToPresentation (V : Opens ↥(spa Aplus))
    (i : PresentationIndex (P := P) Aplus V) :
    toPresentationLimitTopHom Aplus V ≫ (presentationLimitπToPresentation Aplus V i).hom =
      i.pres.toCompletionLocTopHom :=
  presentationLimitLiftTopHom_comp_πToPresentation _
    (fun f ↦ Presentation.toCompletionLocTopHom_comp_restrictionHom f.le) i

/-- The canonical map commutes with restriction. -/
@[reassoc (attr := simp)]
theorem toPresentationLimitTopHom_comp_presentationLimitMap {V V' : Opens ↥(spa Aplus)}
    (h : V' ≤ V) :
    toPresentationLimitTopHom Aplus V ≫ (presentationLimitMap (P := P) h).hom =
      toPresentationLimitTopHom Aplus V' := by
  refine presentationLimit_topHom_ext fun i ↦ ?_
  rw [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    presentationLimitMap_comp_πToPresentation, ObjectProperty.FullSubcategory.comp_hom,
    toPresentationLimitTopHom_comp_πToPresentation_assoc,
    toPresentationLimitTopHom_comp_πToPresentation]
  exact Presentation.toCompletionLocTopHom_comp_eqToHom_hom (presentationIndexRestrict_obj_pres h i)

/-- The canonical map to the sections of the structure presheaf commutes with the restriction maps
of the presheaf. -/
@[reassoc]
theorem toPresentationLimitTopHom_comp_presentationLimitPresheaf_map
    {U V : (Opens ↥(spa Aplus))ᵒᵖ} (i : U ⟶ V) :
    (toPresentationLimitTopHom Aplus U.unop ≫
        (eqToHom (presentationLimitPresheaf_obj P Aplus U).symm).hom) ≫
        ((presentationLimitPresheaf P Aplus).map i).hom =
      toPresentationLimitTopHom Aplus V.unop ≫
        (eqToHom (presentationLimitPresheaf_obj P Aplus V).symm).hom := by
  rw [presentationLimitPresheaf_map, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ObjectProperty.FullSubcategory.comp_hom,
    toPresentationLimitTopHom_comp_presentationLimitMap_assoc]

/-- **The canonical map over a rational open is the structure map**: read through
`presentationLimitRationalIso`, the canonical map from `A`, not necessarily complete, to the
sections over `R(p)` is the structure map `A → A⟨p⟩`. -/
@[reassoc]
theorem toCompletionLocTopHom_comp_presentationLimitRationalIso_inv
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    p.toCompletionLocTopHom ≫ (presentationLimitRationalIso Aplus hAplus p hp).inv.hom =
      toPresentationLimitTopHom Aplus (spaBasicOpen Aplus p.num p.den) := by
  rw [← toPresentationLimitTopHom_comp_πToPresentation Aplus _ ⟨p, hp, le_rfl⟩, Category.assoc,
    ← presentationLimitRationalIso_hom Aplus hAplus, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.hom_inv_id, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]

/-- **Morphisms out of the sections over a rational open are determined on `A`**: two morphisms
out of `presentationLimit (R(p))` into a complete separated topological ring agree once they agree
after the canonical map from `A`, which need not be complete. The sections over `R(p)` are `A⟨p⟩`,
in which the image of `A[1/s]` is dense. -/
theorem presentationLimit_spaBasicOpen_hom_ext (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    {X : CompleteSeparatedTopCommRingCat.{v}}
    {f g : presentationLimit (P := P) Aplus (spaBasicOpen Aplus p.num p.den) ⟶ X}
    (h : toPresentationLimitTopHom Aplus _ ≫ f.hom =
      toPresentationLimitTopHom Aplus _ ≫ g.hom) : f = g := by
  rw [← (presentationLimitRationalIso Aplus hAplus p hp).hom_inv_id_assoc f,
    ← (presentationLimitRationalIso Aplus hAplus p hp).hom_inv_id_assoc g]
  refine congrArg _ (p.hom_ext ?_)
  -- through `presentationLimitRationalIso`, the canonical map is the structure map `A → A⟨p⟩`
  rwa [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toCompletionLocTopHom_comp_presentationLimitRationalIso_inv_assoc,
    toCompletionLocTopHom_comp_presentationLimitRationalIso_inv_assoc]

end TopHom

variable {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] {P : PairOfDefinition A}

/-! ### The canonical map from `A` to the sections over an open -/

variable (Aplus : Subring A)

/-- **The canonical map `A ⟶ presentationLimit V`**: the lift of the cone formed by the structure
maps `A → A⟨T/s⟩` of the presentations refining `V`: Wedhorn's map `A → 𝒪_X(V)`, stated for
`presentationLimit`. -/
noncomputable def toPresentationLimit (V : Opens ↥(spa Aplus)) :
    CompleteSeparatedTopCommRingCat.of A ⟶ presentationLimit (P := P) Aplus V :=
  ObjectProperty.homMk
    (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A) ≫ toPresentationLimitTopHom Aplus V)

/-- For complete Hausdorff `A`, `toPresentationLimit` is the continuous ring homomorphism
`toPresentationLimitTopHom`. -/
theorem toPresentationLimit_hom (V : Opens ↥(spa Aplus)) :
    (toPresentationLimit (P := P) Aplus V).hom =
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A) ≫ toPresentationLimitTopHom Aplus V :=
  (rfl)

/-- **The canonical map projects to the structure maps**: its component at a presentation
refining `V` is the structure map `A → A⟨T/s⟩`. -/
@[reassoc (attr := simp)]
theorem toPresentationLimit_comp_πToPresentation (V : Opens ↥(spa Aplus))
    (i : PresentationIndex (P := P) Aplus V) :
    toPresentationLimit Aplus V ≫ presentationLimitπToPresentation Aplus V i =
      i.pres.toCompletionLocObjHom := by
  apply InducedCategory.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, toPresentationLimit_hom, Category.assoc,
    toPresentationLimitTopHom_comp_πToPresentation, Presentation.toCompletionLocObjHom_hom,
    Presentation.toCompletionLocTopHom_eq]

/-- **The canonical map commutes with restriction**: restricting the image of `A` in the sections
over `V` to `W ≤ V` gives its image in the sections over `W`. -/
@[reassoc (attr := simp)]
theorem toPresentationLimit_comp_presentationLimitMap {V W : Opens ↥(spa Aplus)} (h : W ≤ V) :
    toPresentationLimit Aplus V ≫ presentationLimitMap (P := P) h =
      toPresentationLimit Aplus W := by
  apply InducedCategory.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, toPresentationLimit_hom, Category.assoc,
    toPresentationLimitTopHom_comp_presentationLimitMap, toPresentationLimit_hom]

/-- **The canonical map commutes with transport along an equality of opens.** -/
theorem toPresentationLimit_comp_eqToHom {V W : Opens ↥(spa Aplus)} (e : V = W) :
    toPresentationLimit Aplus V ≫
        eqToHom (congrArg (presentationLimit (P := P) Aplus) e) =
      toPresentationLimit Aplus W := by
  subst e
  simp

/-- **The canonical map over a rational open is the structure map**: read through
`presentationLimitRationalIso`, the canonical map from `A` to the sections over `R(p)` is the
structure map `A → A⟨p⟩`. -/
@[reassoc]
theorem toCompletionLocObjHom_comp_presentationLimitRationalIso_inv
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    p.toCompletionLocObjHom ≫ (presentationLimitRationalIso Aplus hAplus p hp).inv =
      toPresentationLimit Aplus (spaBasicOpen Aplus p.num p.den) := by
  rw [Iso.comp_inv_eq]
  simp

/-! ### Global sections -/

/-- The structure map of the trivial presentation `({1}, 1)` is an isomorphism, for complete
Hausdorff `A`. -/
private theorem isIso_toCompletionLocObjHom_one :
    IsIso (Presentation.trivial P).toCompletionLocObjHom := by
  -- The projection equations identify the presentation for the denominator-one API.
  rw [show Presentation.trivial P =
    ⟨{1}, 1, hasDenominatorPower_denom_one P ({1} : Finset A) _⟩ from by ext <;> simp]
  have hpb : ∀ t ∈ ({1} : Finset A), IsPowerBounded t := fun t ht ↦ by
    rw [Finset.mem_singleton.mp ht]
    exact isPowerBounded_one
  let _ := locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let _ := isUniformAddGroup_locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let _ := isTopologicalRing_locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let r := toCompletionLocEquivDenomOne P ({1} : Finset A) hpb (Localization.Away (1 : A))
  let F : TopCommRingCat.of A ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away (1 : A))) :=
    ⟨_, continuous_toCompletionLoc P ({1} : Finset A) 1 _
      (hasDenominatorPower_denom_one P ({1} : Finset A) _)⟩
  let G : TopCommRingCat.of (UniformSpace.Completion (Localization.Away (1 : A))) ⟶
      TopCommRingCat.of A :=
    ⟨r.symm.toRingHom, continuous_toCompletionLocEquivDenomOne_symm P ({1} : Finset A) hpb _⟩
  have hFG : F ≫ G = 𝟙 _ := Subtype.ext <| RingHom.ext fun x ↦
    (congrArg r.symm (toCompletionLocEquivDenomOne_apply P ({1} : Finset A) hpb _ x).symm).trans
      (r.symm_apply_apply x)
  have hGF : G ≫ F = 𝟙 _ := Subtype.ext <| RingHom.ext fun x ↦
    (toCompletionLocEquivDenomOne_apply P ({1} : Finset A) hpb _ (r.symm x)).symm.trans
      (r.apply_symm_apply x)
  refine ⟨ObjectProperty.homMk
    (eqToHom (completionLocObj_obj P ({1} : Finset A) 1 _
      (hasDenominatorPower_denom_one P ({1} : Finset A) _)) ≫ G ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm), ?_, ?_⟩ <;>
    apply InducedCategory.hom_ext
  -- by `Presentation.toCompletionLocObjHom_hom`, the underlying morphism of the structure
  -- morphism is `F` between transports; `change` names it so that `hFG` and `hGF` apply
  · rw [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom]
    change (eqToHom _ ≫ F ≫ eqToHom _) ≫ eqToHom _ ≫ G ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hFG]
  · rw [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom]
    change (eqToHom _ ≫ G ≫ eqToHom _) ≫ eqToHom _ ≫ F ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hGF]

/-- The index of the whole spectrum given by the trivial presentation `({1}, 1)`: its rational
subset `R({1}/1)` is the whole adic spectrum. -/
private noncomputable def trivialIndex :
    PresentationIndex (P := P) Aplus ⊤ where
  pres := Presentation.trivial P
  isOpen_span := by simp
  le_open := le_top

/-- **On the whole spectrum the canonical map is an isomorphism**: for a complete Hausdorff Huber
ring and a subring `A⁺` of power-bounded elements, `A ⟶ presentationLimit Aplus ⊤` is an
isomorphism of complete separated topological rings. -/
theorem isIso_toPresentationLimit_top (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    IsIso (toPresentationLimit (P := P) Aplus ⊤) := by
  have hV : (⊤ : Opens ↥(spa Aplus)) ≤
      spaBasicOpen Aplus (trivialIndex (P := P) Aplus).pres.num
        (trivialIndex (P := P) Aplus).pres.den := fun v _ ↦
    mem_spaBasicOpen.mpr (by simp [trivialIndex])
  have := isIso_presentationLimitπ hAplus (trivialIndex Aplus) hV
  have : IsIso (trivialIndex (P := P) Aplus).pres.toCompletionLocObjHom :=
    isIso_toCompletionLocObjHom_one
  exact IsIso.of_isIso_fac_right
    (toPresentationLimit_comp_πToPresentation Aplus ⊤ (trivialIndex Aplus))

/-- **The global sections are `A`**: for a complete Hausdorff Huber ring and a subring `A⁺` of
power-bounded elements, the presentation limit over the whole adic spectrum is isomorphic to `A` as
a complete separated topological ring. This is Wedhorn §8.1's `𝒪_X(X) = A`, stated for
`presentationLimit`. Its inverse is the canonical map `toPresentationLimit`
(`presentationLimitTopIso_inv`). -/
noncomputable def presentationLimitTopIso (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    presentationLimit (P := P) Aplus ⊤ ≅ CompleteSeparatedTopCommRingCat.of A :=
  haveI := isIso_toPresentationLimit_top (P := P) Aplus hAplus
  (asIso (toPresentationLimit (P := P) Aplus ⊤)).symm

/-- The inverse of `presentationLimitTopIso` is the canonical map from `A`. -/
@[simp]
theorem presentationLimitTopIso_inv (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    (presentationLimitTopIso (P := P) Aplus hAplus).inv = toPresentationLimit Aplus ⊤ :=
  (rfl)

end TauCeti.ValuationSpectrum

end
