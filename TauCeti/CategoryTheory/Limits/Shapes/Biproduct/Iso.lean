/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Transport of biproducts along isomorphisms of the summands

In a category with zero morphisms, a family of objects which is pointwise isomorphic to a family
with a biproduct has a biproduct. The index type is arbitrary, and no other biproduct has to exist.
Mathlib's `CategoryTheory.Limits.hasBinaryBiproduct_of_iso` is the binary case, and
`CategoryTheory.Limits.biproduct.mapIso` compares the two biproducts once both exist. For two
biproducts given by bilimit bicones, `CategoryTheory.Limits.Bicone.IsBilimit.mapIso` does the same.
In the binary case, the direct sum `biprod.map f g` of two isomorphisms is an isomorphism, as an
instance, and the associativity isomorphism of binary biproducts is computed on the summands.

## Main results

* `TauCeti.hasBiproduct_of_iso`
* `CategoryTheory.Limits.Bicone.IsBilimit.mapIso`, with its composites with the projections and
  inclusions
* `CategoryTheory.Limits.isIso_biprod_map`
* `CategoryTheory.Limits.biprod.inl_associator_hom`,
  `CategoryTheory.Limits.biprod.inr_associator_hom`
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A family pointwise isomorphic to a family with a biproduct has a biproduct: the bilimit
bicone transports along the isomorphisms of the summands. -/
theorem hasBiproduct_of_iso {J : Type w} {f g : J → C} [HasBiproduct f] (e : ∀ j, f j ≅ g j) :
    HasBiproduct g := by
  classical
  let d : Discrete.functor f ≅ Discrete.functor g := Discrete.natIso fun j ↦ e j.as
  let b : Bicone g :=
    { pt := ⨁ f
      π := fun j ↦ biproduct.π f j ≫ (e j).hom
      ι := fun j ↦ (e j).inv ≫ biproduct.ι f j
      ι_π := fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, biproduct.ι_π_ne_assoc f hij] }
  exact HasBiproduct.mk ⟨b,
    ⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv d _).symm (biproduct.isLimit f))
        (Cone.ext (Iso.refl _) (fun _ ↦ by simp [b, d])),
      IsColimit.ofIsoColimit ((IsColimit.precomposeInvEquiv d _).symm (biproduct.isColimit f))
        (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [b, d]))⟩⟩

end TauCeti

namespace CategoryTheory.Limits

/-- The direct sum `f ⊞ g` of two isomorphisms is an isomorphism. This is the converse of
`CategoryTheory.isIso_left_of_isIso_biprod_map` and
`CategoryTheory.isIso_right_of_isIso_biprod_map`. -/
instance isIso_biprod_map {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) [IsIso f] [IsIso g] : IsIso (biprod.map f g) :=
  (biprod.mapIso (asIso f) (asIso g)).isIso_hom

section Associator

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C] (P Q R : C)

/-- On the summand `P ⊞ Q` of `(P ⊞ Q) ⊞ R`, the associativity isomorphism is the sum of the
identity of `P` and the inclusion of `Q`. -/
@[reassoc]
theorem biprod.inl_associator_hom :
    biprod.inl ≫ (biprod.associator P Q R).hom = biprod.map (𝟙 P) biprod.inl := by
  apply biprod.hom_ext <;> [skip; apply biprod.hom_ext] <;> simp

/-- On the summand `R` of `(P ⊞ Q) ⊞ R`, the associativity isomorphism is the inclusion. -/
@[reassoc]
theorem biprod.inr_associator_hom :
    biprod.inr ≫ (biprod.associator P Q R).hom = biprod.inr ≫ biprod.inr := by
  apply biprod.hom_ext <;> [skip; apply biprod.hom_ext] <;> simp

end Associator

end CategoryTheory.Limits

namespace CategoryTheory.Limits.Bicone.IsBilimit

variable {C J : Type*} [Category* C] [HasZeroMorphisms C] {f g : J → C} {b : Bicone f}
  {b' : Bicone g}

/-- The isomorphism between the points of two bilimit bicones given by isomorphisms of the summands.
It is the version for bicones of `CategoryTheory.Limits.biproduct.mapIso`. -/
def mapIso (hb : b.IsBilimit) (hb' : b'.IsBilimit) (φ : ∀ j, f j ≅ g j) : b.pt ≅ b'.pt :=
  hb.isLimit.conePointsIsoOfNatIso hb'.isLimit (Discrete.natIso fun j ↦ φ j.as)

@[reassoc (attr := simp)]
theorem mapIso_hom_π (hb : b.IsBilimit) (hb' : b'.IsBilimit) (φ : ∀ j, f j ≅ g j) (j : J) :
    (hb.mapIso hb' φ).hom ≫ b'.π j = b.π j ≫ (φ j).hom :=
  hb.isLimit.conePointsIsoOfNatIso_hom_comp hb'.isLimit (Discrete.natIso fun j ↦ φ j.as) ⟨j⟩

@[reassoc (attr := simp)]
theorem ι_mapIso_hom (hb : b.IsBilimit) (hb' : b'.IsBilimit) (φ : ∀ j, f j ≅ g j) (j : J) :
    b.ι j ≫ (hb.mapIso hb' φ).hom = (φ j).hom ≫ b'.ι j := by
  refine hb'.isLimit.hom_ext fun ⟨k⟩ ↦ ?_
  obtain rfl | h := eq_or_ne j k
  · simp
  · simp [bicone_ι_π_ne b' h, bicone_ι_π_ne_assoc b h]

@[simp]
theorem mapIso_symm (hb : b.IsBilimit) (hb' : b'.IsBilimit) (φ : ∀ j, f j ≅ g j) :
    (hb.mapIso hb' φ).symm = hb'.mapIso hb fun j ↦ (φ j).symm :=
  (rfl)

@[simp]
theorem mapIso_inv (hb : b.IsBilimit) (hb' : b'.IsBilimit) (φ : ∀ j, f j ≅ g j) :
    (hb.mapIso hb' φ).inv = (hb'.mapIso hb fun j ↦ (φ j).symm).hom :=
  (rfl)

end CategoryTheory.Limits.Bicone.IsBilimit
