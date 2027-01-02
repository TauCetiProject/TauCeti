/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import TauCeti.Algebra.Module.Involution.FormParameter.Basic

/-!
# The category of form parameters

Form parameters for a fixed module with involution `J`, on varying abelian groups, form a category
`TauCeti.ModuleWithInvolution.FormParameterCat J`. Its morphisms are the equivariant additive maps
compatible with the transfers and the restrictions. This file defines the category and shows that
its forgetful functor reflects isomorphisms. Hence a morphism is an isomorphism exactly when it is
bijective, by `CategoryTheory.ConcreteCategory.isIso_iff_bijective`.

## Main definitions

* `TauCeti.ModuleWithInvolution.FormParameterCat`: the category of form parameters.
* `TauCeti.ModuleWithInvolution.FormParameter.Hom.inverse`: the inverse of a bijective morphism.
-/

public section

universe w v u

open CategoryTheory

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

namespace FormParameter.Hom

variable {J : ModuleWithInvolution R M} {Q Q' : Type*} [AddCommMonoid Q] [AddCommMonoid Q']
  {Λ : J.FormParameter Q} {Λ' : J.FormParameter Q'} (f : Λ.Hom Λ') (hf : Function.Bijective f)

private theorem apply_ofBijective_symm (x : Q') : f ((AddEquiv.ofBijective f hf).symm x) = x :=
  (AddEquiv.ofBijective f hf).apply_symm_apply x

/-- The inverse of a bijective morphism of form parameters. -/
noncomputable def inverse : Λ'.Hom Λ where
  toAddMonoidHom := (AddEquiv.ofBijective f hf).symm.toAddMonoidHom
  map_action' r x := hf.injective <| by simp [apply_ofBijective_symm]
  map_transfer' m := hf.injective <| by simp [apply_ofBijective_symm]
  restriction_map' x := by simp [← f.restriction_map, apply_ofBijective_symm]

@[simp]
theorem apply_inverse_apply (x : Q') : f (f.inverse hf x) = x :=
  apply_ofBijective_symm f hf x

@[simp]
theorem inverse_apply_apply (x : Q) : f.inverse hf (f x) = x :=
  hf.injective <| f.apply_inverse_apply hf _

end FormParameter.Hom

/-- The category of form parameters for a module with involution `J`, on abelian groups. -/
structure FormParameterCat (J : ModuleWithInvolution R M) where
  /-- The underlying abelian group. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  /-- The form parameter on the underlying abelian group. -/
  formParameter : J.FormParameter carrier

namespace FormParameterCat

variable {J : ModuleWithInvolution R M}

attribute [instance] addCommGroup

instance : CoeSort (FormParameterCat.{w} J) (Type w) where
  coe := carrier

/-- A form parameter on an abelian group, as an object of the category of form parameters. -/
abbrev of {Q : Type w} [AddCommGroup Q] (Λ : J.FormParameter Q) : FormParameterCat.{w} J :=
  ⟨Q, Λ⟩

/-- The morphisms of the category of form parameters. Use `FormParameterCat.Hom.hom` for the
underlying morphism of form parameters. -/
@[ext]
structure Hom (X Y : FormParameterCat.{w} J) where
  /-- The underlying morphism of form parameters. -/
  hom' : X.formParameter.Hom Y.formParameter

instance : Category (FormParameterCat.{w} J) where
  Hom X Y := Hom X Y
  id X := ⟨.id X.formParameter⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (f.hom'.comp_id)
  comp_id f := Hom.ext (f.hom'.id_comp)
  assoc f g h := Hom.ext (h.hom'.comp_assoc g.hom' f.hom').symm

instance : ConcreteCategory (FormParameterCat.{w} J)
    fun X Y ↦ X.formParameter.Hom Y.formParameter where
  hom f := Hom.hom' f
  ofHom f := ⟨f⟩
  id_apply := FormParameter.Hom.id_apply
  comp_apply f g := FormParameter.Hom.comp_apply (Hom.hom' g) (Hom.hom' f)

/-- The morphism of form parameters underlying a morphism of the category. -/
abbrev Hom.hom {X Y : FormParameterCat.{w} J} (f : Hom X Y) :
    X.formParameter.Hom Y.formParameter :=
  ConcreteCategory.hom (C := FormParameterCat.{w} J) f

/-- A morphism of form parameters, as a morphism in the category of form parameters. -/
abbrev ofHom {Q Q' : Type w} [AddCommGroup Q] [AddCommGroup Q'] {Λ : J.FormParameter Q}
    {Λ' : J.FormParameter Q'} (f : Λ.Hom Λ') : of Λ ⟶ of Λ' :=
  ConcreteCategory.ofHom (C := FormParameterCat.{w} J) f

@[simp]
theorem hom_id (X : FormParameterCat.{w} J) : Hom.hom (𝟙 X) = .id X.formParameter :=
  (rfl)

@[simp]
theorem hom_comp {X Y Z : FormParameterCat.{w} J} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  (rfl)

@[ext]
theorem hom_ext {X Y : FormParameterCat.{w} J} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- A bijective morphism of form parameters is an isomorphism. -/
instance : (forget (FormParameterCat.{w} J)).ReflectsIsomorphisms where
  reflects {X Y} f h := by
    have hf : Function.Bijective f.hom := (isIso_iff_bijective _).1 h
    refine ⟨ConcreteCategory.ofHom (f.hom.inverse hf), ?_, ?_⟩ <;>
    · ext x
      simp

end FormParameterCat

end TauCeti.ModuleWithInvolution
