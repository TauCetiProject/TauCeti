/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Action
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import TauCeti.Analysis.Normed.Module.Basic

/-!
# The C*-category of Hilbert C*-modules

`TauCeti.HilbertModuleCat A` bundles complete Hilbert C⋆-modules over a fixed coefficient
algebra `A`, with the adjointable operators `TauCeti.AdjointableMap` as morphisms. Following
`TauCeti.AdjointableMap`, the coefficient action is written on the left; right Hilbert
`B`-modules are the objects of `HilbertModuleCat Bᵐᵒᵖ`.

Addition and complex scalar multiplication of operators make this a native complex linear
category, and the operator adjoint is its conjugate-linear dagger. Unitary arrows are exactly the
Hilbert C⋆-module unitaries `TauCeti.CStarModuleUnitary`. When `A` is a C⋆-algebra, the operator
norm makes `HilbertModuleCat A` a `TauCeti.CStarCategory`, whose endomorphism C⋆-algebras are the
C⋆-algebras `AdjointableMap A E E`. Its zero objects are the zero modules.

Over a unital coefficient ring `B`, forgetting the norm and the inner product is an additive
functor from right Hilbert `B`-modules to right `B`-modules.

## Main definitions

* `TauCeti.HilbertModuleCat A`: the category, with object constructor `of`.
* `TauCeti.HilbertModuleCat.Hom.hom` and `TauCeti.HilbertModuleCat.ofHom`: conversions between
  categorical morphisms and adjointable operators.
* `TauCeti.HilbertModuleCat.homLinearIsometryEquiv`: the isometric identification of a Hom space
  with the space of adjointable operators.
* `TauCeti.HilbertModuleCat.unitaryEquivCStarModuleUnitary`: unitary arrows are module unitaries.
* `TauCeti.CStarModuleUnitary.toHilbertModuleCatIso`: a module unitary as a categorical
  isomorphism.
* `TauCeti.HilbertModuleCat.endStarAlgEquiv`: `End X` is `⋆`-isomorphic to `AdjointableMap A X X`.
* `TauCeti.HilbertModuleCat.hasForgetToModuleCat`: over a unital coefficient ring `B`, the
  forgetful functor from `HilbertModuleCat Bᵐᵒᵖ` to `ModuleCat Bᵐᵒᵖ`.

## Main results

* `TauCeti.HilbertModuleCat.instCStarCategory`: Hilbert C⋆-modules over a C⋆-algebra, with
  operator norms and adjoints, form a C*-category.
* `TauCeti.HilbertModuleCat.isZero_iff_subsingleton`: the zero objects are the zero modules.

## References

* P. D. Mitchener, *C*-categories*, Proc. London Math. Soc. 84 (2002), 375–404, Example 2.4.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapters 1
  and 3.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti

/-- Complete Hilbert C⋆-modules over `A`. Right Hilbert `B`-modules are the case `A = Bᵐᵒᵖ`. -/
structure HilbertModuleCat (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] [PartialOrder A] [Norm A] where
  /-- The underlying type. -/
  carrier : Type v
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℂ carrier]
  [smul : SMul A carrier]
  [cstarModule : CStarModule A carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] HilbertModuleCat.normedAddCommGroup HilbertModuleCat.normedSpace
  HilbertModuleCat.smul HilbertModuleCat.cstarModule HilbertModuleCat.completeSpace

namespace HilbertModuleCat

variable {A : Type u} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A]

variable {X Y Z : HilbertModuleCat.{v} A}

@[expose] section

instance : CoeSort (HilbertModuleCat.{v} A) (Type v) := ⟨carrier⟩

/-- Bundle a complete Hilbert C⋆-module over `A`. -/
abbrev of (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    [PartialOrder A] [Norm A] (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] [CompleteSpace E] : HilbertModuleCat.{v} A :=
  ⟨E⟩

/-- An adjointable operator between bundled Hilbert C⋆-modules. -/
@[ext]
structure Hom (X Y : HilbertModuleCat.{v} A) where
  /-- The underlying adjointable operator. Use `Hom.hom` to access it. -/
  hom' : AdjointableMap A X Y

instance : Category (HilbertModuleCat.{v} A) where
  Hom X Y := Hom X Y
  id X := ⟨AdjointableMap.id A X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (AdjointableMap.comp_id f.hom')
  comp_id f := Hom.ext (AdjointableMap.id_comp f.hom')
  assoc _ _ _ := Hom.ext (AdjointableMap.comp_assoc _ _ _).symm

instance : ConcreteCategory (HilbertModuleCat.{v} A) (fun X Y ↦ AdjointableMap A X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply := AdjointableMap.id_apply
  comp_apply f g := AdjointableMap.comp_apply g.hom' f.hom'

/-- The adjointable operator underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : AdjointableMap A X Y := ConcreteCategory.hom f

/-- Regard an adjointable operator as a categorical morphism. -/
abbrev ofHom (f : AdjointableMap A X Y) : X ⟶ Y := ConcreteCategory.ofHom f

/-- The underlying operator of the identity is the identity operator. -/
@[simp] theorem hom_id : (𝟙 X : X ⟶ X).hom = AdjointableMap.id A X := (rfl)

/-- The underlying operator of a composite is the composite of the underlying operators. -/
@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Constructing a categorical morphism preserves its underlying operator. -/
theorem hom_ofHom (f : AdjointableMap A X Y) : (ofHom f).hom = f := (rfl)

/-- A categorical morphism is recovered from its underlying operator. -/
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := (rfl)

/-- Converting the identity operator gives the identity morphism. -/
@[simp] theorem ofHom_id : ofHom (AdjointableMap.id A X) = 𝟙 X := (rfl)

/-- Converting a composite operator gives the composite morphism. -/
@[simp] theorem ofHom_comp (f : AdjointableMap A X Y) (g : AdjointableMap A Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := (rfl)

/-- Morphisms are equal if their underlying operators agree. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := ConcreteCategory.ext h

/-- Taking underlying operators is injective. -/
theorem hom_injective : Function.Injective (Hom.hom : (X ⟶ Y) → AdjointableMap A X Y) :=
  fun _ _ ↦ hom_ext

/-! ### Linear structure -/

instance : Zero (X ⟶ Y) := ⟨ofHom 0⟩
instance : Add (X ⟶ Y) := ⟨fun f g ↦ ofHom (f.hom + g.hom)⟩
instance : Neg (X ⟶ Y) := ⟨fun f ↦ ofHom (-f.hom)⟩
instance : Sub (X ⟶ Y) := ⟨fun f g ↦ ofHom (f.hom - g.hom)⟩
instance : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦ ofHom (n • f.hom)⟩
instance : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦ ofHom (n • f.hom)⟩
instance : SMul ℂ (X ⟶ Y) := ⟨fun c f ↦ ofHom (c • f.hom)⟩

/-- The underlying operator of the zero morphism is zero. -/
@[simp] theorem hom_zero : (0 : X ⟶ Y).hom = 0 := (rfl)

/-- The underlying operator of a sum is the sum of the underlying operators. -/
@[simp] theorem hom_add (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := (rfl)

/-- The underlying operator of a negated morphism is the negated operator. -/
@[simp] theorem hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom := (rfl)

/-- The underlying operator of a difference is the difference of the underlying operators. -/
@[simp] theorem hom_sub (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := (rfl)

/-- Natural scalar multiplication commutes with taking underlying operators. -/
@[simp] theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

/-- Integer scalar multiplication commutes with taking underlying operators. -/
@[simp] theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

/-- Complex scalar multiplication commutes with taking underlying operators. -/
@[simp] theorem hom_smul (c : ℂ) (f : X ⟶ Y) : (c • f).hom = c • f.hom := (rfl)

instance : AddCommGroup (X ⟶ Y) :=
  hom_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (X ⟶ Y) :=
  hom_injective.module ℂ (⟨⟨Hom.hom, rfl⟩, fun _ _ ↦ rfl⟩ : (X ⟶ Y) →+ AdjointableMap A X Y)
    fun _ _ ↦ rfl

instance : NormedAddCommGroup (X ⟶ Y) :=
  .induced (X ⟶ Y) (AdjointableMap A X Y)
    (⟨⟨Hom.hom, rfl⟩, fun _ _ ↦ rfl⟩ : (X ⟶ Y) →+ AdjointableMap A X Y) hom_injective

/-- The norm of a morphism is the operator norm of its underlying operator. -/
@[simp] theorem norm_hom (f : X ⟶ Y) : ‖f.hom‖ = ‖f‖ := (rfl)

instance : NormedSpace ℂ (X ⟶ Y) where
  norm_smul_le c f := norm_smul_le c f.hom

end

/-- Taking underlying operators, as an additive equivalence. -/
def homAddEquiv : (X ⟶ Y) ≃+ AdjointableMap A X Y where
  toFun := Hom.hom
  invFun := ofHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Forward evaluation of `HilbertModuleCat.homAddEquiv`. -/
@[simp] theorem homAddEquiv_apply (f : X ⟶ Y) : homAddEquiv f = f.hom := (rfl)

/-- Inverse evaluation of `HilbertModuleCat.homAddEquiv`. -/
@[simp] theorem homAddEquiv_symm_apply (f : AdjointableMap A X Y) :
    homAddEquiv.symm f = ofHom f := (rfl)

/-- Taking underlying operators, as a linear isometric equivalence. -/
def homLinearIsometryEquiv : (X ⟶ Y) ≃ₗᵢ[ℂ] AdjointableMap A X Y where
  __ := homAddEquiv
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Forward evaluation of `HilbertModuleCat.homLinearIsometryEquiv`. -/
@[simp] theorem homLinearIsometryEquiv_apply (f : X ⟶ Y) : homLinearIsometryEquiv f = f.hom :=
  (rfl)

/-- Inverse evaluation of `HilbertModuleCat.homLinearIsometryEquiv`. -/
@[simp] theorem homLinearIsometryEquiv_symm_apply (f : AdjointableMap A X Y) :
    homLinearIsometryEquiv.symm f = ofHom f := (rfl)

/-- Passing to the underlying adjointable map is continuous. -/
@[fun_prop] theorem continuous_hom : Continuous (Hom.hom : (X ⟶ Y) → AdjointableMap A X Y) :=
  (homLinearIsometryEquiv (X := X) (Y := Y)).continuous

/-- Bundling an adjointable map as a morphism is continuous. -/
@[fun_prop] theorem continuous_ofHom : Continuous (ofHom : AdjointableMap A X Y → (X ⟶ Y)) :=
  (homLinearIsometryEquiv (X := X) (Y := Y)).symm.continuous

@[expose] section

/-- The operator norms on a Hom space satisfy the normed-space axioms. -/
theorem normedSpaceCore (X Y : HilbertModuleCat.{v} A) : NormedSpace.Core ℂ (X ⟶ Y) where
  norm_nonneg := norm_nonneg
  norm_smul := norm_smul
  norm_triangle := norm_add_le
  norm_eq_zero_iff _ := norm_eq_zero

instance : Preadditive (HilbertModuleCat.{v} A) where
  add_comp _ _ _ _ _ _ := hom_ext (AdjointableMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (AdjointableMap.add_comp _ _ _)

instance : Linear ℂ (HilbertModuleCat.{v} A) where
  smul_comp _ _ _ _ _ _ := hom_ext (AdjointableMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (AdjointableMap.smul_comp _ _ _)

/-! ### The adjoint as a dagger -/

instance : DaggerCategory (HilbertModuleCat.{v} A) where
  dagger f := ofHom f.hom.adjoint
  dagger_id _ := hom_ext AdjointableMap.adjoint_id
  dagger_comp f g := hom_ext (AdjointableMap.adjoint_comp g.hom f.hom)
  dagger_dagger f := hom_ext (AdjointableMap.adjoint_adjoint f.hom)

/-- The underlying operator of the dagger is the adjoint. -/
@[simp] theorem hom_dagger (f : X ⟶ Y) : (dagger f).hom = f.hom.adjoint := (rfl)

instance : DaggerPreadditive (HilbertModuleCat.{v} A) where
  dagger_add f g := hom_ext (AdjointableMap.adjoint_add f.hom g.hom)

instance : DaggerLinear ℂ (HilbertModuleCat.{v} A) where
  dagger_smul c f := hom_ext (AdjointableMap.adjoint_smul c f.hom)

end

/-- An arrow is unitary exactly when its underlying operator has its adjoint as two-sided
inverse. -/
theorem isUnitary_iff_hom (f : X ⟶ Y) :
    IsUnitary f ↔ f.hom.adjoint.comp f.hom = .id A X ∧ f.hom.comp f.hom.adjoint = .id A Y := by
  rw [isUnitary_iff]
  exact and_congr (hom_injective.eq_iff.symm) (hom_injective.eq_iff.symm)

/-- The operator of a Hilbert C⋆-module unitary is a unitary arrow. -/
@[simp] theorem isUnitary_ofHom_toAdjointableMap (U : CStarModuleUnitary A X Y) :
    IsUnitary (ofHom U.toAdjointableMap) :=
  (isUnitary_iff_hom _).2 ⟨U.adjoint_toAdjointableMap_comp_self, U.toAdjointableMap_comp_adjoint⟩

/-- Unitary arrows between Hilbert C⋆-modules are exactly the module unitaries. -/
def unitaryEquivCStarModuleUnitary : { f : X ⟶ Y // IsUnitary f } ≃ CStarModuleUnitary A X Y where
  toFun f :=
    CStarModuleUnitary.ofAdjointableMap f.val.hom ((isUnitary_iff_hom _).1 f.property).1
      ((isUnitary_iff_hom _).1 f.property).2
  invFun U := ⟨ofHom U.toAdjointableMap, isUnitary_ofHom_toAdjointableMap U⟩
  left_inv _ := Subtype.ext <| hom_ext <| CStarModuleUnitary.toAdjointableMap_ofAdjointableMap ..
  right_inv U := CStarModuleUnitary.ofAdjointableMap_toAdjointableMap U

/-- The module unitary of a unitary arrow applies the underlying operator. -/
@[simp] theorem unitaryEquivCStarModuleUnitary_apply_apply (f : { f : X ⟶ Y // IsUnitary f })
    (x : X) : unitaryEquivCStarModuleUnitary f x = f.val.hom x :=
  CStarModuleUnitary.ofAdjointableMap_apply ..

/-- The unitary arrow of a module unitary has that unitary as its operator. -/
@[simp] theorem unitaryEquivCStarModuleUnitary_symm_apply_coe (U : CStarModuleUnitary A X Y) :
    (unitaryEquivCStarModuleUnitary.symm U).val = ofHom U.toAdjointableMap := (rfl)

/-- Because `CategoryTheory.End X` multiplies in operator order, `End X` is canonically
`⋆`-isomorphic to the operator algebra `AdjointableMap A X X`. -/
def endStarAlgEquiv (X : HilbertModuleCat.{v} A) : End X ≃⋆ₐ[ℂ] AdjointableMap A X X where
  toFun a := a.asHom.hom
  invFun T := End.of (ofHom T)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := (AdjointableMap.mul_def _ _).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := (AdjointableMap.star_eq_adjoint _).symm

/-- Forward evaluation of `HilbertModuleCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_apply (a : End X) : X.endStarAlgEquiv a = a.asHom.hom := (rfl)

/-- Inverse evaluation of `HilbertModuleCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_symm_apply (T : AdjointableMap A X X) :
    X.endStarAlgEquiv.symm T = End.of (ofHom T) := (rfl)

/-! ### The forgetful functor to modules

The functor is exposed, like the category itself, so that its values are the bundled modules by
definition. -/

@[expose] section Forget

variable {B : Type u} [SeminormedRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
  [PartialOrder B]

/-- Over a unital coefficient ring `B`, a bundled right Hilbert `B`-module is a right `B`-module.
This is the structure `CStarModule.module`, with the given scalar multiplication. It is an instance
for right modules only, so that for `B = ℂ` it does not compete with the complex vector space
structure `HilbertModuleCat.normedSpace`. -/
instance instModuleMulOpposite (X : HilbertModuleCat.{v} Bᵐᵒᵖ) : Module Bᵐᵒᵖ X :=
  CStarModule.module Bᵐᵒᵖ X

/-- Over a unital coefficient ring, the forgetful functor from right Hilbert C⋆-modules and
adjointable operators to right modules and linear maps. -/
instance hasForgetToModuleCat : HasForget₂ (HilbertModuleCat.{v} Bᵐᵒᵖ) (ModuleCat.{v} Bᵐᵒᵖ) where
  forget₂.obj X := ModuleCat.of Bᵐᵒᵖ X
  forget₂.map f := ModuleCat.ofHom f.hom.toCoeffLinearMap
  forget_comp := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by ext x; simp

/-- The module underlying a right Hilbert C⋆-module. -/
@[simp] theorem forget₂_moduleCat_obj (X : HilbertModuleCat.{v} Bᵐᵒᵖ) :
    (forget₂ (HilbertModuleCat.{v} Bᵐᵒᵖ) (ModuleCat.{v} Bᵐᵒᵖ)).obj X = ModuleCat.of Bᵐᵒᵖ X := (rfl)

/-- The linear map underlying a morphism of right Hilbert C⋆-modules. -/
@[simp] theorem forget₂_moduleCat_map {X Y : HilbertModuleCat.{v} Bᵐᵒᵖ} (f : X ⟶ Y) :
    (forget₂ (HilbertModuleCat.{v} Bᵐᵒᵖ) (ModuleCat.{v} Bᵐᵒᵖ)).map f =
      ModuleCat.ofHom f.hom.toCoeffLinearMap := (rfl)

instance additive_forget₂_moduleCat :
    (forget₂ (HilbertModuleCat.{v} Bᵐᵒᵖ) (ModuleCat.{v} Bᵐᵒᵖ)).Additive where
  map_add {_ _ f g} := by simp [ModuleCat.ofHom_add]

end Forget

/-! ### Zero objects -/

/-- A bundled Hilbert C⋆-module is a zero object exactly when it is the zero module. -/
theorem isZero_iff_subsingleton (X : HilbertModuleCat.{v} A) :
    Limits.IsZero X ↔ Subsingleton X := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ hom_ext (AdjointableMap.ext fun _ ↦
    Subsingleton.elim _ _)⟩
  have h' (z : X) : z = 0 := by simpa using DFunLike.congr_fun (congrArg Hom.hom h) z
  rw [h' x, h' y]

/-- The zero module is a zero object. -/
theorem isZero_of_subsingleton (X : HilbertModuleCat.{v} A) [Subsingleton X] :
    Limits.IsZero X :=
  (isZero_iff_subsingleton X).2 inferInstance

end HilbertModuleCat

/-- A Hilbert C⋆-module unitary as an isomorphism of bundled Hilbert C⋆-modules. It is unitary
(`TauCeti.HilbertModuleCat.isUnitary_ofHom_toAdjointableMap`). -/
abbrev CStarModuleUnitary.toHilbertModuleCatIso {A : Type u} [NonUnitalRing A] [StarRing A]
    [Module ℂ A] [StarModule ℂ A] [PartialOrder A] [Norm A] {X Y : HilbertModuleCat.{v} A}
    (U : CStarModuleUnitary A X Y) : X ≅ Y :=
  (HilbertModuleCat.isUnitary_ofHom_toAdjointableMap U).toIso

/-! ### The C*-category structure -/

namespace HilbertModuleCat

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance (X Y : HilbertModuleCat.{v} A) : CompleteSpace (X ⟶ Y) :=
  homLinearIsometryEquiv.toIsometryEquiv.completeSpace

/-- For an arrow `f`, the positive operator `f†f` is `g†g` for an endomorphism `g`. -/
theorem exists_self_comp_dagger_eq {X Y : HilbertModuleCat.{v} A} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g := by
  obtain ⟨g, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 f.hom.adjoint_comp_self_nonneg
  rw [AdjointableMap.mul_def, AdjointableMap.star_eq_adjoint] at hg
  exact ⟨ofHom g, hom_ext hg⟩

/-- Hilbert C⋆-modules over a C⋆-algebra, with operator norms and adjoints, form a
C*-category. -/
instance instCStarCategory : CStarCategory (HilbertModuleCat.{v} A) where
  normedSpaceCore := normedSpaceCore
  completeSpace X Y := NormedAddCommGroup.completeSpace_ofCore (normedSpaceCore X Y)
  norm_comp_le f g := (AdjointableMap.opNorm_comp_le g.hom f.hom).trans_eq (mul_comm _ _)
  norm_mul_self_le f := by
    rw [← norm_hom (f ≫ dagger f), hom_comp, hom_dagger, AdjointableMap.norm_adjoint_comp_self,
      norm_hom, sq]
  exists_self_comp_dagger_eq := exists_self_comp_dagger_eq

end HilbertModuleCat

end TauCeti
