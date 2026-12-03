/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.FiberedCategory.CartesianFunctor
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids

/-!
# The category fibred in sets of a presheaf

A presheaf of types `F : Cᵒᵖ ⥤ Type w` defines a category over `C`: the opposite of its category
of elements, projecting an element `x : F.obj (op U)` to `U` (Stacks, Section 0040). This
projection is fibred in groupoids, and its fibre over `U` is discrete with objects the elements
of `F.obj (op U)`: it is a category fibred in sets. A natural transformation of presheaves induces
a based functor between these categories, which is automatically cartesian.

For a representable presheaf `yoneda.obj U`, the category fibred in sets is `Over U`.

## Main declarations

* `CategoryTheory.Functor.Elements.πOp`: the projection `F.Elementsᵒᵖ ⥤ C`.
* `CategoryTheory.Functor.Elements.isFiberedInGroupoids_πOp`: it is fibred in groupoids; every
  morphism is strongly cartesian.
* `CategoryTheory.Functor.Elements.isDiscrete_fiber_πOp`,
  `CategoryTheory.Functor.Elements.fiberπOpEquiv`: its fibre over `U` is discrete, with objects
  the elements of `F.obj (op U)`. For `F = yoneda.obj U` the fibre over `V` is thus discrete on
  `V ⟶ U`.
* `CategoryTheory.Functor.Elements.basedCategory`: the category fibred in sets as a based
  category over `C`.
* `CategoryTheory.NatTrans.basedMapElements`: the cartesian based functor induced by a natural
  transformation of presheaves.
* `CategoryTheory.Functor.Elements.yonedaOverEquivalence`: the category fibred in sets of
  `yoneda.obj U` is equivalent to `Over U`, compatibly with the projections to `C`.

## References

* [Stacks Project, Section 0040](https://stacks.math.columbia.edu/tag/0040)
* [Stacks Project, Section 003S](https://stacks.math.columbia.edu/tag/003S)
-/

public section

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Functor.Elements

variable (F : Cᵒᵖ ⥤ Type w)

/-- The projection from the opposite of the category of elements of a presheaf `F` to `C`,
sending an element of `F.obj (op U)` to `U`. -/
@[expose, implicit_reducible]
def πOp : F.Elementsᵒᵖ ⥤ C :=
  (π F).leftOp

@[simp]
lemma πOp_obj (x : F.Elementsᵒᵖ) : (πOp F).obj x = x.unop.obj.unop :=
  rfl

@[simp]
lemma πOp_map {x y : F.Elementsᵒᵖ} (f : x ⟶ y) : (πOp F).map f = f.unop.hom.unop :=
  rfl

variable {F}

/-- The category fibred in sets of `F` as a based category over `C`. It agrees with
`BasedCategory.ofFunctor (πOp F)`, but is reducible, so that instances about `πOp F` apply to it. -/
@[expose, reducible]
def basedCategory (F : Cᵒᵖ ⥤ Type w) : BasedCategory.{v, max u w} C where
  obj := F.Elementsᵒᵖ
  p := πOp F

/-- The morphism of the category fibred in sets lying over `g : V ⟶ U` from the restriction of
`x : F.obj (op U)` to `V`. -/
def homOfRestrict {V U : C} (g : V ⟶ U) (x : F.obj (op U)) :
    op (F.elementsMk (op V) (F.map g.op x)) ⟶ op (F.elementsMk (op U) x) :=
  op ⟨g.op, rfl⟩

/-- Every morphism of the category fibred in sets of a presheaf is strongly cartesian. -/
instance isStronglyCartesian_πOp {R S : C} {a b : F.Elementsᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
    [(πOp F).IsHomLift f φ] : (πOp F).IsStronglyCartesian f φ where
  universal_property' {a'} g φ' _ := by
    obtain rfl := IsHomLift.domain_eq (πOp F) f φ
    obtain rfl := IsHomLift.codomain_eq (πOp F) f φ
    obtain rfl := IsHomLift.eq_of_isHomLift (πOp F) f φ
    have hφ' : (πOp F).map φ' = g ≫ (πOp F).map φ :=
      (IsHomLift.eq_of_isHomLift (πOp F) (g ≫ (πOp F).map φ) φ').symm
    have hval : F.map g.op a.unop.val = a'.unop.val := by
      have hhom : φ'.unop.hom = φ.unop.hom ≫ g.op := Quiver.Hom.unop_inj hφ'
      rw [← φ.unop.map_val, ← φ'.unop.map_val, hhom, F.map_comp]
      rfl
    let χ : a' ⟶ a := op ⟨g.op, hval⟩
    have hχ : (πOp F).IsHomLift g χ := IsHomLift.map (p := πOp F) χ
    refine ⟨χ, ⟨hχ, Quiver.Hom.unop_inj (hom_ext (Quiver.Hom.unop_inj hφ'.symm))⟩,
      fun χ' ⟨_, _⟩ ↦ Quiver.Hom.unop_inj (hom_ext (Quiver.Hom.unop_inj ?_))⟩
    exact (IsHomLift.eq_of_isHomLift (πOp F) g χ').symm

/-- The category fibred in sets of a presheaf is fibred in groupoids. -/
instance isFiberedInGroupoids_πOp : (πOp F).IsFiberedInGroupoids where
  exists_isCartesian' {a} R f :=
    ⟨_, homOfRestrict f a.unop.val, by
      have : (πOp F).IsHomLift f (homOfRestrict f a.unop.val) :=
        IsHomLift.map (p := πOp F) (homOfRestrict f a.unop.val)
      infer_instance⟩
  isStronglyCartesian _ _ _ := inferInstance

/-- The fibres of the category fibred in sets of a presheaf are discrete. -/
instance isDiscrete_fiber_πOp (U : C) : IsDiscrete (Fiber (πOp F) U) where
  subsingleton a b := ⟨fun φ ψ ↦ Fiber.hom_ext <| Quiver.Hom.unop_inj <| hom_ext <|
    Quiver.Hom.unop_inj <| (IsHomLift.fac' (πOp F) (𝟙 U) (Fiber.fiberInclusion.map φ)).trans
      (IsHomLift.fac' (πOp F) (𝟙 U) (Fiber.fiberInclusion.map ψ)).symm⟩
  eq_of_hom {a b} φ := by
    let ψ := Fiber.fiberInclusion.map φ
    have : (πOp F).IsHomLift (𝟙 U) ψ := φ.property
    have h₁ : b.val.unop.obj = a.val.unop.obj := congrArg op (b.property.trans a.property.symm)
    have hhom : ψ.unop.hom = eqToHom h₁ := by
      apply Quiver.Hom.unop_inj
      have h₃ := IsHomLift.fac' (πOp F) (𝟙 U) ψ
      simp only [Category.id_comp, eqToHom_trans] at h₃
      exact h₃.trans (eqToHom_unop h₁).symm
    have h₂ := ψ.unop.map_val
    rw [hhom] at h₂
    exact Subtype.ext (unop_injective (Functor.Elements.ext _ _ h₁ h₂).symm)

/-- The objects of the fibre over `U` of the category fibred in sets of a presheaf `F` are the
elements of `F.obj (op U)`. -/
def fiberπOpEquiv (U : C) : Fiber (πOp F) U ≃ F.obj (op U) where
  toFun a := F.map (eqToHom (congrArg op a.property)) a.val.unop.val
  invFun x := Fiber.mk (p := πOp F) (a := op (F.elementsMk (op U) x)) rfl
  left_inv := by
    rintro ⟨⟨@⟨X, x⟩⟩, rfl⟩
    simp [Fiber.mk]
    rfl
  right_inv x := by
    dsimp only [Fiber.mk]
    rw [eqToHom_refl, F.map_id]
    rfl

end Functor.Elements

namespace NatTrans

open Functor.Elements

variable {F G : Cᵒᵖ ⥤ Type w}

/-- The based functor between categories fibred in sets induced by a natural transformation of
presheaves. -/
@[expose]
def basedMapElements (φ : F ⟶ G) : basedCategory F ⥤ᵇ basedCategory G where
  toFunctor := φ.mapElements.op
  w := rfl

/-- The based functor induced by a natural transformation of presheaves is cartesian. -/
instance isCartesian_basedMapElements (φ : F ⟶ G) : (basedMapElements φ).IsCartesian where
  isCartesian_map f ψ _ := by
    have : (πOp G).IsHomLift f ((basedMapElements φ).map ψ) :=
      (basedMapElements φ).preserves_isHomLift f ψ
    exact (inferInstance : (πOp G).IsCartesian f ((basedMapElements φ).map ψ))

end NatTrans

namespace Functor.Elements

/-- The category fibred in sets of the representable presheaf `yoneda.obj U` is equivalent to
`Over U`. -/
@[expose, simps! functor_obj inverse_obj]
def yonedaOverEquivalence (U : C) : (CategoryTheory.yoneda.obj U).Elementsᵒᵖ ≌ Over U where
  functor :=
    { obj x := Over.mk x.unop.val
      map f := Over.homMk f.unop.hom.unop f.unop.map_val }
  inverse :=
    { obj X := op ((CategoryTheory.yoneda.obj U).elementsMk (op X.left) X.hom)
      map f := op ⟨f.left.op, Over.w f⟩ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- The equivalence `yonedaOverEquivalence` is compatible with the projections to `C`. -/
lemma yonedaOverEquivalence_functor_comp_forget (U : C) :
    (yonedaOverEquivalence U).functor ⋙ Over.forget U = πOp (CategoryTheory.yoneda.obj U) :=
  rfl

end Functor.Elements

end CategoryTheory
