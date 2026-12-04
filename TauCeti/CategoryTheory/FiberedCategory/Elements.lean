/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids

/-!
# The category fibred in sets of a presheaf

A presheaf of types `F : Cᵒᵖ ⥤ Type w` defines a category over `C`: the opposite of its category
of elements, projecting an element `x : F.obj (op U)` to `U` (Stacks, Section 0040). This
projection is fibred in groupoids, and its fibre over `U` is discrete with objects the elements
of `F.obj (op U)`: it is a category fibred in sets. A natural transformation of presheaves induces
a based functor between these categories, and every based functor between them, automatically
cartesian, arises from a unique natural transformation (Stacks, Section 0040).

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
* `CategoryTheory.NatTrans.basedMapElements`: the based functor induced by a natural
  transformation of presheaves. It is cartesian, as is every based functor into a category fibred
  in groupoids (`BasedFunctor.isCartesian_of_isFiberedInGroupoids` in
  `TauCeti.CategoryTheory.FiberedCategory.CartesianFunctor`).
* `CategoryTheory.NatTrans.ofBasedFunctor`, `CategoryTheory.NatTrans.basedMapElementsEquiv`:
  the natural transformation underlying a based functor between categories fibred in sets, and
  the resulting bijection between natural transformations and such based functors.
* `CategoryTheory.Functor.Elements.yonedaOverEquivalence`: the category fibred in sets of
  `yoneda.obj U` is equivalent to `Over U`, compatibly with the projections to `C`.

## References

* [Stacks Project, Section 0040](https://stacks.math.columbia.edu/tag/0040)
* [Stacks Project, Section 003S](https://stacks.math.columbia.edu/tag/003S)
-/

public section

universe w v u v₂ u₂ v₃ u₃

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

instance faithful_πOp : (πOp F).Faithful :=
  inferInstanceAs (π F).leftOp.Faithful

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

@[simp]
lemma homOfRestrict_unop_hom {V U : C} (g : V ⟶ U) (x : F.obj (op U)) :
    (homOfRestrict g x).unop.hom = g.op :=
  (rfl)

lemma πOp_map_homOfRestrict {V U : C} (g : V ⟶ U) (x : F.obj (op U)) :
    (πOp F).map (homOfRestrict g x) = g :=
  (rfl)

instance isHomLift_homOfRestrict {V U : C} (g : V ⟶ U) (x : F.obj (op U)) :
    (πOp F).IsHomLift g (homOfRestrict g x) :=
  (πOp_map_homOfRestrict g x) ▸ IsHomLift.map (p := πOp F) (homOfRestrict g x)

/-- Every morphism of the category fibred in sets of a presheaf is strongly cartesian. -/
instance isStronglyCartesian_πOp {R S : C} {a b : F.Elementsᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
    [(πOp F).IsHomLift f φ] : (πOp F).IsStronglyCartesian f φ where
  universal_property' {a'} g φ' _ := by
    obtain rfl := IsHomLift.domain_eq (πOp F) f φ
    obtain rfl := IsHomLift.codomain_eq (πOp F) f φ
    obtain rfl := IsHomLift.eq_of_isHomLift (πOp F) f φ
    have hφ' : (πOp F).map φ' = g ≫ (πOp F).map φ :=
      (IsHomLift.eq_of_isHomLift (πOp F) (g ≫ (πOp F).map φ) φ').symm
    rw [πOp_map, πOp_map] at hφ'
    -- In `Cᵒᵖ`, `(f ≫ g).unop = g.unop ≫ f.unop` and `g.op.unop = g` hold by definition, so
    -- `hφ'` is the `unop` of the following equation; the same applies below.
    have hhom : φ'.unop.hom = φ.unop.hom ≫ g.op := Quiver.Hom.unop_inj hφ'
    have hval : F.map g.op a.unop.val = a'.unop.val := by
      rw [← φ.unop.map_val, ← φ'.unop.map_val, hhom, F.map_comp, types_comp_apply]
    let χ : a' ⟶ a := op ⟨g.op, hval⟩
    have hχ : (πOp F).IsHomLift g χ := IsHomLift.map (p := πOp F) χ
    refine ⟨χ, ⟨hχ, Quiver.Hom.unop_inj (hom_ext hhom.symm)⟩,
      fun χ' ⟨_, _⟩ ↦ Quiver.Hom.unop_inj (hom_ext (Quiver.Hom.unop_inj ?_))⟩
    have hχ' := (IsHomLift.eq_of_isHomLift (πOp F) g χ').symm
    rw [πOp_map] at hχ'
    exact hχ'

/-- The category fibred in sets of a presheaf is fibred in groupoids. -/
instance isFiberedInGroupoids_πOp : (πOp F).IsFiberedInGroupoids where
  exists_isCartesian' {a} _ f :=
    ⟨_, homOfRestrict f a.unop.val, inferInstance⟩
  isStronglyCartesian _ _ _ := inferInstance

/-- A morphism of the fibre over `U` of the category fibred in sets of a presheaf has underlying
morphism of `Cᵒᵖ` the identity, transported along the equality of the underlying objects. -/
lemma fiberInclusion_map_unop_hom {U : C} {a b : Fiber (πOp F) U} (φ : a ⟶ b) :
    (Fiber.fiberInclusion.map φ).unop.hom =
      eqToHom (congrArg op (b.property.trans a.property.symm)) := by
  have : (πOp F).IsHomLift (𝟙 U) (Fiber.fiberInclusion.map φ) := φ.property
  apply Quiver.Hom.unop_inj
  have h := IsHomLift.fac' (πOp F) (𝟙 U) (Fiber.fiberInclusion.map φ)
  simp only [πOp_map, Category.id_comp, eqToHom_trans] at h
  exact h.trans (eqToHom_unop _).symm

/-- The fibres of the category fibred in sets of a presheaf are discrete. -/
instance isDiscrete_fiber_πOp (U : C) : IsDiscrete (Fiber (πOp F) U) where
  subsingleton a b := ⟨fun φ ψ ↦ Fiber.hom_ext <| Quiver.Hom.unop_inj <| hom_ext <|
    (fiberInclusion_map_unop_hom φ).trans (fiberInclusion_map_unop_hom ψ).symm⟩
  eq_of_hom {a b} φ := by
    have h := (Fiber.fiberInclusion.map φ).unop.map_val
    rw [fiberInclusion_map_unop_hom] at h
    exact Subtype.ext (unop_injective (Functor.Elements.ext _ _ _ h).symm)

/-- The objects of the fibre over `U` of the category fibred in sets of a presheaf `F` are the
elements of `F.obj (op U)`. -/
def fiberπOpEquiv (U : C) : Fiber (πOp F) U ≃ F.obj (op U) where
  toFun a := F.map (eqToHom (congrArg op a.property)) a.val.unop.val
  invFun x := Fiber.mk (p := πOp F) (a := op (F.elementsMk (op U) x)) rfl
  left_inv := by
    rintro ⟨⟨@⟨X, x⟩⟩, rfl⟩
    -- Both transports are along proofs of `X = X`.
    refine Subtype.ext (unop_injective (Functor.Elements.ext _ _ rfl ?_))
    change F.map (eqToHom rfl) (F.map (eqToHom rfl) x) = x
    simp
  right_inv x := by
    -- The transport is along a proof of `op U = op U`.
    change F.map (eqToHom rfl) x = x
    simp

@[simp]
lemma fiberπOpEquiv_apply {U : C} (a : Fiber (πOp F) U) :
    fiberπOpEquiv U a = F.map (eqToHom (congrArg op a.property)) a.val.unop.val :=
  (rfl)

@[simp]
lemma fiberπOpEquiv_symm_apply_val {U : C} (x : F.obj (op U)) :
    ((fiberπOpEquiv U).symm x).val = op (F.elementsMk (op U) x) :=
  (rfl)

/-- If a morphism of the category fibred in sets lies over `f : V ⟶ U`, the element of its domain
is the restriction along `f` of the element of its codomain. -/
lemma fiberπOpEquiv_eq_map_of_isHomLift {V U : C} {a b : F.Elementsᵒᵖ}
    (ha : (πOp F).obj a = V) (hb : (πOp F).obj b = U) (f : V ⟶ U) (ψ : a ⟶ b)
    [(πOp F).IsHomLift f ψ] : fiberπOpEquiv V ⟨a, ha⟩ = F.map f.op (fiberπOpEquiv U ⟨b, hb⟩) := by
  obtain ⟨@⟨X, x⟩⟩ := a
  obtain ⟨@⟨Y, y⟩⟩ := b
  subst ha hb
  obtain rfl := IsHomLift.eq_of_isHomLift (πOp F) f ψ
  -- `fiberπOpEquiv_apply` does not apply here: after `subst` the fibre objects are indexed by
  -- `(πOp F).obj (op ⟨x⟩)`, which `rw` and `simp` do not unfold to `X.unop`. Both transports are
  -- along proofs of `X = X` and `Y = Y`, so the goal is restated with `eqToHom rfl`.
  change F.map (eqToHom rfl) x = F.map ψ.unop.hom (F.map (eqToHom rfl) y)
  simpa using ψ.unop.map_val.symm

end Functor.Elements

/-- A based functor is determined by its underlying functor. -/
lemma BasedFunctor.toFunctor_injective {𝒳 : BasedCategory.{v₂, u₂} C}
    {𝒴 : BasedCategory.{v₃, u₃} C} :
    Function.Injective (BasedFunctor.toFunctor (𝒳 := 𝒳) (𝒴 := 𝒴)) := by
  rintro ⟨F, _⟩ ⟨G, _⟩ (rfl : F = G)
  rfl

namespace NatTrans

open Functor.Elements

variable {F G : Cᵒᵖ ⥤ Type w}

/-- The based functor between categories fibred in sets induced by a natural transformation of
presheaves. -/
-- The body is exposed so that the objects of `basedMapElements φ` are definitionally those of
-- `φ.mapElements.op`, as needed to state `basedMapElements_map`.
@[expose]
def basedMapElements (φ : F ⟶ G) : basedCategory F ⥤ᵇ basedCategory G where
  toFunctor := φ.mapElements.op
  w := rfl

@[simp]
lemma basedMapElements_obj (φ : F ⟶ G) (x : F.Elementsᵒᵖ) :
    (basedMapElements φ).obj x = op (φ.mapElements.obj x.unop) :=
  rfl

@[simp]
lemma basedMapElements_map (φ : F ⟶ G) {x y : F.Elementsᵒᵖ} (f : x ⟶ y) :
    (basedMapElements φ).map f = (φ.mapElements.map f.unop).op :=
  rfl

@[simp]
lemma basedMapElements_id (F : Cᵒᵖ ⥤ Type w) :
    basedMapElements (𝟙 F) = BasedFunctor.id (basedCategory F) :=
  rfl

lemma basedMapElements_comp {H : Cᵒᵖ ⥤ Type w} (φ : F ⟶ G) (ψ : G ⟶ H) :
    basedMapElements (φ ≫ ψ) = (basedMapElements φ).comp (basedMapElements ψ) :=
  rfl

variable (H : basedCategory F ⥤ᵇ basedCategory G)

/-- The natural transformation of presheaves underlying a based functor between their categories
fibred in sets: it sends `x : F.obj U` to the element of `G.obj U` given by `H.obj x`. -/
def ofBasedFunctor : F ⟶ G where
  app U := ↾fun x ↦ fiberπOpEquiv U.unop ⟨H.obj (op (F.elementsMk U x)), H.w_obj _⟩
  naturality U V g := by
    ext x
    have := H.preserves_isHomLift g.unop (homOfRestrict g.unop x)
    exact fiberπOpEquiv_eq_map_of_isHomLift (H.w_obj (op (F.elementsMk V (F.map g x))))
      (H.w_obj (op (F.elementsMk U x))) g.unop (H.map (homOfRestrict g.unop x))

@[simp]
lemma ofBasedFunctor_app (U : Cᵒᵖ) (x : F.obj U) :
    (ofBasedFunctor H).app U x =
      fiberπOpEquiv U.unop ⟨H.obj (op (F.elementsMk U x)), H.w_obj _⟩ :=
  (rfl)

/-- A natural transformation is recovered from its based functor. -/
@[simp]
lemma ofBasedFunctor_basedMapElements (φ : F ⟶ G) : ofBasedFunctor (basedMapElements φ) = φ := by
  ext U x
  -- `ofBasedFunctor_app` and `fiberπOpEquiv_apply` do not match the goal, which `ext` states with
  -- the underlying function of the morphism in `Type`. The transport is along a proof of `U = U`.
  change G.map (eqToHom rfl) (φ.app U x) = φ.app U x
  simp

/-- Every based functor between categories fibred in sets is the based functor of a natural
transformation. -/
@[simp]
lemma basedMapElements_ofBasedFunctor : basedMapElements (ofBasedFunctor H) = H := by
  have hobj (x : F.Elementsᵒᵖ) : (basedMapElements (ofBasedFunctor H)).obj x = H.obj x := by
    have h₁ : (H.obj x).unop.obj = x.unop.obj := by simpa using congrArg op (H.w_obj x)
    exact unop_injective (Functor.Elements.ext _ _ h₁ rfl).symm
  have hfun : (basedMapElements (ofBasedFunctor H)).toFunctor = H.toFunctor := by
    refine Functor.ext hobj fun x y f ↦ (πOp G).map_injective ?_
    have h := Functor.congr_hom H.w f
    simp only [Functor.comp_map] at h
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, h]
    simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
    simpa using Functor.congr_hom (basedMapElements (ofBasedFunctor H)).w f
  exact BasedFunctor.toFunctor_injective hfun

/-- Natural transformations of presheaves correspond to based functors between their categories
fibred in sets. Such based functors are automatically cartesian
(`BasedFunctor.isCartesian_of_isFiberedInGroupoids`). -/
def basedMapElementsEquiv : (F ⟶ G) ≃ (basedCategory F ⥤ᵇ basedCategory G) where
  toFun := basedMapElements
  invFun := ofBasedFunctor
  left_inv := ofBasedFunctor_basedMapElements
  right_inv := basedMapElements_ofBasedFunctor

@[simp]
lemma basedMapElementsEquiv_apply (φ : F ⟶ G) : basedMapElementsEquiv φ = basedMapElements φ :=
  (rfl)

@[simp]
lemma basedMapElementsEquiv_symm_apply (H : basedCategory F ⥤ᵇ basedCategory G) :
    basedMapElementsEquiv.symm H = ofBasedFunctor H :=
  (rfl)

end NatTrans

namespace Functor.Elements

/-- The category fibred in sets of the representable presheaf `yoneda.obj U` is equivalent to
`Over U`. -/
-- The body is exposed because the `simps!` lemmas are `rfl` proofs, which the module system
-- only accepts for exposed definitions.
@[expose, simps! functor_obj functor_map inverse_obj inverse_map]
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
