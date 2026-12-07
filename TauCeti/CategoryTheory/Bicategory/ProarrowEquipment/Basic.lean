/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Proarrow equipments

A *proarrow equipment* (in the sense of Shulman [Sh, Definition C.1] and Wood [Wo, Axioms 2–4])
is a pseudofunctor `F : K ⥤ᵖ M` between bicategories that is bijective on objects, locally
fully faithful (full and faithful on each hom-category functor `F.mapFunctor a b`), and maps
every `1`-morphism `f : a ⟶ b` of `K` to a left adjoint `1`-morphism `F.map f` in `M`.

In Shulman's convention, `K` is the bicategory of tight arrows and `M` is the bicategory of
loose arrows (proarrows), and `F` sends each tight arrow to its companion.

## Main definitions

* `CategoryTheory.Pseudofunctor.IsProarrowEquipment`: typeclass asserting that a pseudofunctor
  `F : K ⥤ᵖ M` is bijective on objects, locally full and faithful, and sends every `1`-morphism
  to a left adjoint.
* `CategoryTheory.Pseudofunctor.fullyFaithfulMapFunctor`: the `Functor.FullyFaithful` witness
  on `F.mapFunctor a b` from `[F.IsProarrowEquipment]`.

## Main results

* `CategoryTheory.Pseudofunctor.IsProarrowEquipment.comp_of_fullyFaithful`: composition of a
  proarrow equipment with a locally fully faithful pseudofunctor that is bijective on objects is
  again a proarrow equipment (in particular, proarrow equipments compose).
* `CategoryTheory.Pseudofunctor.isProarrowEquipment_toPseudofunctor` and
  `CategoryTheory.Pseudofunctor.isProarrowEquipment_coreInclusion`: nontrivial witnesses from
  faithful, object-bijective functors sending every morphism to an isomorphism, such as
  `Core.inclusion C`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  20 (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Definition C.1.
* R. J. Wood, *Abstract proarrows I*, Cahiers de Topologie et Géométrie Différentielle
  Catégoriques 23 (1982), no. 3, 279–290, Axioms 2–4.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

section Definition

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- A pseudofunctor `F : K ⥤ᵖ M` is a *proarrow equipment* when it is bijective on objects,
locally fully faithful, and sends every `1`-morphism of `K` to a `1`-morphism with a right
adjoint in `M`. -/
class IsProarrowEquipment (F : K ⥤ᵖ M) : Prop where
  /-- `F` is bijective on objects. -/
  bijective_obj : Function.Bijective F.obj
  /-- `F` is locally full on every hom-category. -/
  full_mapFunctor : ∀ a b : K, (F.mapFunctor a b).Full
  /-- `F` is locally faithful on every hom-category. -/
  faithful_mapFunctor : ∀ a b : K, (F.mapFunctor a b).Faithful
  /-- Every `1`-morphism in the image of `F` has a right adjoint in `M`. -/
  isLeftAdjoint_map : ∀ {a b : K} (f : a ⟶ b), IsLeftAdjoint (F.map f)

variable (F : K ⥤ᵖ M) [F.IsProarrowEquipment]

instance (a b : K) : (F.mapFunctor a b).Full :=
  IsProarrowEquipment.full_mapFunctor (F := F) a b

instance (a b : K) : (F.mapFunctor a b).Faithful :=
  IsProarrowEquipment.faithful_mapFunctor (F := F) a b

instance {a b : K} (f : a ⟶ b) : IsLeftAdjoint (F.map f) :=
  IsProarrowEquipment.isLeftAdjoint_map (F := F) f

/-- The `Functor.FullyFaithful` witness on `F.mapFunctor a b` for a proarrow equipment `F`. -/
noncomputable def fullyFaithfulMapFunctor (a b : K) : (F.mapFunctor a b).FullyFaithful :=
  .ofFullyFaithful _

end Definition

section Closure

/-- Postcomposing a proarrow equipment with a locally fully faithful pseudofunctor that is
bijective on objects yields a proarrow equipment. -/
theorem IsProarrowEquipment.comp_of_fullyFaithful
    {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {L : Type u₂} [Bicategory.{w₂, v₂} L]
    {M : Type u₃} [Bicategory.{w₃, v₃} M]
    (F : K ⥤ᵖ L) (G : L ⥤ᵖ M) [F.IsProarrowEquipment]
    (hobj : Function.Bijective G.obj)
    [∀ a b : L, (G.mapFunctor a b).Full]
    [∀ a b : L, (G.mapFunctor a b).Faithful] :
    (F.comp G).IsProarrowEquipment where
  bijective_obj := hobj.comp (IsProarrowEquipment.bijective_obj (F := F))
  full_mapFunctor a b :=
    inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Full
  faithful_mapFunctor a b :=
    inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Faithful
  isLeftAdjoint_map f :=
    IsLeftAdjoint.mk (G.mapAdjunction (Adjunction.ofIsLeftAdjoint (F.map f)))

/-- Proarrow equipments are closed under composition of pseudofunctors. -/
instance IsProarrowEquipment.comp
    {K : Type u₁} [Bicategory.{w₁, v₁} K]
    {L : Type u₂} [Bicategory.{w₂, v₂} L]
    {M : Type u₃} [Bicategory.{w₃, v₃} M]
    (F : K ⥤ᵖ L) (G : L ⥤ᵖ M) [F.IsProarrowEquipment] [G.IsProarrowEquipment] :
    (F.comp G).IsProarrowEquipment :=
  IsProarrowEquipment.comp_of_fullyFaithful F G
    (IsProarrowEquipment.bijective_obj (F := G))

/-- The identity pseudofunctor on a bicategory whose `1`-morphisms all have right adjoints is a
proarrow equipment. -/
theorem IsProarrowEquipment.id_of_isLeftAdjoint
    (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (h : ∀ {a b : B} (f : a ⟶ b), IsLeftAdjoint f) :
    (Pseudofunctor.id B).IsProarrowEquipment where
  bijective_obj := Function.bijective_id
  full_mapFunctor a b := inferInstanceAs (𝟭 (a ⟶ b)).Full
  faithful_mapFunctor a b := inferInstanceAs (𝟭 (a ⟶ b)).Faithful
  isLeftAdjoint_map f := h f

end Closure

section Witnesses

/-- A faithful functor `Φ : C ⥤ D` that is bijective on objects and sends every morphism to an
isomorphism induces a proarrow equipment between locally discrete bicategories. -/
theorem isProarrowEquipment_toPseudofunctor
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (Φ : C ⥤ D) (hobj : Function.Bijective Φ.obj) [Φ.Faithful]
    (hiso : ∀ {a b : C} (f : a ⟶ b), IsIso (Φ.map f)) :
    Φ.toPseudofunctor.IsProarrowEquipment where
  bijective_obj :=
    ⟨fun ⟨a⟩ ⟨b⟩ h ↦ congrArg LocallyDiscrete.mk (hobj.injective (congrArg LocallyDiscrete.as h)),
      fun ⟨d⟩ ↦ let ⟨c, hc⟩ := hobj.surjective d; ⟨⟨c⟩, LocallyDiscrete.ext hc⟩⟩
  full_mapFunctor _ _ :=
    ⟨fun {f g} η ↦ by
      obtain ⟨f⟩ := f
      obtain ⟨g⟩ := g
      exact ⟨eqToHom (Discrete.ext
        (Φ.map_injective (congrArg Discrete.as (LocallyDiscrete.eq_of_hom η)))),
        Subsingleton.elim _ _⟩⟩
  faithful_mapFunctor _ _ := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  isLeftAdjoint_map {a b} f := by
    obtain ⟨f⟩ := f
    have : IsIso (Φ.map f) := hiso f
    refine IsLeftAdjoint.mk (g := (inv (Φ.map f)).toLoc)
      { unit := eqToHom (Discrete.ext (IsIso.hom_inv_id (Φ.map f)).symm)
        counit := eqToHom (Discrete.ext (IsIso.inv_hom_id (Φ.map f)))
        left_triangle := Subsingleton.elim _ _
        right_triangle := Subsingleton.elim _ _ }

/-- The inclusion of the core groupoid of any category induces a proarrow equipment on locally
discrete bicategories. -/
instance isProarrowEquipment_coreInclusion (C : Type u₁) [Category.{v₁} C] :
    (Core.inclusion C).toPseudofunctor.IsProarrowEquipment :=
  isProarrowEquipment_toPseudofunctor (Core.inclusion C)
    ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Core.mk h, fun d ↦ ⟨⟨d⟩, rfl⟩⟩
    (fun f ↦ f.iso.isIso_hom)

/-- The identity pseudofunctor on the locally discrete bicategory of a groupoid is a proarrow
equipment. -/
instance isProarrowEquipment_id_locallyDiscrete (G : Type u₁) [Groupoid.{v₁} G] :
    (Pseudofunctor.id (LocallyDiscrete G)).IsProarrowEquipment :=
  IsProarrowEquipment.id_of_isLeftAdjoint (LocallyDiscrete G) fun {a b} f ↦
    IsLeftAdjoint.mk (g := (Groupoid.inv f.as).toLoc)
      { unit := eqToHom (Discrete.ext (by simp))
        counit := eqToHom (Discrete.ext (by simp))
        left_triangle := Subsingleton.elim _ _
        right_triangle := Subsingleton.elim _ _ }

end Witnesses

end CategoryTheory.Pseudofunctor
