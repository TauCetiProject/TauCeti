/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.FiberedCategory.Cleavage
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids

/-!
# The pseudofunctor of a cleavage

Let `p : 𝒳 ⥤ 𝒮` be a fibred functor with a cleavage `L`. The pullback functors
`L.pullback f : Fiber p S ⥤ Fiber p R`, together with the identity isomorphisms `L.pullbackId` and
the composition isomorphisms `L.pullbackComp`, form a pseudofunctor
`LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` sending `S` to the fibre `Fiber p S`
([Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)). The comparison isomorphisms
`Cleavage.pullbackIso` between two cleavages assemble into a strong transformation between the
corresponding pseudofunctors.

The converse direction is in Mathlib: for a pseudofunctor `F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat`, the
projection `Pseudofunctor.CoGrothendieck.forget F : ∫ᶜ F ⥤ 𝒮` is fibred, and its fibre over `S`
is equivalent to `F.obj ⟨op S⟩` through `Fiber.inducedFunctor (CoGrothendieck.comp_const F S)`
(see `Mathlib.CategoryTheory.FiberedCategory.Grothendieck`).

## Main declarations

* `CategoryTheory.Functor.Cleavage.pseudofunctor`: the pseudofunctor `𝒮ᵒᵖ ⥤ Cat` of fibres and
  pullback functors determined by a cleavage of a fibred functor.
* `CategoryTheory.Functor.Cleavage.pseudofunctorStrongTrans`: the strong transformation between
  the pseudofunctors of two cleavages, with identity components and naturality isomorphisms given
  by `Cleavage.pullbackIso`.
* `CategoryTheory.Functor.Cleavage.isFiberedInGroupoids_iff_isGroupoid_pseudofunctor_obj`: a
  fibered category is fibred in groupoids iff the pseudofunctor of a cleavage takes groupoid
  values (Stacks, Section 003S).
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cleavage

open Category Opposite Bicategory Fiber

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFibered] (L : p.Cleavage)

/-- The pseudofunctor `𝒮ᵒᵖ ⥤ Cat` determined by a cleavage of a fibred functor `p`: it sends `S`
to the fibre `Fiber p S`, a morphism `f` to the pullback functor `L.pullback f`, and its identity
and composition isomorphisms are `L.pullbackId` and `L.pullbackComp'`. -/
-- The body is exposed so that the fibres and pullback functors are definitionally `Fiber p S`
-- and `L.pullback f`, as needed to state the formulas for `pseudofunctorStrongTrans`.
@[expose, simps! obj map mapId mapComp]
noncomputable def pseudofunctor : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun S ↦ Cat.of (Fiber p S.unop))
    (fun f ↦ L.pullback f.unop) (fun S ↦ L.pullbackId S.unop)
    (fun f g fg h ↦ L.pullbackComp' g.unop f.unop fg.unop (by rw [← h]; rfl))
    (fun _ _ _ _ _ _ _ _ _ _ a ↦ L.pullbackComp'_hom_app_map_pullbackComp'_hom_app _ _ _ _ _ _
      _ _ _ a)
    (fun _ _ a ↦ L.pullbackComp'_hom_app_map_pullbackId_hom_app _ _ a)
    (fun _ _ a ↦ L.pullbackComp'_hom_app_pullbackId_hom_app _ _ a)

variable (L' : p.Cleavage)

/-- The strong transformation between the pseudofunctors of two cleavages `L` and `L'`. Its
components are identity functors and its naturality isomorphisms are given by
`L.pullbackIso L'`. -/
-- The body is exposed so that the naturality isomorphisms can be stated with the identity
-- components as endpoints.
@[expose, simps app naturality]
noncomputable def pseudofunctorStrongTrans :
    Pseudofunctor.StrongTrans L.pseudofunctor L'.pseudofunctor where
  app _ := 𝟙 _
  naturality f := ρ_ _ ≪≫ Cat.Hom.isoMk (L.pullbackIso L' f.as.unop) ≪≫ (λ_ _).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor L'.pseudofunctor
      (fun _ ↦ 𝟙 _) (fun f ↦ ρ_ _ ≪≫ Cat.Hom.isoMk (L.pullbackIso L' f.as.unop) ≪≫ (λ_ _).symm) η
  naturality_id S :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_id _ _ _
      (L.pullbackIso_hom_app_pullbackId_hom_app L' S.as.unop)
  naturality_comp f g :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _ _
      (L.pullbackIso_hom_app_pullbackComp'_hom_app L' g.as.unop f.as.unop _ _)

end CategoryTheory.Functor.Cleavage

namespace CategoryTheory.Functor.Cleavage

open Opposite

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- The pseudofunctor of a cleavage of a category fibred in groupoids takes groupoid values. -/
instance isGroupoid_pseudofunctor_obj [p.IsFiberedInGroupoids] (L : p.Cleavage)
    (S : LocallyDiscrete 𝒮ᵒᵖ) : IsGroupoid (L.pseudofunctor.obj S) :=
  inferInstanceAs (IsGroupoid (Fiber p S.as.unop))

/-- A fibered category is fibred in groupoids iff the pseudofunctor of one (equivalently, any)
cleavage takes groupoid values. -/
lemma isFiberedInGroupoids_iff_isGroupoid_pseudofunctor_obj [p.IsFibered] (L : p.Cleavage) :
    p.IsFiberedInGroupoids ↔ ∀ S, IsGroupoid (L.pseudofunctor.obj S) :=
  ⟨fun _ _ ↦ inferInstance, fun h ↦
    have (S : 𝒮) : IsGroupoid (Fiber p S) := h ⟨op S⟩
    .of_isGroupoid_fiber p⟩

end CategoryTheory.Functor.Cleavage
