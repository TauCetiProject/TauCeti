/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.FiberedCategory.Cleavage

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
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cleavage

open Category Opposite Bicategory Fiber

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFibered] (L : p.Cleavage)

omit [p.IsFibered] in
/-- Transporting the chosen cartesian lift along an equality of base morphisms. -/
lemma fiberInclusion_map_eqToHom_comp_hom {R S : 𝒮} {f f' : R ⟶ S} (h : f = f') (a : Fiber p S)
    (e : L.obj f a = L.obj f' a) :
    fiberInclusion.map (eqToHom e) ≫ L.hom f' a = L.hom f a := by
  subst h
  simp

/-- The pseudofunctor `𝒮ᵒᵖ ⥤ Cat` determined by a cleavage of a fibred functor `p`: it sends `S`
to the fibre `Fiber p S`, a morphism `f` to the pullback functor `L.pullback f`, and its identity
and composition isomorphisms are `L.pullbackId` and `L.pullbackComp`. -/
@[expose, simps! obj map mapId mapComp]
noncomputable def pseudofunctor : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂} :=
  LocallyDiscrete.mkPseudofunctor
    (fun S ↦ Cat.of (Fiber p S.unop))
    (fun f ↦ (L.pullback f.unop).toCatHom)
    (fun S ↦ Cat.Hom.isoMk (L.pullbackId S.unop))
    (fun f g ↦ Cat.Hom.isoMk (L.pullbackComp g.unop f.unop))
    (fun f g h ↦ by
      ext a
      apply L.hom_ext
      simpa using (L.fiberInclusion_map_eqToHom_comp_hom (by simp) a _).symm)
    (fun f ↦ by
      ext a
      apply L.hom_ext
      simpa using (L.fiberInclusion_map_eqToHom_comp_hom (by simp) a _).symm)
    (fun f ↦ by
      ext a
      apply L.hom_ext
      simpa using (L.fiberInclusion_map_eqToHom_comp_hom (by simp) a _).symm)

variable (L' : p.Cleavage)

/-- The strong transformation between the pseudofunctors of two cleavages `L` and `L'`. Its
components are identity functors and its naturality isomorphisms are `L.pullbackIso L'`. -/
noncomputable def pseudofunctorStrongTrans :
    Pseudofunctor.StrongTrans L.pseudofunctor L'.pseudofunctor where
  app S := 𝟙 _
  naturality f := Cat.Hom.isoMk (L.pullbackIso L' f.as.unop)
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl := Subsingleton.elim η (𝟙 _)
    ext a
    change 𝟙 _ ≫ (L.pullbackIso L' _).hom.app a = (L.pullbackIso L' _).hom.app a ≫ 𝟙 _
    simp
  naturality_id S := by
    ext a
    change (L.pullbackIso L' _).hom.app a ≫ (L'.pullbackId _).hom.app a =
      (L.pullbackId _).hom.app a ≫ 𝟙 _ ≫ 𝟙 _
    simpa using L.pullbackIso_hom_app_pullbackId_hom_app L' _ a
  naturality_comp f g := by
    ext a
    change (L.pullbackIso L' _).hom.app a ≫ (L'.pullbackComp _ _).hom.app a =
      (L.pullbackComp _ _).hom.app a ≫ 𝟙 _ ≫ (L.pullbackIso L' _).hom.app _ ≫ 𝟙 _ ≫
        (L'.pullback _).map ((L.pullbackIso L' _).hom.app a) ≫ 𝟙 _
    simpa using L.pullbackIso_hom_app_pullbackComp'_hom_app L' _ _ _ rfl a

end CategoryTheory.Functor.Cleavage
