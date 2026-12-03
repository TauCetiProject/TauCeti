/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# The Grothendieck construction of the pseudofunctor of a cleavage

Let `p : 𝒳 ⥤ 𝒮` be a fibred functor with a cleavage `L`, and let `L.pseudofunctor` be the
associated pseudofunctor `LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat` of fibres and pullback functors. An object
of its Grothendieck construction `∫ᶜ L.pseudofunctor` is an object `S` of `𝒮` together with an
object `a` of the fibre of `p` over `S`, and a morphism `(R, a) ⟶ (S, b)` is a morphism
`f : R ⟶ S` together with a vertical morphism `a ⟶ f^* b` into the chosen pullback. Composing the
vertical morphism with the chosen cartesian lift of `f` gives a functor
`∫ᶜ L.pseudofunctor ⥤ 𝒳` over `𝒮`, which is an equivalence of categories
([Stacks, Tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ); Vistoli, Theorem 3.45). Together
with Mathlib's identification of the fibres of `∫ᶜ F` with the values of a pseudofunctor `F`,
this compares fibred categories with pseudofunctors in the direction from cleavages.

## Main declarations

* `CategoryTheory.Functor.Cleavage.fromCoGrothendieck`: the functor `∫ᶜ L.pseudofunctor ⥤ 𝒳`.
* `CategoryTheory.Functor.Cleavage.fromCoGrothendieck_comp_eq_forget`: it lies over `𝒮`, that
  is, its composite with `p` is the projection `Pseudofunctor.CoGrothendieck.forget`.
* `CategoryTheory.Functor.Cleavage.fromCoGrothendieck`'s `IsEquivalence` instance: it is an
  equivalence of categories.

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004]
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cleavage

open Category Opposite Fiber Pseudofunctor.CoGrothendieck

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  [p.IsFibered] (L : p.Cleavage)

/-- The functor from the Grothendieck construction of the pseudofunctor of a cleavage `L` to `𝒳`.
It sends `(S, a)` to `a`, and a morphism given by `f : R ⟶ S` and a vertical morphism
`φ : a ⟶ L.obj f b` to `φ` followed by the chosen cartesian lift `L.hom f b`. -/
-- The body is exposed because the statements of `fromCoGrothendieck_obj` and
-- `fromCoGrothendieck_map` only typecheck after unfolding it: the type of `X.fiber` is
-- `L.pseudofunctor.obj ⟨op X.base⟩`, which is `Fiber p X.base` only by definition.
@[expose, simps obj]
noncomputable def fromCoGrothendieck : ∫ᶜ L.pseudofunctor ⥤ 𝒳 where
  obj X := fiberInclusion.obj (X.fiber : Fiber p X.base)
  map {X Y} φ := fiberInclusion.map (φ.fiber : (X.fiber : Fiber p X.base) ⟶ L.obj φ.base Y.fiber) ≫
    L.hom φ.base Y.fiber
  -- The identity and composition of `∫ᶜ L.pseudofunctor` are given by `mapId` and `mapComp` of
  -- `L.pseudofunctor`, whose components are by definition those of `L.pullbackId` and
  -- `L.pullbackComp'`, so the cleavage lemmas apply after unfolding. For composition, the law is
  -- first proved for objects and morphisms of the fibres `Fiber p S`, where `simp` applies.
  map_id X := L.pullbackId_inv_app_fac X.base X.fiber
  map_comp {X Y Z} φ ψ := by
    have key {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) (a : Fiber p R) (b : Fiber p S)
        (c : Fiber p T) (φ : a ⟶ L.obj f b) (ψ : b ⟶ L.obj g c) :
        fiberInclusion.map (φ ≫ (L.pullback f).map ψ ≫
            (L.pullbackComp' f g (f ≫ g) rfl).inv.app c) ≫ L.hom (f ≫ g) c =
          (fiberInclusion.map φ ≫ L.hom f b) ≫ fiberInclusion.map ψ ≫ L.hom g c := by
      simp
    exact key _ _ _ _ _ φ.fiber ψ.fiber

@[simp]
lemma fromCoGrothendieck_map {X Y : ∫ᶜ L.pseudofunctor} (φ : X ⟶ Y) :
    L.fromCoGrothendieck.map φ =
      fiberInclusion.map (φ.fiber : (X.fiber : Fiber p X.base) ⟶ L.obj φ.base Y.fiber) ≫
        L.hom φ.base Y.fiber :=
  (rfl)

-- Instance search cannot see the fibre `Fiber p S` in the type `L.pseudofunctor.obj ⟨op S⟩` of
-- the fibre component of an object of `∫ᶜ L.pseudofunctor`, so the instance below is obtained by
-- unification from this statement about objects of `Fiber p S`.
private lemma isHomLift_fiberInclusion_map_comp_hom {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R)
    (b : Fiber p S) (φ : a ⟶ L.obj f b) : IsHomLift p f (fiberInclusion.map φ ≫ L.hom f b) :=
  inferInstance

/-- The image of a morphism of `∫ᶜ L.pseudofunctor` lies over its base morphism. -/
instance isHomLift_fromCoGrothendieck_map {X Y : ∫ᶜ L.pseudofunctor} (φ : X ⟶ Y) :
    IsHomLift p φ.base (L.fromCoGrothendieck.map φ) :=
  L.isHomLift_fiberInclusion_map_comp_hom φ.base X.fiber Y.fiber φ.fiber

/-- The comparison functor lies over `𝒮`: composed with `p`, it is the projection of the
Grothendieck construction. -/
lemma fromCoGrothendieck_comp_eq_forget : L.fromCoGrothendieck ⋙ p = forget L.pseudofunctor :=
  Functor.ext (fun X ↦ X.fiber.property) fun _ _ φ ↦ IsHomLift.fac' p φ.base _

/-- The functor `fromCoGrothendieck` is faithful. -/
instance : L.fromCoGrothendieck.Faithful where
  map_injective {X Y} φ φ' h := by
    have : IsHomLift p φ'.base (L.fromCoGrothendieck.map φ) := h ▸ inferInstance
    have hbase := (IsHomLift.fac p φ.base (L.fromCoGrothendieck.map φ)).trans
      (IsHomLift.fac p φ'.base (L.fromCoGrothendieck.map φ)).symm
    obtain ⟨f, φ⟩ := φ
    obtain ⟨f', φ'⟩ := φ'
    obtain rfl : f = f' := hbase
    congr 1
    exact L.hom_ext h

/-- The functor `fromCoGrothendieck` is full: every morphism between images in `𝒳` is the image
of a morphism of `∫ᶜ L.pseudofunctor`, obtained by factoring it through the chosen cartesian lift
over its image in `𝒮`. -/
instance : L.fromCoGrothendieck.Full where
  map_surjective {X Y} ψ := by
    let f : X.base ⟶ Y.base := eqToHom X.fiber.property.symm ≫ p.map ψ ≫ eqToHom Y.fiber.property
    have : IsHomLift p f (ψ : fiberInclusion.obj (X.fiber : Fiber p X.base) ⟶
        fiberInclusion.obj (Y.fiber : Fiber p Y.base)) :=
      IsHomLift.of_fac p f ψ X.fiber.property Y.fiber.property rfl
    -- Instance search does not find `this` for `L.lift f ψ`: the objects `X.fiber` and `Y.fiber`
    -- have type `L.pseudofunctor.obj _`, which is `Fiber p _` only by definition, so the
    -- instance is passed explicitly.
    exact ⟨⟨f, @lift _ _ _ _ _ L _ _ f X.fiber Y.fiber ψ this⟩,
      @lift_fac _ _ _ _ _ L _ _ f X.fiber Y.fiber ψ this⟩

/-- The functor `fromCoGrothendieck` is essentially surjective: every object of `𝒳` is the image
of itself, regarded as an object of the fibre over its image in `𝒮`. -/
instance : L.fromCoGrothendieck.EssSurj where
  mem_essImage x := ⟨⟨p.obj x, (Fiber.mk (rfl : p.obj x = p.obj x) : Fiber p (p.obj x))⟩,
    ⟨Iso.refl _⟩⟩

/-- The Grothendieck construction of the pseudofunctor of a cleavage is equivalent to `𝒳`. -/
instance : L.fromCoGrothendieck.IsEquivalence where

end CategoryTheory.Functor.Cleavage
