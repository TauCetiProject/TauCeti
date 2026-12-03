/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor

/-!
# Cartesian functors and their action on fibres

A functor `F : 𝒳 ⥤ᵇ 𝒴` of categories over `𝒮` (Mathlib's `BasedFunctor`) is *cartesian* if it
sends cartesian morphisms, in the sense of Mathlib's `Functor.IsCartesian`, to cartesian morphisms
(SGA 1, Exposé VI, Definition 5.2). When `𝒳` and `𝒴` are fibred, cartesian and strongly cartesian
morphisms agree, and these are the morphisms of fibred categories of Vistoli, Definition 3.6 and
of Stacks, Section 02XJ. Natural transformations over the identity
of `𝒮` are Mathlib's `BasedNatTrans`.

A based functor restricts to functors between the fibres. When `F` is cartesian, these
restrictions commute with the pullback functors of cleavages of `𝒳` and `𝒴` up to isomorphisms
compatible with the identity and composition isomorphisms of the cleavages, and a natural
transformation over the identity of `𝒮` restricts to natural transformations between the fibre
functors compatible with these isomorphisms.

When `𝒳` and `𝒴` are fibred, this data assembles into a strong transformation between the
pseudofunctors `Cleavage.pseudofunctor` of the cleavages, and a natural transformation over the
identity of `𝒮` gives a modification between these strong transformations.

## Main declarations

* `CategoryTheory.BasedFunctor.IsCartesian`: the based functor `F` preserves cartesian morphisms.
* `CategoryTheory.BasedFunctor.IsCartesian.of_cleavage`: it suffices to check this on the chosen
  lifts of a cleavage of the source.
* `CategoryTheory.BasedFunctor.fiberFunctor`: the functor `Fiber 𝒳.p S ⥤ Fiber 𝒴.p S` induced by
  `F`.
* `CategoryTheory.BasedFunctor.fiberFunctorPullbackIso`: for cartesian `F`, the isomorphism
  `F.fiberFunctor S ⋙ L'.pullback f ≅ L.pullback f ⋙ F.fiberFunctor R`, with its compatibility
  with `Cleavage.pullbackId` and `Cleavage.pullbackComp'`.
* `CategoryTheory.BasedNatTrans.fiberNatTrans`: the natural transformation between fibre functors
  induced by a natural transformation over the identity of `𝒮`, and its compatibility with
  `fiberFunctorPullbackIso`.
* `CategoryTheory.BasedFunctor.pseudofunctorStrongTrans`: for fibred `𝒳` and `𝒴` with cleavages
  `L` and `L'`, the strong transformation `L.pseudofunctor ⟶ L'.pseudofunctor` induced by a
  cartesian functor, with components `fiberFunctor` and naturality isomorphisms given by
  `fiberFunctorPullbackIso`.
* `CategoryTheory.BasedNatTrans.pseudofunctorModification`: the modification between such strong
  transformations induced by a natural transformation over the identity of `𝒮`.

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004]
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Functor Fiber

namespace CategoryTheory

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : BasedCategory.{v₂, u₂} 𝒮}
  {𝒴 : BasedCategory.{v₃, u₃} 𝒮}

namespace BasedFunctor

/-- A based functor is *cartesian* if it sends cartesian morphisms to cartesian morphisms
(SGA 1, Exposé VI, Definition 5.2). For fibred `𝒳` and `𝒴` this is Vistoli, Definition 3.6,
since cartesian morphisms are then strongly cartesian. -/
class IsCartesian (F : 𝒳 ⥤ᵇ 𝒴) : Prop where
  isCartesian_map {R S : 𝒮} {a b : 𝒳.obj} (f : R ⟶ S) (φ : a ⟶ b) [𝒳.p.IsCartesian f φ] :
    𝒴.p.IsCartesian f (F.map φ)

attribute [instance] IsCartesian.isCartesian_map

instance isCartesian_id (𝒳 : BasedCategory.{v₂, u₂} 𝒮) : (𝟭 𝒳).IsCartesian where
  isCartesian_map _ φ _ := inferInstanceAs (𝒳.p.IsCartesian _ φ)

instance isCartesian_comp {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (F : 𝒳 ⥤ᵇ 𝒴) (G : 𝒴 ⥤ᵇ 𝒵)
    [F.IsCartesian] [G.IsCartesian] : (F ⋙ G).IsCartesian where
  isCartesian_map f φ _ := inferInstanceAs (𝒵.p.IsCartesian f (G.map (F.map φ)))

/-- A based functor is cartesian as soon as it sends the chosen lifts of one cleavage of the
source to cartesian morphisms. -/
lemma IsCartesian.of_cleavage (F : 𝒳 ⥤ᵇ 𝒴) (L : 𝒳.p.Cleavage)
    (h : ∀ {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S), 𝒴.p.IsCartesian f (F.map (L.hom f a))) :
    F.IsCartesian where
  isCartesian_map {R S a b} f φ hφ := by
    -- View `b` as an object `b'` of the fibre over `S`. The chosen lift `L.hom f b'` has codomain
    -- `fiberInclusion.obj b'`, which is `b` only up to unfolding `Fiber.mk`, so `φ` is retyped as
    -- `φ'` with that codomain; instance search cannot see through this unfolding.
    let b' : Fiber 𝒳.p S := Fiber.mk (IsHomLift.codomain_eq 𝒳.p f φ)
    let φ' : a ⟶ fiberInclusion.obj b' := φ
    have : 𝒳.p.IsCartesian f φ' := hφ
    let e := Functor.IsCartesian.domainUniqueUpToIso 𝒳.p f (L.hom f b') φ'
    have : 𝒴.p.IsCartesian f (F.map (L.hom f b')) := h f b'
    have : 𝒴.p.IsHomLift (𝟙 R) (F.mapIso e).hom :=
      F.preserves_isHomLift (𝟙 R) e.hom
    have he : F.map φ' = (F.mapIso e).hom ≫ F.map (L.hom f b') := by
      rw [mapIso_hom, ← F.map_comp]
      exact congrArg F.map (Functor.IsCartesian.fac 𝒳.p f (L.hom f b') φ').symm
    -- The goal is about `F.map φ`, which is `F.map φ'` by definition of `φ'`.
    change 𝒴.p.IsCartesian f (F.map φ')
    rw [he]
    infer_instance

/-- The functor between the fibres over `S` induced by a based functor. -/
@[expose, implicit_reducible]
def fiberFunctor (F : 𝒳 ⥤ᵇ 𝒴) (S : 𝒮) : Fiber 𝒳.p S ⥤ Fiber 𝒴.p S :=
  Fiber.inducedFunctor (F := fiberInclusion ⋙ F.toFunctor)
    (by rw [Functor.assoc, F.w, fiberInclusion_comp_eq_const])

variable (F : 𝒳 ⥤ᵇ 𝒴)

lemma fiberFunctor_id (S : 𝒮) : (𝟭 𝒳).fiberFunctor S = 𝟭 (Fiber 𝒳.p S) :=
  rfl

lemma fiberFunctor_comp {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (G : 𝒴 ⥤ᵇ 𝒵) (S : 𝒮) :
    (F ⋙ G).fiberFunctor S = F.fiberFunctor S ⋙ G.fiberFunctor S :=
  rfl

lemma fiberInclusion_obj_fiberFunctor_obj (S : 𝒮) (a : Fiber 𝒳.p S) :
    fiberInclusion.obj ((F.fiberFunctor S).obj a) = F.obj (fiberInclusion.obj a) :=
  rfl

lemma fiberInclusion_map_fiberFunctor_map {S : 𝒮} {a b : Fiber 𝒳.p S} (φ : a ⟶ b) :
    fiberInclusion.map ((F.fiberFunctor S).map φ) = F.map (fiberInclusion.map φ) :=
  rfl

/-- A cartesian based functor sends a cartesian morphism between objects of fibres to a cartesian
morphism between the corresponding objects of the fibres of the target. -/
instance isCartesian_map_fiberInclusion [F.IsCartesian] {R S : 𝒮} {a : Fiber 𝒳.p R}
    {b : Fiber 𝒳.p S} (f : R ⟶ S) (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    [𝒳.p.IsCartesian f φ] :
    𝒴.p.IsCartesian f (F.map φ : fiberInclusion.obj ((F.fiberFunctor R).obj a) ⟶
      fiberInclusion.obj ((F.fiberFunctor S).obj b)) :=
  IsCartesian.isCartesian_map f φ

section pullback

variable [F.IsCartesian] (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)

/-- The image under `F` of the chosen lift `L.hom f a`, as a morphism between the underlying
objects of the values of the fibre functors of `F`. -/
def mapCleavageHom {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    fiberInclusion.obj ((F.fiberFunctor R).obj (L.obj f a)) ⟶
      fiberInclusion.obj ((F.fiberFunctor S).obj a) :=
  F.map (L.hom f a)

omit [F.IsCartesian] in
lemma mapCleavageHom_eq {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    F.mapCleavageHom L f a = F.map (L.hom f a) :=
  (rfl)

omit [F.IsCartesian] in
@[simp]
lemma mapCleavageHom_id {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    (𝟭 𝒳).mapCleavageHom L f a = L.hom f a :=
  (rfl)

omit [F.IsCartesian] in
lemma mapCleavageHom_comp {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (G : 𝒴 ⥤ᵇ 𝒵) {R S : 𝒮} (f : R ⟶ S)
    (a : Fiber 𝒳.p S) :
    (F ⋙ G).mapCleavageHom L f a = G.map (F.mapCleavageHom L f a) :=
  (rfl)

omit [F.IsCartesian] in
@[reassoc (attr := simp)]
lemma fiberFunctor_map_pullback_map_mapCleavageHom {R S : 𝒮} (f : R ⟶ S) {a b : Fiber 𝒳.p S}
    (φ : a ⟶ b) :
    fiberInclusion.map ((F.fiberFunctor R).map ((L.pullback f).map φ)) ≫ F.mapCleavageHom L f b =
      F.mapCleavageHom L f a ≫ fiberInclusion.map ((F.fiberFunctor S).map φ) :=
  by
  -- `F.map` of the corresponding identity in `𝒳`; the two sides have the same objects only up to
  -- unfolding `fiberFunctor`, so the final step is `exact` rather than `simpa`.
  have := congrArg F.map (L.pullback_map_fac f φ)
  simp only [F.map_comp] at this
  simp only [mapCleavageHom_eq, fiberInclusion_map_fiberFunctor_map]
  exact this

omit [F.IsCartesian] in
@[simp]
lemma fiberFunctor_map_pullbackId_hom_app (S : 𝒮) (a : Fiber 𝒳.p S) :
    fiberInclusion.map ((F.fiberFunctor S).map ((L.pullbackId S).hom.app a)) =
      F.mapCleavageHom L (𝟙 S) a :=
  congrArg F.map (L.fiberInclusion_map_pullbackId_hom_app S a)

omit [F.IsCartesian] in
@[reassoc (attr := simp)]
lemma fiberFunctor_map_pullbackComp'_hom_app_mapCleavageHom [𝒳.p.IsFibered] {R S T : 𝒮}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) (a : Fiber 𝒳.p T) :
    fiberInclusion.map ((F.fiberFunctor R).map ((L.pullbackComp' f g fg h).hom.app a)) ≫
        F.mapCleavageHom L f (L.obj g a) ≫ F.mapCleavageHom L g a =
      F.mapCleavageHom L fg a :=
  by
  -- `F.map` of the corresponding identity in `𝒳`; the two sides have the same objects only up to
  -- unfolding `fiberFunctor`, so the final step is `exact` rather than `simpa`.
  have := congrArg F.map (L.pullbackComp'_hom_app_fac f g fg h a)
  simp only [F.map_comp] at this
  simp only [mapCleavageHom_eq, fiberInclusion_map_fiberFunctor_map]
  exact this

instance isCartesian_mapCleavageHom {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    𝒴.p.IsCartesian f (F.mapCleavageHom L f a) :=
  F.isCartesian_map_fiberInclusion f (L.hom f a)

/-- For a cartesian based functor, restriction to fibres commutes with the pullback functors of
cleavages of the source and target. -/
noncomputable def fiberFunctorPullbackIso {R S : 𝒮} (f : R ⟶ S) :
    F.fiberFunctor S ⋙ L'.pullback f ≅ L.pullback f ⋙ F.fiberFunctor R :=
  NatIso.ofComponents
    (fun a ↦ isoOfIsCartesian f (L'.hom f ((F.fiberFunctor S).obj a)) (F.mapCleavageHom L f a))
    (fun {a b} φ ↦ hom_ext_of_isCartesian f (F.mapCleavageHom L f b) (by simp))

@[reassoc (attr := simp)]
lemma fiberFunctorPullbackIso_hom_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    fiberInclusion.map ((F.fiberFunctorPullbackIso L L' f).hom.app a) ≫ F.mapCleavageHom L f a =
      L'.hom f ((F.fiberFunctor S).obj a) :=
  isoOfIsCartesian_hom_fac f (L'.hom f ((F.fiberFunctor S).obj a)) (F.mapCleavageHom L f a)

@[reassoc (attr := simp)]
lemma fiberFunctorPullbackIso_inv_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    fiberInclusion.map ((F.fiberFunctorPullbackIso L L' f).inv.app a) ≫
        L'.hom f ((F.fiberFunctor S).obj a) =
      F.mapCleavageHom L f a :=
  isoOfIsCartesian_inv_fac f (L'.hom f ((F.fiberFunctor S).obj a)) (F.mapCleavageHom L f a)

/-- The comparison isomorphisms of a cartesian functor are compatible with the identity
isomorphisms of the cleavages. -/
@[reassoc (attr := simp)]
lemma fiberFunctorPullbackIso_hom_app_map_pullbackId_hom_app (S : 𝒮) (a : Fiber 𝒳.p S) :
    (F.fiberFunctorPullbackIso L L' (𝟙 S)).hom.app a ≫
        (F.fiberFunctor S).map ((L.pullbackId S).hom.app a) =
      (L'.pullbackId S).hom.app ((F.fiberFunctor S).obj a) :=
  Fiber.hom_ext (by simp)

/-- The comparison isomorphisms of a cartesian functor are compatible with the composition
isomorphisms of the cleavages. -/
@[reassoc]
lemma fiberFunctorPullbackIso_hom_app_map_pullbackComp'_hom_app [𝒳.p.IsFibered]
    [𝒴.p.IsFibered] {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber 𝒳.p T) :
    (F.fiberFunctorPullbackIso L L' fg).hom.app a ≫
        (F.fiberFunctor R).map ((L.pullbackComp' f g fg h).hom.app a) =
      (L'.pullbackComp' f g fg h).hom.app ((F.fiberFunctor T).obj a) ≫
        (L'.pullback f).map ((F.fiberFunctorPullbackIso L L' g).hom.app a) ≫
          (F.fiberFunctorPullbackIso L L' f).hom.app ((L.pullback g).obj a) := by
  subst h
  apply hom_ext_of_isCartesian (f ≫ g)
    (F.mapCleavageHom L f (L.obj g a) ≫ F.mapCleavageHom L g a)
  simp

/-- The comparison isomorphisms of the identity functor are the comparison isomorphisms between
the two cleavages. -/
lemma fiberFunctorPullbackIso_id_hom_app (L₁ L₂ : 𝒳.p.Cleavage) {R S : 𝒮} (f : R ⟶ S)
    (a : Fiber 𝒳.p S) :
    ((𝟭 𝒳).fiberFunctorPullbackIso L₁ L₂ f).hom.app a = (L₂.pullbackIso L₁ f).hom.app a :=
  hom_ext_of_isCartesian f (L₁.hom f a)
    ((fiberFunctorPullbackIso_hom_app_fac (𝟭 𝒳) L₁ L₂ f a).trans
      (L₂.pullbackIso_hom_app_fac L₁ f a).symm)

/-- The comparison isomorphisms of a composite of cartesian functors are the composites of the
comparison isomorphisms of the factors. -/
lemma fiberFunctorPullbackIso_comp_hom_app {𝒵 : BasedCategory.{v₄, u₄} 𝒮} (G : 𝒴 ⥤ᵇ 𝒵)
    [G.IsCartesian] (L'' : 𝒵.p.Cleavage) {R S : 𝒮} (f : R ⟶ S) (a : Fiber 𝒳.p S) :
    ((F ⋙ G).fiberFunctorPullbackIso L L'' f).hom.app a =
      (G.fiberFunctorPullbackIso L' L'' f).hom.app ((F.fiberFunctor S).obj a) ≫
        (G.fiberFunctor R).map ((F.fiberFunctorPullbackIso L L' f).hom.app a) := by
  apply hom_ext_of_isCartesian f ((F ⋙ G).mapCleavageHom L f a)
  rw [fiberFunctorPullbackIso_hom_app_fac]
  have h := congrArg G.map (F.fiberFunctorPullbackIso_hom_app_fac L L' f a)
  simp only [G.map_comp] at h
  -- The objects of `(F ⋙ G).fiberFunctor` are those of `G.fiberFunctor` only up to unfolding,
  -- so `rw` cannot match; the composite is assembled from `mapCleavageHom_comp`, `h` and the
  -- factorization for `G` instead.
  exact ((G.fiberFunctorPullbackIso_hom_app_fac L' L'' f _).symm.trans
    (congrArg (_ ≫ ·) h.symm)).trans
      ((assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (F.mapCleavageHom_comp L G f a).symm))

end pullback

end BasedFunctor

namespace BasedNatTrans

open BasedFunctor

variable {F G : 𝒳 ⥤ᵇ 𝒴}

/-- The natural transformation between the functors on the fibres over `S` induced by a natural
transformation over the identity of `𝒮`. -/
def fiberNatTrans (α : F ⟶ G) (S : 𝒮) : F.fiberFunctor S ⟶ G.fiberFunctor S where
  app a := ⟨α.toNatTrans.app a.val, α.isHomLift a.property⟩
  naturality _ _ φ := Fiber.hom_ext (α.toNatTrans.naturality (fiberInclusion.map φ))

@[simp]
lemma fiberNatTrans_id (F : 𝒳 ⥤ᵇ 𝒴) (S : 𝒮) :
    fiberNatTrans (BasedNatTrans.id F) S = 𝟙 (F.fiberFunctor S) :=
  (rfl)

@[simp]
lemma fiberNatTrans_comp {H : 𝒳 ⥤ᵇ 𝒴} (α : F ⟶ G) (β : G ⟶ H) (S : 𝒮) :
    fiberNatTrans (BasedNatTrans.comp α β) S = fiberNatTrans α S ≫ fiberNatTrans β S :=
  (rfl)

@[reassoc (attr := simp)]
lemma fiberNatTrans_app_mapCleavageHom (α : F ⟶ G) (L : 𝒳.p.Cleavage) {R S : 𝒮} (f : R ⟶ S)
    (a : Fiber 𝒳.p S) :
    fiberInclusion.map ((fiberNatTrans α R).app (L.obj f a)) ≫ G.mapCleavageHom L f a =
      F.mapCleavageHom L f a ≫ fiberInclusion.map ((fiberNatTrans α S).app a) :=
  (α.toNatTrans.naturality (L.hom f a)).symm

lemma fiberInclusion_map_fiberNatTrans_app (α : F ⟶ G) (S : 𝒮) (a : Fiber 𝒳.p S) :
    fiberInclusion.map ((fiberNatTrans α S).app a) = α.toNatTrans.app (fiberInclusion.obj a) :=
  (rfl)

/-- The fibre transformations of a natural transformation over the identity of `𝒮` between
cartesian functors are compatible with the comparison isomorphisms
`BasedFunctor.fiberFunctorPullbackIso`. -/
@[reassoc]
lemma map_fiberNatTrans_app_fiberFunctorPullbackIso_hom_app [F.IsCartesian] [G.IsCartesian]
    (α : F ⟶ G) (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage) {R S : 𝒮} (f : R ⟶ S)
    (a : Fiber 𝒳.p S) :
    (L'.pullback f).map ((fiberNatTrans α S).app a) ≫
        (G.fiberFunctorPullbackIso L L' f).hom.app a =
      (F.fiberFunctorPullbackIso L L' f).hom.app a ≫ (fiberNatTrans α R).app (L.obj f a) := by
  apply hom_ext_of_isCartesian f (G.mapCleavageHom L f a)
  simp

end BasedNatTrans

end CategoryTheory

/-! ### Cartesian functors and the pseudofunctors of cleavages -/

namespace CategoryTheory

open Bicategory Opposite Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 𝒴 : BasedCategory.{v₂, u₂} 𝒮}
  [𝒳.p.IsFibered] [𝒴.p.IsFibered] (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)

namespace BasedFunctor

variable (F : 𝒳 ⥤ᵇ 𝒴) [F.IsCartesian]

/-- The strong transformation between the pseudofunctors of cleavages of `𝒳` and `𝒴` induced by
a cartesian functor `F`. Its component at `S` is the functor `F.fiberFunctor S` between the fibres,
and its naturality isomorphisms are the inverses of `F.fiberFunctorPullbackIso`. -/
-- The body is exposed so that the components and naturality isomorphisms can be stated.
@[expose]
noncomputable def pseudofunctorStrongTrans : L.pseudofunctor ⟶ L'.pseudofunctor where
  app S := (F.fiberFunctor S.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete L.pseudofunctor L'.pseudofunctor
      (fun S ↦ (F.fiberFunctor S.as.unop).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm) η
  -- In the two conditions below, the bicategorical `Cat` simp lemmas do not fire because the
  -- values of `L.pseudofunctor` are fibres only after unfolding, so each condition is restated
  -- componentwise at an object `a` of the fibre, where whiskerings, unitors and associators of
  -- `Cat` are images, components and identities.
  naturality_id S := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p S.as.unop) ↦ ?_))
    change (F.fiberFunctorPullbackIso L L' (𝟙 _)).inv.app a ≫
        (L'.pullbackId _).hom.app ((F.fiberFunctor _).obj a) =
      (F.fiberFunctor _).map ((L.pullbackId _).hom.app a) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact (Iso.inv_comp_eq ((F.fiberFunctorPullbackIso L L' _).app a)).2
      (F.fiberFunctorPullbackIso_hom_app_map_pullbackId_hom_app L L' _ a).symm
  naturality_comp f g := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p _) ↦ ?_))
    change (F.fiberFunctorPullbackIso L L' _).inv.app a ≫
        (L'.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app ((F.fiberFunctor _).obj a) =
      (F.fiberFunctor _).map ((L.pullbackComp' g.as.unop f.as.unop _ rfl).hom.app a) ≫ 𝟙 _ ≫
        (F.fiberFunctorPullbackIso L L' g.as.unop).inv.app ((L.pullback f.as.unop).obj a) ≫ 𝟙 _ ≫
          (L'.pullback g.as.unop).map ((F.fiberFunctorPullbackIso L L' f.as.unop).inv.app a) ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
    refine (Iso.inv_comp_eq ((F.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    rw [Iso.app_hom, fiberFunctorPullbackIso_hom_app_map_pullbackComp'_hom_app_assoc]
    simp [← Functor.map_comp]

@[simp]
lemma pseudofunctorStrongTrans_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (F.pseudofunctorStrongTrans L L').app S = (F.fiberFunctor S.as.unop).toCatHom :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTrans_naturality {S T : LocallyDiscrete 𝒮ᵒᵖ} (f : S ⟶ T) :
    (F.pseudofunctorStrongTrans L L').naturality f =
      Cat.Hom.isoMk (F.fiberFunctorPullbackIso L L' f.as.unop).symm :=
  (rfl)

end BasedFunctor

namespace BasedNatTrans

open BasedFunctor

variable {F G : 𝒳 ⥤ᵇ 𝒴} [F.IsCartesian] [G.IsCartesian] (α : F ⟶ G)

/-- The modification between the strong transformations induced by cartesian functors `F` and `G`
given by a natural transformation `α` over the identity of `𝒮`. Its component at `S` is
`fiberNatTrans α S`. -/
noncomputable def pseudofunctorModification :
    Modification (F.pseudofunctorStrongTrans L L') (G.pseudofunctorStrongTrans L L') where
  app S := (fiberNatTrans α S.as.unop).toCatHom₂
  naturality f := by
    -- As for `BasedFunctor.pseudofunctorStrongTrans`, the condition is restated componentwise.
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun (a : Fiber 𝒳.p _) ↦ ?_))
    change (fiberNatTrans α _).app ((L.pullback f.as.unop).obj a) ≫
        (G.fiberFunctorPullbackIso L L' f.as.unop).inv.app a =
      (F.fiberFunctorPullbackIso L L' f.as.unop).inv.app a ≫
        (L'.pullback f.as.unop).map ((fiberNatTrans α _).app a)
    refine (Iso.eq_inv_comp ((F.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    rw [← Category.assoc]
    refine (Iso.comp_inv_eq ((G.fiberFunctorPullbackIso L L' _).app a)).2 ?_
    exact (map_fiberNatTrans_app_fiberFunctorPullbackIso_hom_app α L L' _ a).symm

@[simp]
lemma pseudofunctorModification_app (S : LocallyDiscrete 𝒮ᵒᵖ) :
    (pseudofunctorModification L L' α).app S = (fiberNatTrans α S.as.unop).toCatHom₂ :=
  (rfl)

end BasedNatTrans

end CategoryTheory
