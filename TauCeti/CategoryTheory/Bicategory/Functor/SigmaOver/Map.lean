/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Functoriality of the extension of a pseudofunctor from a slice

A strong transformation `η : F ⟶ F'` between `Cat`-valued pseudofunctors on
`LocallyDiscrete (Over S)ᵒᵖ` induces a strong transformation
`CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η : sigmaOver F ⟶ sigmaOver F'` between their
extensions to `C`, which sends a pair `(a, x)` of a morphism `a : T ⟶ S` and an object `x` of `F`
over `Over.mk a` to `(a, η x)`. It is fully faithful, respectively an equivalence, on fibres if `η`
is.

## Main declarations

* `CategoryTheory.Pseudofunctor.sigmaOver.mapFiber η T`: the functor on fibres over `T`.
* `CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η`: the strong transformation.
* `CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTransId`,
  `CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTransComp`: the extension respects identities
  and composites.
* `CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTransFunctor F F'`: the extension as a functor on
  strong transformations and their modifications.
* `CategoryTheory.Pseudofunctor.sigmaOver.fullyFaithfulMapFiber`: it is fully faithful on the fibre
  over `T` if `η` is fully faithful on the fibres over all morphisms `T ⟶ S`.
* `CategoryTheory.Pseudofunctor.sigmaOver.isEquivalence_mapStrongTrans_app`: it is an equivalence on
  the fibre over `T` if `η` is an equivalence on the fibres over all morphisms `T ⟶ S`.
-/

public noncomputable section

universe v' u' v u

open CategoryTheory

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {S : C}
  {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : F ⟶ F')

/-- The functor of `η` on the fibres over `X`. -/
abbrev appFunctor (X : Over S) : F.obj (.mk (op X)) ⥤ F'.obj (.mk (op X)) :=
  (η.app (.mk (op X))).toFunctor

/-- The comparison `η (φ^* x) ≅ φ^* (η x)`. -/
abbrev pullObjIso {X Y : Over S} (φ : X ⟶ Y) (y : F.obj (.mk (op Y))) :
    (appFunctor η X).obj ((pull F φ).obj y) ≅ (pull F' φ).obj ((appFunctor η Y).obj y) :=
  StrongTrans.naturalityObjIso η φ.op.toLoc y

/-- The comparison `pullObjIso` along a composite, in terms of the comparisons `pullComp`. -/
@[reassoc]
lemma pullObjIso_hom_comp_pullComp_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : F.obj (.mk (op Z))) :
    (pullObjIso η χ z).hom ≫ (pullComp F' φ ψ χ h ((appFunctor η Z).obj z)).hom =
      (appFunctor η X).map (pullComp F φ ψ χ h z).hom ≫ (pullObjIso η φ ((pull F ψ).obj z)).hom ≫
        (pull F' φ).map (pullObjIso η ψ z).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, pullComp_hom, pullComp_inv]
  exact StrongTrans.naturalityObjIso_hom_comp' η ψ.op.toLoc φ.op.toLoc χ.op.toLoc
    (by subst h; rfl) z

/-- The comparison `pullObjIso` along a morphism equal to an identity, in terms of the comparisons
`pullId`. -/
@[reassoc]
lemma pullObjIso_hom_comp_pullId_hom {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X)
    (x : F.obj (.mk (op X))) :
    (pullObjIso η e x).hom ≫ (pullId F' e h ((appFunctor η X).obj x)).hom =
      (appFunctor η X).map (pullId F e h x).hom := by
  rw [pullId_hom, pullId_hom, StrongTrans.naturalityObjIso_hom]
  exact StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app η e.op.toLoc (by subst h; rfl) x

/-- The comparison `pullObjIso` along a morphism equal to an identity, in terms of the inverses of
the comparisons `pullId`. -/
@[reassoc]
lemma map_pullId_inv_comp_pullObjIso_hom {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X)
    (x : F.obj (.mk (op X))) :
    (appFunctor η X).map (pullId F e h x).inv ≫ (pullObjIso η e x).hom =
      (pullId F' e h ((appFunctor η X).obj x)).inv := by
  rw [← cancel_mono (pullId F' e h _).hom, Category.assoc, pullObjIso_hom_comp_pullId_hom,
    ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id, Functor.map_id]

/-- The comparison `pullObjIso` along a composite, in terms of the inverses of the comparisons
`pullComp`. -/
@[reassoc]
lemma map_pullComp_inv_comp_pullObjIso_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : F.obj (.mk (op Z))) :
    (appFunctor η X).map (pullComp F φ ψ χ h z).inv ≫ (pullObjIso η χ z).hom =
      (pullObjIso η φ ((pull F ψ).obj z)).hom ≫ (pull F' φ).map (pullObjIso η ψ z).hom ≫
        (pullComp F' φ ψ χ h ((appFunctor η Z).obj z)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, pullObjIso_hom_comp_pullComp_hom,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

/-- The functor induced by `η` on the fibres over `T`: it sends `(a, x)` to `(a, η x)`. -/
@[expose, simps]
def mapFiber (T : C) : Obj F T ⥤ Obj F' T where
  obj X := ⟨X.base, (appFunctor η _).obj X.fiber⟩
  map {X Y} f := ⟨Hom.base_eq (X := X) (Y := Y) f, (appFunctor η _).map (Hom.fiber f) ≫
    (pullObjIso η (vert (Hom.base_eq (X := X) (Y := Y) f)) Y.fiber).hom⟩
  map_id X := by
    ext
    rw [id_fiber]
    -- The base and the fibre of `(a, η x)` are `a` and `η x` by definition. They occur in the types
    -- of the morphisms, so they cannot be rewritten.
    exact map_pullId_inv_comp_pullObjIso_hom η _ _ _
  map_comp {X Y Z} f g := by
    ext
    simp only [comp_fiber, Functor.map_comp, Category.assoc, map_pullComp_inv_comp_pullObjIso_hom,
      StrongTrans.naturalityObjIso_hom_naturality_assoc]

/-- The naturality of the isomorphisms of `mapFiberNatIso`, in the fibres of `F'`. -/
private lemma pullObjIso_hom_naturality_aux {T T' : C} (g : T' ⟶ T) {a b : T ⟶ S} (h : a = b)
    {x : F.obj (.mk (op (Over.mk a)))} {y : F.obj (.mk (op (Over.mk b)))}
    (f : x ⟶ (pull F (vert h)).obj y) (χ : Over.mk (g ≫ a) ⟶ Over.mk b)
    (h₁ : lift g a ≫ vert h = χ) (h₂ : vert (congrArg (g ≫ ·) h) ≫ lift g b = χ) :
    ((appFunctor η _).map ((pull F (lift g a)).map f ≫
          (pullComp F (lift g a) (vert h) χ h₁ y).inv ≫
            (pullComp F (vert (congrArg (g ≫ ·) h)) (lift g b) χ h₂ y).hom) ≫
        (pullObjIso η (vert (congrArg (g ≫ ·) h)) ((pull F (lift g b)).obj y)).hom) ≫
          (pull F' (vert (congrArg (g ≫ ·) h))).map (pullObjIso η (lift g b) y).hom =
      (pullObjIso η (lift g a) x).hom ≫
        (pull F' (lift g a)).map ((appFunctor η _).map f ≫ (pullObjIso η (vert h) y).hom) ≫
          (pullComp F' (lift g a) (vert h) χ h₁ ((appFunctor η _).obj y)).inv ≫
            (pullComp F' (vert (congrArg (g ≫ ·) h)) (lift g b) χ h₂
              ((appFunctor η _).obj y)).hom := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← pullObjIso_hom_comp_pullComp_hom, map_pullComp_inv_comp_pullObjIso_hom_assoc,
    StrongTrans.naturalityObjIso_hom_naturality_assoc]

/-- The composition coherence of `mapStrongTrans`, in the fibres of `F'`. -/
private lemma pullObjIso_hom_comp_aux {W X Y Z : Over S} (φ : W ⟶ X) (ψ : X ⟶ Y) (θ : Y ⟶ Z)
    (φψ : W ⟶ Y) (χ : W ⟶ Z) (h₁ : φ ≫ ψ = φψ) (h₂ : φψ ≫ θ = χ) (z : F.obj (.mk (op Z))) :
    (pullObjIso η χ z).hom ≫ (pullComp F' φψ θ χ h₂ ((appFunctor η Z).obj z)).hom ≫
        (pullComp F' φ ψ φψ h₁ ((pull F' θ).obj ((appFunctor η Z).obj z))).hom =
      ((appFunctor η W).map ((pullComp F φψ θ χ h₂ z).hom ≫
            (pullComp F φ ψ φψ h₁ ((pull F θ).obj z)).hom) ≫
          (pullObjIso η φ ((pull F ψ).obj ((pull F θ).obj z))).hom) ≫
        (pull F' φ).map ((pullObjIso η ψ ((pull F θ).obj z)).hom ≫
          (pull F' ψ).map (pullObjIso η θ z).hom) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← pullObjIso_hom_comp_pullComp_hom_assoc, ← pullComp_hom_naturality,
    pullObjIso_hom_comp_pullComp_hom_assoc]

/-- A square in a fibre of `sigmaOver F` with two sides in the images of the inclusions `ι`
commutes if the corresponding square in the fibre of `F` does. -/
private lemma comp_ι_map_eq_ι_map_comp {T : C} {a b : T ⟶ S} {x x' : F.obj (.mk (op (Over.mk a)))}
    {y y' : F.obj (.mk (op (Over.mk b)))} (φ : (ι F a).obj x ⟶ (ι F b).obj y)
    (ψ : (ι F a).obj x' ⟶ (ι F b).obj y') (n : x ⟶ x') (m : y ⟶ y')
    (h : Hom.fiber φ ≫ (pull F (vert (Hom.base_eq φ))).map m = n ≫ Hom.fiber ψ) :
    φ ≫ (ι F b).map m = (ι F a).map n ≫ ψ :=
  hom_ext ((comp_ι_map_fiber m φ).trans (h.trans (ι_map_comp_fiber n ψ).symm))

/-- The naturality isomorphisms of `mapStrongTrans`. -/
def mapFiberNatIso {T T' : C} (g : T' ⟶ T) :
    map F g ⋙ mapFiber η T' ≅ mapFiber η T ⋙ map F' g :=
  NatIso.ofComponents (fun X ↦ (ι F' (g ≫ X.base)).mapIso (pullObjIso η (lift g X.base) X.fiber))
    fun {X Y} f ↦ by
      refine comp_ι_map_eq_ι_map_comp ((mapFiber η T').map ((map F g).map f))
        ((map F' g).map ((mapFiber η T).map f)) (pullObjIso η (lift g X.base) X.fiber).hom
        (pullObjIso η (lift g Y.base) Y.fiber).hom ?_
      rw [mapFiber_map_fiber, map_map_fiber, map_map_fiber, mapFiber_map_fiber]
      -- The remaining projections `((map F' g).obj _).fiber` and `((mapFiber η _).obj _).fiber` are
      -- those of the lemma by definition (`map_obj_fiber`, `mapFiber_obj_fiber`). They occur in the
      -- types of the morphisms, so they cannot be rewritten.
      exact pullObjIso_hom_naturality_aux η g (Hom.base_eq f) (Hom.fiber f) _ _ _

/-- The isomorphism `mapFiberNatIso` is given by the comparisons `pullObjIso`. -/
@[simp]
lemma mapFiberNatIso_hom_app {T T' : C} (g : T' ⟶ T) (X : Obj F T) :
    (mapFiberNatIso η g).hom.app X =
      (ι F' (g ≫ X.base)).map (pullObjIso η (lift g X.base) X.fiber).hom :=
  (rfl)

/-- The inverse of `mapFiberNatIso` is given by the inverses of the comparisons `pullObjIso`. -/
@[simp]
lemma mapFiberNatIso_inv_app {T T' : C} (g : T' ⟶ T) (X : Obj F T) :
    (mapFiberNatIso η g).inv.app X =
      (ι F' (g ≫ X.base)).map (pullObjIso η (lift g X.base) X.fiber).inv :=
  (rfl)

/-- The unit coherence of `mapStrongTrans`. -/
private lemma mapFiberNatIso_id {T : C} (X : Obj F T) :
    (ι F' (𝟙 T ≫ X.base)).map (pullObjIso η (lift (𝟙 T) X.base) X.fiber).hom ≫
        (mapId F' T).hom.app ((mapFiber η T).obj X) =
      (mapFiber η T).map ((mapId F T).hom.app X) := by
  refine hom_ext ((ι_map_comp_fiber (pullObjIso η (lift (𝟙 T) X.base) X.fiber).hom
    ((mapId F' T).hom.app ((mapFiber η T).obj X))).trans ?_)
  rw [mapId_hom_app_fiber, mapFiber_map_fiber, mapId_hom_app_fiber, Functor.map_id]
  -- The objects of the identities are projections of `(mapFiber η T).obj X` and
  -- `(map F (𝟙 T)).obj X`, which occur in the types of the morphisms, so `rw` does not find the
  -- identities.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The composition coherence of `mapStrongTrans`. -/
private lemma mapFiberNatIso_comp {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (fg : T'' ⟶ T)
    (h : g ≫ f = fg) (X : Obj F T) :
    (ι F' (fg ≫ X.base)).map (pullObjIso η (lift fg X.base) X.fiber).hom ≫
        (mapComp F' f g fg h).hom.app ((mapFiber η T).obj X) =
      (mapFiber η T'').map ((mapComp F f g fg h).hom.app X) ≫
        (ι F' (g ≫ f ≫ X.base)).map
          (pullObjIso η (lift g (f ≫ X.base)) ((pull F (lift f X.base)).obj X.fiber)).hom ≫
          (map F' g).map ((ι F' (f ≫ X.base)).map (pullObjIso η (lift f X.base) X.fiber).hom) := by
  let n₀ := (pullObjIso η (lift fg X.base) X.fiber).hom
  let n₁ := (pullObjIso η (lift g (f ≫ X.base)) ((pull F (lift f X.base)).obj X.fiber)).hom
  let n₂ := (pull F' (lift g (f ≫ X.base))).map (pullObjIso η (lift f X.base) X.fiber).hom
  let m := (mapFiber η T'').map ((mapComp F f g fg h).hom.app X)
  -- After `m`, the right-hand side is the image under `ι` of a single morphism `n₁ ≫ n₂` of `F'`.
  have hn : (ι F' (g ≫ f ≫ X.base)).map n₁ ≫
      (map F' g).map ((ι F' (f ≫ X.base)).map (pullObjIso η (lift f X.base) X.fiber).hom) =
        (ι F' (g ≫ f ≫ X.base)).map (n₁ ≫ n₂) :=
    (congrArg ((ι F' (g ≫ f ≫ X.base)).map n₁ ≫ ·)
      (map_map_ι_map g (pullObjIso η (lift f X.base) X.fiber).hom)).trans
        ((ι F' (g ≫ f ≫ X.base)).map_comp n₁ n₂).symm
  refine Eq.trans ?_ (congrArg (m ≫ ·) hn).symm
  let v : Over.mk (fg ≫ X.base) ⟶ Over.mk (g ≫ f ≫ X.base) := vert (by simp [← h])
  have hm : Hom.fiber m = (appFunctor η (Over.mk (fg ≫ X.base))).map
      ((pullComp F (v ≫ lift g (f ≫ X.base)) (lift f X.base) (lift fg X.base)
          (by ext; simp [v, ← h]) X.fiber).hom ≫
        (pullComp F v (lift g (f ≫ X.base)) (v ≫ lift g (f ≫ X.base)) rfl
          ((pull F (lift f X.base)).obj X.fiber)).hom) ≫
      (pullObjIso η v ((pull F (lift g (f ≫ X.base))).obj
        ((pull F (lift f X.base)).obj X.fiber))).hom := by
    refine (mapFiber_map_fiber η T'' _).trans ?_
    rw [mapComp_hom_app_fiber]
    -- What remains is to project `(map F g).obj ((map F f).obj X)` and `v` to their components.
    -- These occur in the types of the morphisms, so `map_obj_base` and `map_obj_fiber` cannot be
    -- rewritten.
    rfl
  -- It remains to compare the components in the fibres of `F'`. The types of the steps agree only
  -- by definition, so they are composed by `Eq.trans` and not in a `calc` block.
  refine hom_ext ?_
  -- Evaluate the left-hand side: a composite with an image under `ι`, and `mapComp`.
  refine (ι_map_comp_fiber n₀ ((mapComp F' f g fg h).hom.app ((mapFiber η T).obj X))).trans ?_
  refine (congrArg (n₀ ≫ ·) (mapComp_hom_app_fiber f g fg h ((mapFiber η T).obj X))).trans ?_
  -- Apply the coherence in the fibres of `F'`; the component of `m` appears on the right-hand side.
  refine (pullObjIso_hom_comp_aux η v (lift g (f ≫ X.base)) (lift f X.base) _ _ rfl _
    X.fiber).trans ?_
  refine (congrArg (· ≫ (pull F' v).map (n₁ ≫ n₂)) hm.symm).trans ?_
  -- This is the component of the composite of `m` with the image of `n₁ ≫ n₂` under `ι`.
  exact (comp_ι_map_fiber (n₁ ≫ n₂) m).symm

/-- **Functoriality of the extension from a slice.** The strong transformation
`sigmaOver F ⟶ sigmaOver F'` induced by a strong transformation `η : F ⟶ F'`: it sends `(a, x)` to
`(a, η x)`. -/
@[expose]
def mapStrongTrans : sigmaOver F ⟶ sigmaOver F' :=
  -- The fibres, pullback functors and coherence isomorphisms of `sigmaOver F` are `Obj F`, `map F`,
  -- `mapId F` and `mapComp F` by definition. They occur in the types of the coherences, so the
  -- lemmas are elaborated on their own by `by exact` and then compared with the goals.
  StrongTrans.ofComponents (fun T ↦ mapFiber η T.as.unop) (fun g ↦ mapFiberNatIso η g.as.unop)
    (fun _ X ↦ by exact mapFiberNatIso_id η X)
    (fun f g X ↦ by exact mapFiberNatIso_comp η f.as.unop g.as.unop (f ≫ g).as.unop rfl X)

/-- The components of `mapStrongTrans η` are the functors `mapFiber η`. -/
@[simp]
lemma mapStrongTrans_app_toFunctor (T : LocallyDiscrete Cᵒᵖ) :
    ((mapStrongTrans η).app T).toFunctor = mapFiber η T.as.unop :=
  rfl

/-- The naturality isomorphisms of `mapStrongTrans η` are the isomorphisms `mapFiberNatIso η`. -/
@[simp]
lemma mapStrongTrans_naturality_hom_toNatTrans_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (X : Obj F T.as.unop) :
    ((mapStrongTrans η).naturality g).hom.toNatTrans.app X =
      (mapFiberNatIso η g.as.unop).hom.app X :=
  (rfl)

/-- The inverses of the naturality isomorphisms of `mapStrongTrans η` are the inverses of the
isomorphisms `mapFiberNatIso η`. -/
@[simp]
lemma mapStrongTrans_naturality_inv_toNatTrans_app {T T' : LocallyDiscrete Cᵒᵖ} (g : T ⟶ T')
    (X : Obj F T.as.unop) :
    ((mapStrongTrans η).naturality g).inv.toNatTrans.app X =
      (mapFiberNatIso η g.as.unop).inv.app X :=
  (rfl)

section Functoriality

/-! The functors on fibres of `𝟙 F` and `η ≫ θ` agree with the identity and with the composite of
the functors of `η` and `θ` only by definition, as do the objects in the types of the morphisms
below. So the identities and associativities of composites in this section are given as terms, where
`rw` would not find them. -/

variable {F'' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}} (θ : F' ⟶ F'')

/-- Isomorphisms on the fibres of `F'` which are compatible with two strong transformations from
`sigmaOver F` to `sigmaOver F'` form an invertible modification. -/
private def isoOfFiber {ω₁ ω₂ : sigmaOver F ⟶ sigmaOver F'}
    (α : ∀ T : C, (ω₁.app (.mk (op T))).toFunctor ≅ (ω₂.app (.mk (op T))).toFunctor)
    (h : ∀ {T T' : C} (g : T' ⟶ T) (X : Obj F T),
      (α T').hom.app ((map F g).obj X) ≫ (ω₂.naturality g.op.toLoc).hom.toNatTrans.app X =
        (ω₁.naturality g.op.toLoc).hom.toNatTrans.app X ≫ (map F' g).map ((α T).hom.app X)) :
    ω₁ ≅ ω₂ :=
  StrongTrans.isoMk (fun T ↦ Cat.Hom.isoMk (α T.as.unop)) fun g ↦ by
    ext X
    exact h g.as.unop X

/-- The comparison `pullObjIso` of an identity transformation is the identity. -/
lemma pullObjIso_id_hom {X Y : Over S} (φ : X ⟶ Y) (y : F.obj (.mk (op Y))) :
    (pullObjIso (𝟙 F) φ y).hom = 𝟙 ((pull F φ).obj y) :=
  (StrongTrans.naturalityObjIso_hom _ _ _).trans (StrongTrans.id_naturality_hom_app _ y)

/-- The comparison `pullObjIso` of a composite of strong transformations. -/
lemma pullObjIso_comp_hom {X Y : Over S} (φ : X ⟶ Y) (y : F.obj (.mk (op Y))) :
    (pullObjIso (η ≫ θ) φ y).hom = (appFunctor θ X).map (pullObjIso η φ y).hom ≫
      (pullObjIso θ φ ((appFunctor η Y).obj y)).hom := by
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom,
    StrongTrans.naturalityObjIso_hom]
  exact StrongTrans.comp_naturality_hom_app η θ φ.op.toLoc y

/-- The functor `mapFiber η T` sends the image under `ι` of a morphism of `F` to the image under `ι`
of its image under `η`. -/
@[simp]
lemma mapFiber_map_ι_map {T : C} {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))} (m : x ⟶ y) :
    (mapFiber η T).map ((ι F a).map m) = (ι F' a).map ((appFunctor η _).map m) := by
  have key : (appFunctor η _).map (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫
      (pullObjIso η (vert rfl) y).hom =
        (appFunctor η _).map m ≫ (pullId F' (vert rfl) (vert_rfl a) _).inv := by
    rw [Functor.map_comp, Category.assoc, map_pullId_inv_comp_pullObjIso_hom]
  refine hom_ext ?_
  rw [mapFiber_map_fiber, ι_map_fiber, ι_map_fiber]
  -- The bases and fibres of the objects `(ι _ a).obj _` are those in `key` by definition
  -- (`ι_obj_base`, `ι_obj_fiber`). They occur in the types of the morphisms.
  exact key

variable {η} {η' : F ⟶ F'}

/-- The naturality of the components of `mapStrongTransMap`, in the fibres of `F'`. -/
private lemma map_comp_pullObjIso_hom_comp_map_app (Γ : η ⟶ η') {X Y : Over S} (φ : X ⟶ Y)
    {x : F.obj (.mk (op X))} {y : F.obj (.mk (op Y))} (f : x ⟶ (pull F φ).obj y) :
    ((appFunctor η X).map f ≫ (pullObjIso η φ y).hom) ≫
        (pull F' φ).map ((Γ.as.app (.mk (op Y))).toNatTrans.app y) =
      (Γ.as.app (.mk (op X))).toNatTrans.app x ≫
        (appFunctor η' X).map f ≫ (pullObjIso η' φ y).hom := by
  rw [Category.assoc, ← StrongTrans.app_comp_naturalityObjIso_hom Γ φ.op.toLoc y,
    ← Category.assoc, ← Category.assoc, (Γ.as.app (.mk (op X))).toNatTrans.naturality f]

/-- A modification `Γ : η ⟶ η'` induces a natural transformation between the functors on the fibres
over `T`. -/
private def mapFiberMap (Γ : η ⟶ η') (T : C) : mapFiber η T ⟶ mapFiber η' T where
  app X := (ι F' X.base).map ((Γ.as.app _).toNatTrans.app X.fiber)
  naturality {X Y} f := by
    refine comp_ι_map_eq_ι_map_comp ((mapFiber η T).map f) ((mapFiber η' T).map f)
      ((Γ.as.app _).toNatTrans.app X.fiber) ((Γ.as.app _).toNatTrans.app Y.fiber) ?_
    rw [mapFiber_map_fiber, mapFiber_map_fiber]
    -- `((mapFiber _ T).obj _).fiber` is the value of the functor on the fibre by definition
    -- (`mapFiber_obj_fiber`). It occurs in the types of the morphisms.
    exact map_comp_pullObjIso_hom_comp_map_app Γ _ (Hom.fiber f)

/-- The compatibility of `mapFiberMap` with pullback. -/
private lemma mapFiberMap_naturality (Γ : η ⟶ η') {T T' : C} (g : T' ⟶ T) (X : Obj F T) :
    (mapFiberMap Γ T').app ((map F g).obj X) ≫ (mapFiberNatIso η' g).hom.app X =
      (mapFiberNatIso η g).hom.app X ≫ (map F' g).map ((mapFiberMap Γ T).app X) := by
  -- All morphisms are images under `ι F' (g ≫ X.base)`, where the claim is the naturality of `Γ`.
  refine ((ι F' (g ≫ X.base)).map_comp
    ((Γ.as.app _).toNatTrans.app ((pull F (lift g X.base)).obj X.fiber))
    (pullObjIso η' (lift g X.base) X.fiber).hom).symm.trans (Eq.trans ?_
      (congrArg ((ι F' (g ≫ X.base)).map (pullObjIso η (lift g X.base) X.fiber).hom ≫ ·)
        (map_map_ι_map g ((Γ.as.app _).toNatTrans.app X.fiber))).symm)
  exact (congrArg (ι F' (g ≫ X.base)).map (StrongTrans.app_comp_naturalityObjIso_hom Γ
    (lift g X.base).op.toLoc X.fiber)).trans ((ι F' (g ≫ X.base)).map_comp _ _)

/-- A modification `Γ : η ⟶ η'` induces a modification between the extensions of `η` and `η'`, which
is `Γ` on the objects of `F`. -/
def mapStrongTransMap (Γ : η ⟶ η') : mapStrongTrans η ⟶ mapStrongTrans η' where
  as :=
    { app T := (mapFiberMap Γ T.as.unop).toCatHom₂
      naturality g := by
        ext X
        exact mapFiberMap_naturality Γ g.as.unop X }

@[simp]
lemma mapStrongTransMap_as_app (Γ : η ⟶ η') (T : LocallyDiscrete Cᵒᵖ) (X : Obj F T.as.unop) :
    ((mapStrongTransMap Γ).as.app T).toNatTrans.app X =
      (ι F' X.base).map ((Γ.as.app _).toNatTrans.app X.fiber) :=
  (rfl)

variable (F F') in
/-- The extension from a slice as a functor from strong transformations `F ⟶ F'` and their
modifications to strong transformations `sigmaOver F ⟶ sigmaOver F'` and their modifications. -/
@[expose, simps]
def mapStrongTransFunctor : (F ⟶ F') ⥤ (sigmaOver F ⟶ sigmaOver F') where
  obj η := mapStrongTrans η
  map Γ := mapStrongTransMap Γ
  map_id η := by
    ext T X
    exact (mapStrongTransMap_as_app (𝟙 η) T X).trans ((ι F' X.base).map_id _)
  map_comp Γ Δ := by
    ext T X
    exact (mapStrongTransMap_as_app (Γ ≫ Δ) T X).trans ((ι F' X.base).map_comp _ _)

/-- The functor on fibres of an identity transformation is the identity on morphisms. -/
lemma mapFiber_id_map {T : C} {X Y : Obj F T} (f : X ⟶ Y) : (mapFiber (𝟙 F) T).map f = f := by
  ext
  rw [mapFiber_map_fiber, pullObjIso_id_hom]
  exact Category.comp_id _

/-- The functor on fibres of a composite is the composite on morphisms. -/
lemma mapFiber_comp_map {T : C} {X Y : Obj F T} (f : X ⟶ Y) :
    (mapFiber (η ≫ θ) T).map f = (mapFiber θ T).map ((mapFiber η T).map f) :=
  hom_ext <| by
    refine (congrArg ((appFunctor (η ≫ θ) _).map (Hom.fiber f) ≫ ·)
      (pullObjIso_comp_hom η θ (vert (Hom.base_eq f)) Y.fiber)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pullObjIso θ _ _).hom) ?_)
    exact ((appFunctor θ _).map_comp _ _).symm

variable (F) in
/-- The extension of an identity is isomorphic to the identity. -/
def mapStrongTransId : mapStrongTrans (𝟙 F) ≅ 𝟙 (sigmaOver F) :=
  isoOfFiber (fun T ↦ NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦
      (Category.comp_id _).trans ((mapFiber_id_map f).trans (Category.id_comp f).symm))
    fun g X ↦ by
      have h : (ι F (g ≫ X.base)).map (pullObjIso (𝟙 F) (lift g X.base) X.fiber).hom =
          𝟙 ((map F g).obj X) :=
        (congrArg _ (pullObjIso_id_hom _ X.fiber)).trans ((ι F (g ≫ X.base)).map_id _)
      -- The components on the fibres are identities, so only the naturality cells are compared.
      exact Functor.map_id_comp_eq_comp_map_id (𝟭 _) (map F g)
        ((StrongTrans.id_naturality_hom_app (F := sigmaOver F) g.op.toLoc X).trans h.symm)

variable (F) in
@[simp]
lemma mapStrongTransId_hom_as_app (T : LocallyDiscrete Cᵒᵖ) (X : Obj F T.as.unop) :
    ((mapStrongTransId F).hom.as.app T).toNatTrans.app X = 𝟙 X :=
  (rfl)

variable (F) in
@[simp]
lemma mapStrongTransId_inv_as_app (T : LocallyDiscrete Cᵒᵖ) (X : Obj F T.as.unop) :
    ((mapStrongTransId F).inv.as.app T).toNatTrans.app X = 𝟙 X :=
  (rfl)

variable (η) in
/-- The extension of a composite is isomorphic to the composite of the extensions. -/
def mapStrongTransComp : mapStrongTrans (η ≫ θ) ≅ mapStrongTrans η ≫ mapStrongTrans θ :=
  isoOfFiber (fun T ↦ NatIso.ofComponents
      (fun X ↦ Iso.refl ((mapFiber θ T).obj ((mapFiber η T).obj X))) fun f ↦
        (Category.comp_id _).trans ((mapFiber_comp_map θ f).trans (Category.id_comp _).symm))
    fun g X ↦ by
      have h : (ι F'' (g ≫ X.base)).map (pullObjIso (η ≫ θ) (lift g X.base) X.fiber).hom =
          (mapFiber θ _).map ((ι F' (g ≫ X.base)).map (pullObjIso η (lift g X.base) X.fiber).hom) ≫
            (ι F'' (g ≫ X.base)).map (pullObjIso θ (lift g X.base) _).hom := by
        refine (congrArg _ (pullObjIso_comp_hom η θ (lift g X.base) X.fiber)).trans ?_
        exact ((ι F'' (g ≫ X.base)).map_comp _ _).trans
          (congrArg (· ≫ _) (mapFiber_map_ι_map θ _).symm)
      -- The components on the fibres are identities, so only the naturality cells are compared.
      exact Functor.map_id_comp_eq_comp_map_id (𝟭 _) (map F'' g)
        ((StrongTrans.comp_naturality_hom_app (mapStrongTrans η) (mapStrongTrans θ)
          g.op.toLoc X).trans h.symm)

variable (η) in
@[simp]
lemma mapStrongTransComp_hom_as_app (T : LocallyDiscrete Cᵒᵖ) (X : Obj F T.as.unop) :
    ((mapStrongTransComp η θ).hom.as.app T).toNatTrans.app X =
      𝟙 ((mapFiber θ T.as.unop).obj ((mapFiber η T.as.unop).obj X)) :=
  (rfl)

variable (η) in
@[simp]
lemma mapStrongTransComp_inv_as_app (T : LocallyDiscrete Cᵒᵖ) (X : Obj F T.as.unop) :
    ((mapStrongTransComp η θ).inv.as.app T).toNatTrans.app X =
      𝟙 ((mapFiber θ T.as.unop).obj ((mapFiber η T.as.unop).obj X)) :=
  (rfl)

end Functoriality

/-- If `η` is fully faithful on the fibres over all morphisms `T ⟶ S`, then the functor induced on
the fibres over `T` is fully faithful. -/
def fullyFaithfulMapFiber {T : C} (hη : ∀ a : T ⟶ S, (appFunctor η (Over.mk a)).FullyFaithful) :
    (mapFiber η T).FullyFaithful where
  preimage {X Y} f := ⟨Hom.base_eq (X := (mapFiber η T).obj X) (Y := (mapFiber η T).obj Y) f,
    (hη X.base).preimage (Hom.fiber f ≫ (pullObjIso η (vert (Hom.base_eq f)) Y.fiber).inv)⟩
  map_preimage {X Y} f := by
    refine hom_ext ?_
    rw [mapFiber_map_fiber, Functor.FullyFaithful.map_preimage]
    -- The bases and fibres of `(mapFiber η T).obj _` agree by definition with those in `pullObjIso`
    -- (`mapFiber_obj_base`, `mapFiber_obj_fiber`). They occur in the types of the morphisms, so the
    -- cancellation is given as a term.
    exact (Category.assoc _ _ _).trans
      ((congrArg (Hom.fiber f ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  preimage_map {X Y} f := by
    refine hom_ext ((hη X.base).map_injective (((hη X.base).map_preimage _).trans ?_))
    rw [mapFiber_map_fiber]
    -- As for `map_preimage`, the cancellation is given as a term.
    exact (Category.assoc _ _ _).trans
      ((congrArg ((appFunctor η _).map (Hom.fiber f) ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _))

/-- If `η` is an equivalence on the fibres over all morphisms `T ⟶ S`, then `mapFiber η T` is an
equivalence. -/
instance isEquivalence_mapFiber (T : C)
    [∀ a : T ⟶ S, (appFunctor η (Over.mk a)).IsEquivalence] : (mapFiber η T).IsEquivalence :=
  have h := fullyFaithfulMapFiber η (T := T) fun _ ↦ .ofFullyFaithful _
  { faithful := h.faithful
    full := h.full
    -- By definition, `(mapFiber η T).obj ⟨a, x⟩` is `(ι F' a).obj (η x)` and `Y` is
    -- `(ι F' Y.base).obj Y.fiber` (`mapFiber_obj_base`, `mapFiber_obj_fiber`, `ι_obj_base`,
    -- `ι_obj_fiber`).
    essSurj := ⟨fun Y ↦ ⟨⟨Y.base, (appFunctor η (Over.mk Y.base)).objPreimage Y.fiber⟩,
      ⟨(ι F' Y.base).mapIso ((appFunctor η (Over.mk Y.base)).objObjPreimageIso Y.fiber)⟩⟩⟩ }

/-- If `η` is an equivalence on the fibres over all morphisms `T ⟶ S`, then `mapStrongTrans η` is an
equivalence on the fibre over `T`. -/
instance isEquivalence_mapStrongTrans_app (T : LocallyDiscrete Cᵒᵖ)
    [∀ a : T.as.unop ⟶ S, (appFunctor η (Over.mk a)).IsEquivalence] :
    ((mapStrongTrans η).app T).toFunctor.IsEquivalence := by
  rw [mapStrongTrans_app_toFunctor]
  exact isEquivalence_mapFiber η T.as.unop

end CategoryTheory.Pseudofunctor.sigmaOver
