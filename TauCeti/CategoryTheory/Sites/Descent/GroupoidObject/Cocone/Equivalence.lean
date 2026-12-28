/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone

/-!
# Strong transformations from a groupoid object are cocones

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`. The
pseudofunctor `U ↦ (X(U), R(U))` is the bicategorical colimit of the groupoid diagram `G` among
pseudofunctors: for every pseudofunctor `H`, restriction along `X ⟶ (X, R)` is an equivalence from
the category of strong transformations to `H` to the category of cocones under `G` with values in
`H`. The invertible modification `h ∘ s ≅ h ∘ t` of a cocone is required to be compatible with the
composition of arrows, so this is not the universal property of the parallel pair `s t : R ⟶ X`
alone.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Cocone.Hom`: morphisms of cocones, the modifications
  compatible with the two invertible modifications.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.ofStrongTransFunctor G H`: the functor from strong
  transformations to cocones, an equivalence of categories by `isEquivalence_ofStrongTransFunctor`.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.ofObjectsCompToStrongTransIso`: the strong
  transformation of a cocone `(h, β)` restricts to `h`.

## References

* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}

namespace Cocone

/-- A morphism of cocones `(h, β) ⟶ (h', β')`: a modification `m : h ⟶ h'` with
`β r ≫ m (t r) = m (s r) ≫ β' r` for every arrow `r`. -/
@[ext]
structure Hom (c c' : Cocone.{w'} G H) where
  /-- The underlying modification. -/
  hom : c.hom ⟶ c'.hom
  /-- The modification is compatible with the invertible modifications of the cocones. -/
  comm {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as) :
    cellApp c.iso.hom r ≫ modApp hom (G.t.app a.as r) =
      modApp hom (G.s.app a.as r) ≫ cellApp c'.iso.hom r

attribute [reassoc] Hom.comm

@[simps]
instance : Category (Cocone.{w'} G H) where
  Hom := Hom
  id c := { hom := 𝟙 _, comm _ := (Category.comp_id _).trans (Category.id_comp _).symm }
  comp {c c' c''} f g :=
    { hom := f.hom ≫ g.hom
      comm r := by
        refine (f.comm_assoc r _).trans ?_
        exact (congrArg (_ ≫ ·) (g.comm r)).trans (Category.assoc _ _ _).symm }

variable {c c' : Cocone.{w'} G H}

/-- Morphisms of cocones are equal if their underlying modifications are. -/
@[ext]
lemma hom_ext {f g : c ⟶ c'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Compatibility of a modification with the images of an arrow `r`, regarded as an arrow between
given sections, is compatibility with the components at `r`. -/
lemma arrowApp_comp_modApp_iff (M : c.hom ⟶ c'.hom) {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as)
    {x y : G.X.obj a.as} (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) :
    arrowApp c.iso.hom r hs ht ≫ modApp M y = modApp M x ≫ arrowApp c'.iso.hom r hs ht ↔
      cellApp c.iso.hom r ≫ modApp M (G.t.app a.as r) =
        modApp M (G.s.app a.as r) ≫ cellApp c'.iso.hom r := by
  subst hs ht
  rw [arrowApp_rfl, arrowApp_rfl]

/-- Morphisms of cocones are compatible with the images of arrows. -/
lemma arrowApp_comp_modApp (m : c ⟶ c') {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as)
    {x y : G.X.obj a.as} (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) :
    arrowApp c.iso.hom r hs ht ≫ modApp m.hom y =
      modApp m.hom x ≫ arrowApp c'.iso.hom r hs ht :=
  (arrowApp_comp_modApp_iff m.hom r hs ht).2 (m.comm r)

/-- Build an isomorphism of cocones from an invertible modification whose components are compatible
with the invertible modifications of the cocones. -/
@[expose, simps]
def isoMk (e : c.hom ≅ c'.hom) (comm : ∀ {a : LocallyDiscrete Cᵒᵖ} (r : G.R.obj a.as),
    cellApp c.iso.hom r ≫ modApp e.hom (G.t.app a.as r) =
      modApp e.hom (G.s.app a.as r) ≫ cellApp c'.iso.hom r) : c ≅ c' where
  hom := { hom := e.hom, comm := comm }
  inv :=
    { hom := e.inv
      comm {a} r := by
        -- The components of `e.hom` and `e.inv` at a section are inverse, as components of the
        -- natural isomorphism `isoApp e a`.
        have hom_inv (x : G.X.obj a.as) : modApp e.hom x ≫ modApp e.inv x = 𝟙 _ := by
          simpa using (Cat.Hom.toNatIso (isoApp e a)).hom_inv_id_app
            ((ofPresheaf.objEquiv a.as).symm x)
        have inv_hom (x : G.X.obj a.as) {Z} (k : objApp c'.hom x ⟶ Z) :
            modApp e.inv x ≫ modApp e.hom x ≫ k = k := by
          simpa using (Cat.Hom.toNatIso (isoApp e a)).inv_hom_id_app_assoc
            ((ofPresheaf.objEquiv a.as).symm x) k
        -- Compose `comm r` with the inverse components on both sides.
        have h := congrArg (modApp e.inv (G.s.app a.as r) ≫ · ≫ modApp e.inv (G.t.app a.as r))
          (comm r)
        simp only [Category.assoc, hom_inv, Category.comp_id, inv_hom] at h
        exact h.symm }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

section ofStrongTrans

variable {ψ ψ' : toPseudofunctor.{w'} G ⟶ H}

variable (G H) in
/-- The functor sending a strong transformation from the pseudofunctor of `G` to its cocone. -/
@[expose, simps]
def ofStrongTransFunctor : (toPseudofunctor.{w'} G ⟶ H) ⥤ Cocone.{w'} G H where
  obj ψ := ofStrongTrans ψ
  map {ψ ψ'} m :=
    { hom := ofObjects G ◁ m
      comm {a} r := by
        refine (congrArg (· ≫ _) (cellApp_whiskerArrowIso_hom ψ r)).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (cellApp_whiskerArrowIso_hom ψ' r).symm)
        exact (m.as.app a).toNatTrans.naturality (arrowObjIso r).hom }
  map_id ψ := hom_ext (Bicategory.whiskerLeft_id (ofObjects G) ψ)
  map_comp f g := hom_ext (Bicategory.whiskerLeft_comp (ofObjects G) f g)

/-- The transformation between fibre functors attached to a morphism of cocones. -/
def homNatTrans (m : ofStrongTrans ψ ⟶ ofStrongTrans ψ') (a : LocallyDiscrete Cᵒᵖ) :
    (ψ.app a).toFunctor ⟶ (ψ'.app a).toFunctor where
  app x := modApp m.hom x.as
  naturality {x y} φ := by
    refine (congrArg (· ≫ _) (arrowApp_whiskerArrowIso_hom ψ φ)).symm.trans ?_
    exact (arrowApp_comp_modApp m φ.arr φ.s_arr φ.t_arr).trans
      (congrArg (_ ≫ ·) (arrowApp_whiskerArrowIso_hom ψ' φ))

/-- The components of `homNatTrans` are compatible with restriction. -/
lemma homNatTrans_app_comp_naturalityObjIso_hom (m : ofStrongTrans ψ ⟶ ofStrongTrans ψ')
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : (toPseudofunctor.{w'} G).obj a) :
    (homNatTrans m b).app (((toPseudofunctor.{w'} G).map f).toFunctor.obj x) ≫
        (ψ'.naturalityObjIso f x).hom =
      (ψ.naturalityObjIso f x).hom ≫
        (H.map f).toFunctor.map ((homNatTrans m a).app x) := by
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom]
  have aux {D : Type _} [Category D] {x₁ x₂ x₃ x₄ x₅ x₆ : D} {A : x₁ ⟶ x₂} (_ : IsIso A)
      {n₂ : x₂ ⟶ x₃} {n₁ : x₁ ⟶ x₄} {A' : x₄ ⟶ x₃} {N' : x₃ ⟶ x₅} {N : x₂ ⟶ x₆} {M : x₆ ⟶ x₅}
      (h : A ≫ n₂ = n₁ ≫ A') (h' : n₁ ≫ A' ≫ N' = (A ≫ N) ≫ M) : n₂ ≫ N' = N ≫ M := by
    rw [← cancel_epi A, reassoc_of% h, h', Category.assoc]
  let ι := (Cat.Hom.toNatIso ((ofObjects G).naturality f)).app
    ((ofPresheaf.objEquiv a.as).symm x.as)
  have hm := StrongTrans.app_comp_naturalityObjIso_hom m.hom f
    ((ofPresheaf.objEquiv a.as).symm x.as)
  rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom] at hm
  have e (θ : toPseudofunctor.{w'} G ⟶ H) :
      ((ofObjects G ≫ θ).naturality f).hom.toNatTrans.app ((ofPresheaf.objEquiv a.as).symm x.as) =
        (θ.app b).toFunctor.map ι.hom ≫ (θ.naturality f).hom.toNatTrans.app x :=
    StrongTrans.comp_naturality_hom_app (ofObjects G) θ f _
  exact aux ((ψ.app b).toFunctor.mapIso ι).isIso_hom ((homNatTrans m b).naturality ι.hom)
    ((congrArg (_ ≫ ·) (e ψ')).symm.trans (hm.trans (congrArg (· ≫ _) (e ψ))))

/-- The modification attached to a morphism of cocones. -/
def strongTransHom (m : ofStrongTrans ψ ⟶ ofStrongTrans ψ') : ψ ⟶ ψ' :=
  StrongTrans.homOfNatTrans (homNatTrans m) fun _ _ f x ↦
    homNatTrans_app_comp_naturalityObjIso_hom m f x

variable (G H) in
/-- Modifications between strong transformations from the pseudofunctor of `G` are the morphisms
between their cocones. -/
def fullyFaithfulOfStrongTransFunctor :
    (ofStrongTransFunctor.{w'} G H).FullyFaithful where
  preimage m := strongTransHom m
  map_preimage m := hom_ext <| by
    ext a x
    exact NatTrans.congr_app (StrongTrans.homOfNatTrans_as_app _ _ a) _
  preimage_map m := by
    ext a x
    exact NatTrans.congr_app (StrongTrans.homOfNatTrans_as_app _ _ a) x

end ofStrongTrans

section

variable (c : Cocone.{w'} G H) {a b : LocallyDiscrete Cᵒᵖ}

/-- On the images of morphisms of the discrete pseudofunctor of `X`, a cocone is given by its
underlying strong transformation. -/
lemma map_ofObjectsFunctor_map {x y : (ofPresheaf.{w'} G.X).obj a} (φ : x ⟶ y) :
    c.map ((ofObjectsFunctor G a).map φ) = (c.hom.app a).toFunctor.map φ :=
  (c.map_eq_objAppMap (ofObjectsFunctor_map_arr φ)).trans
    (StrongTrans.map_eq_objAppMap c.hom φ).symm

/-- The restriction of `c.toStrongTrans` to the objects has the naturality isomorphisms of
`c.hom`. -/
lemma ofObjects_comp_toStrongTrans_naturality_hom_app (f : a ⟶ b)
    (x : (ofPresheaf.{w'} G.X).obj a) :
    ((ofObjects G ≫ c.toStrongTrans).naturality f).hom.toNatTrans.app x =
      (c.hom.naturality f).hom.toNatTrans.app x := by
  refine (StrongTrans.comp_naturality_hom_app (ofObjects G) c.toStrongTrans f x).trans ?_
  refine (congrArg₂ (· ≫ ·) (c.map_eq_objAppMap (ofObjects_naturality_hom_app_arr f x))
    (c.toStrongTrans_naturality_hom_app f _)).trans ?_
  refine (objAppMap_trans_assoc _ _ _ _).trans ?_
  exact (congrArg (· ≫ _) (objAppMap_rfl _ _)).trans
    ((Category.id_comp _).trans (objAppIso_hom _ _ _))

/-- The strong transformation of a cocone restricts, on the objects, to the underlying strong
transformation of the cocone. -/
def ofObjectsCompToStrongTransIso : ofObjects G ≫ c.toStrongTrans ≅ c.hom :=
  -- The components are identities. Naturality in the fibres is `map_ofObjectsFunctor_map`, and
  -- compatibility with restriction is `ofObjects_comp_toStrongTrans_naturality_hom_app`, after
  -- the identities are absorbed.
  StrongTrans.isoOfNatIso (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun φ ↦ (Category.comp_id _).trans
      ((c.map_ofObjectsFunctor_map φ).trans (Category.id_comp _).symm))
    fun _ _ f x ↦ by
      rw [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom]
      -- `erw`: the objects of the identities agree with those of the other morphisms only up to
      -- unfolding.
      erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (c.ofObjects_comp_toStrongTrans_naturality_hom_app f x).symm

/-- The components of `ofObjectsCompToStrongTransIso` are identities. -/
@[simp]
lemma ofObjectsCompToStrongTransIso_hom_as_app_toNatTrans_app
    (x : (ofPresheaf.{w'} G.X).obj a) :
    (c.ofObjectsCompToStrongTransIso.hom.as.app a).toNatTrans.app x =
      𝟙 ((c.hom.app a).toFunctor.obj x) :=
  NatTrans.congr_app (StrongTrans.isoOfNatIso_hom_as_app _ _ a) x

/-- The components of the inverse of `ofObjectsCompToStrongTransIso` are identities. -/
@[simp]
lemma ofObjectsCompToStrongTransIso_inv_as_app_toNatTrans_app
    (x : (ofPresheaf.{w'} G.X).obj a) :
    (c.ofObjectsCompToStrongTransIso.inv.as.app a).toNatTrans.app x =
      𝟙 ((c.hom.app a).toFunctor.obj x) :=
  NatTrans.congr_app (StrongTrans.isoOfNatIso_inv_as_app _ _ a) x

/-- The cocone of the strong transformation of a cocone `c` is isomorphic to `c`. -/
def ofStrongTransToStrongTransIso : ofStrongTrans c.toStrongTrans ≅ c :=
  isoMk c.ofObjectsCompToStrongTransIso fun r ↦ by
    -- The value of `c.map` at the arrow `r` is the cell of `c` at `r`. The objects of
    -- `G.Fiber a` are those of `G.toPseudofunctor.obj a` only up to unfolding, so `rw` fails.
    have hr : c.map (arrowObjIso r).hom = cellApp c.iso.hom r :=
      (c.map_def _).trans <|
        (arrowApp_congr _ (arrowObjIso_hom_arr r) _ _).trans (arrowApp_rfl _ r)
    -- The cell of `ofStrongTrans c.toStrongTrans` at `r` is the image of this arrow under
    -- `c.toStrongTrans`, which is given by `c.map`.
    have h : cellApp (Cocone.whiskerArrowIso c.toStrongTrans).hom r = cellApp c.iso.hom r :=
      (cellApp_whiskerArrowIso_hom _ r).trans ((c.toStrongTrans_app_toFunctor_map _).trans hr)
    simp only [ofObjectsCompToStrongTransIso_hom_as_app_toNatTrans_app]
    -- The objects of the two identities are values of `c.hom`, which are those of
    -- `c.toStrongTrans` only by definition, so `rw` does not find the composites.
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

end

/-- **The pseudofunctor of `G` is the bicategorical colimit of the groupoid diagram `G` among
pseudofunctors**: strong transformations from it are the same as cocones under `G`, whose invertible
modification `h ∘ s ≅ h ∘ t` is compatible with the composition of arrows. -/
instance isEquivalence_ofStrongTransFunctor : (ofStrongTransFunctor.{w'} G H).IsEquivalence where
  faithful := (fullyFaithfulOfStrongTransFunctor G H).faithful
  full := (fullyFaithfulOfStrongTransFunctor G H).full
  essSurj := ⟨fun c ↦ ⟨c.toStrongTrans, ⟨c.ofStrongTransToStrongTransIso⟩⟩⟩

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
