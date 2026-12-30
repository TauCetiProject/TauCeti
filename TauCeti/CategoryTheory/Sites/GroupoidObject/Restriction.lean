/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.CategoryTheory.Sites.GroupoidObject

/-!
# Restrictions and local equivalences of groupoid objects

Let `F : (X, R) ⟶ (X', R')` be a morphism of groupoid objects in presheaves of sets on a site.

* `F` exhibits `(X, R)` as the *restriction* of `(X', R')` along `X ⟶ X'` if the square
  ```
  R -----> R'
  |        |
  v        v
  X × X -> X' × X'
  ```
  of sources and targets is cartesian. On sections, this says that an arrow of `R'` between the
  images of `x` and `y` is the image of a unique arrow of `R` from `x` to `y`, that is, that `F` is
  fully faithful on the groupoids of sections.
* `F` is a *local equivalence* if moreover every section of `X'` is, locally, the target of an
  arrow of `R'` whose source is the image of a section of `X`, that is, if the morphism
  `X ×_{X', s} R' ⟶ X'`, `(x, r) ↦ t r`, is locally surjective.

These are the conditions for the morphism of quotient stacks `[X/R] ⟶ [X'/R']` to be fully faithful
and, if `[X/R]` is a stack, to be an equivalence (Stacks, Lemmas 78.25.1 (046S) and 78.25.2 (046T)),
which is proved in `TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.LocalEquivalence`.

Every groupoid object `G = (X, R)` has a restriction along a morphism `g : X' ⟶ X`, with arrows from
`x` to `y` the arrows of `G` from `g x` to `g y` (Stacks, Section 78.17). For the discrete groupoid
object of `B` and a morphism `X ⟶ B` it is the *pair groupoid* `X ×_B X ⇉ X`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Hom.IsRestriction`: the square is cartesian;
  `TauCeti.CategoryTheory.GroupoidObject.Hom.isRestriction_iff` states this on sections.
* `TauCeti.CategoryTheory.GroupoidObject.Hom.IsLocalEquivalence`: local equivalences.
* `TauCeti.CategoryTheory.GroupoidObject.restrict`,
  `TauCeti.CategoryTheory.GroupoidObject.restrictHom`,
  `TauCeti.CategoryTheory.GroupoidObject.isRestriction_restrictHom`: the restriction of a groupoid
  object along a morphism, with its projection to the groupoid object.

## References

* [Stacks Project, Section 78.25](https://stacks.math.columbia.edu/tag/046R)
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory.GroupoidObject.Hom

variable {C : Type u} [Category.{v} C] {G G' G'' : GroupoidObject.{w} C} (F : Hom G G')

/-- A morphism of groupoid objects `(X, R) ⟶ (X', R')` exhibits `(X, R)` as the restriction of
`(X', R')` along `X ⟶ X'` if `R` is the fibre product of `X × X` and `R'` over `X' × X'`. -/
def IsRestriction : Prop :=
  IsPullback F.homR (lift G.s G.t) (lift G'.s G'.t) (F.homX ⊗ₘ F.homX)

/-- The defining cartesian square of a restriction. -/
lemma isRestriction_iff_isPullback :
    F.IsRestriction ↔ IsPullback F.homR (lift G.s G.t) (lift G'.s G'.t) (F.homX ⊗ₘ F.homX) :=
  Iff.rfl

/-- `F` is a restriction if and only if every arrow of `G'` between the images of `x` and `y` is
the image of a unique arrow of `G` from `x` to `y`. -/
lemma isRestriction_iff :
    F.IsRestriction ↔ ∀ ⦃U : Cᵒᵖ⦄ (x y : G.X.obj U) (r' : G'.R.obj U),
      G'.s.app U r' = F.homX.app U x → G'.t.app U r' = F.homX.app U y →
        ∃! r : G.R.obj U, F.homR.app U r = r' ∧ G.s.app U r = x ∧ G.t.app U r = y := by
  rw [isRestriction_iff_isPullback, IsPullback.iff_app]
  refine forall_congr' fun U ↦ ?_
  -- the sections of `X × X` over `U` are the pairs of sections of `X`, by definition
  refine (Limits.Types.isPullback_iff _ _ _ _).trans ⟨fun ⟨_, hinj, hex⟩ x y r' hs ht ↦ ?_,
    fun h ↦ ⟨?_, fun r q ⟨h₁, h₂⟩ ↦ ?_, fun r' (p : G.X.obj U × G.X.obj U) hp ↦ ?_⟩⟩
  · obtain ⟨r, hr, hxy⟩ := hex r' (x, y) (Prod.ext hs ht)
    exact ⟨r, ⟨hr, congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩, fun q ⟨h₀, h₁, h₂⟩ ↦
      hinj q r ⟨h₀.trans hr.symm, (Prod.ext h₁ h₂).trans hxy.symm⟩⟩
  · ext r
    exact Prod.ext (F.s_homR r) (F.t_homR r)
  · exact (h _ _ _ (F.s_homR r) (F.t_homR r)).unique ⟨rfl, rfl, rfl⟩
      ⟨h₁.symm, (congrArg Prod.fst h₂).symm, (congrArg Prod.snd h₂).symm⟩
  · obtain ⟨r, hr, -⟩ := h p.1 p.2 r' (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    exact ⟨r, hr.1, Prod.ext hr.2.1 hr.2.2⟩

/-- The square of `R ⟶ X × X` over `R' ⟶ X' × X'` given by a morphism of groupoid objects
commutes. -/
lemma commSq_homR_homX : CommSq F.homR (lift G.s G.t) (lift G'.s G'.t) (F.homX ⊗ₘ F.homX) :=
  ⟨by
    ext U r
    · exact F.s_homR r
    · exact F.t_homR r⟩

/-- A morphism of groupoid objects which is an isomorphism on arrows is an isomorphism on objects:
`X ⟶ X'` is a retract of `R ⟶ R'`, through the identities and the sources. -/
lemma isIso_homX_of_isIso_homR [IsIso F.homR] : IsIso F.homX := by
  have he : G.e ≫ F.homR = F.homX ≫ G'.e := by
    ext U x
    exact F.homR_e x
  have hs : F.homR ≫ G'.s = G.s ≫ F.homX := by
    ext U r
    exact F.s_homR r
  refine ⟨G'.e ≫ inv F.homR ≫ G.s, ?_, ?_⟩
  · rw [← Category.assoc, ← he, Category.assoc, IsIso.hom_inv_id_assoc]
    ext U x
    exact G.s_e x
  · rw [Category.assoc, Category.assoc, ← hs, IsIso.inv_hom_id_assoc]
    ext U x
    exact G'.s_e x

/-- A morphism of groupoid objects which is an isomorphism on arrows is a restriction. -/
lemma isRestriction_of_isIso [IsIso F.homR] : F.IsRestriction :=
  have := F.isIso_homX_of_isIso_homR
  IsPullback.of_horiz_isIso F.commSq_homR_homX

/-- The identity is a restriction. -/
lemma isRestriction_id (G : GroupoidObject.{w} C) : (Hom.id G).IsRestriction := by
  rw [isRestriction_iff_isPullback, id_homR, id_homX, id_tensorHom_id]
  exact IsPullback.id_horiz _

variable {F} in
/-- The composite of two restrictions is a restriction. -/
lemma IsRestriction.comp (hF : F.IsRestriction) {F' : Hom G' G''} (hF' : F'.IsRestriction) :
    (F.comp F').IsRestriction := by
  rw [isRestriction_iff_isPullback] at hF hF' ⊢
  rw [comp_homR, comp_homX, ← tensorHom_comp_tensorHom]
  exact hF.paste_horiz hF'

variable (J : GrothendieckTopology C)

/-- A morphism of groupoid objects `(X, R) ⟶ (X', R')` is a *local equivalence* for the topology
`J` if `(X, R)` is the restriction of `(X', R')` along `X ⟶ X'` and every section of `X'` is
locally the target of an arrow of `R'` whose source is the image of a section of `X`. -/
structure IsLocalEquivalence : Prop where
  /-- The groupoid object `(X, R)` is the restriction of `(X', R')`. -/
  isRestriction : F.IsRestriction
  /-- Every section of `X'` is locally joined by an arrow to the image of a section of `X`. -/
  exists_covering {U : C} (y : G'.X.obj (op U)) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    ∃ (x : G.X.obj (op V)) (r : G'.R.obj (op V)),
      G'.s.app _ r = F.homX.app _ x ∧ G'.t.app _ r = G'.X.map f.op y

/-- The second condition for a local equivalence says that the morphism `(x, r) ↦ t r` from the
fibre product of `X` and `R'` over `X'`, along `X ⟶ X'` and the source, is locally surjective. -/
lemma isLocalEquivalence_iff_of_isPullback {P : Cᵒᵖ ⥤ Type w} {p : P ⟶ G.X} {q : P ⟶ G'.R}
    (h : IsPullback p q F.homX G'.s) :
    F.IsLocalEquivalence J ↔ F.IsRestriction ∧ Presheaf.IsLocallySurjective J (q ≫ G'.t) := by
  have key {U : C} (y : G'.X.obj (op U)) {V : C} (f : V ⟶ U) :
      Presheaf.imageSieve (q ≫ G'.t) y f ↔ ∃ (x : G.X.obj (op V)) (r : G'.R.obj (op V)),
        G'.s.app _ r = F.homX.app _ x ∧ G'.t.app _ r = G'.X.map f.op y := by
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨p.app _ z, q.app _ z, ?_, hz⟩, fun ⟨x, r, hs, ht⟩ ↦ ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op V)) z).symm
    · obtain ⟨z, -, rfl⟩ := Limits.Types.exists_of_isPullback (h.app (op V)) x r hs.symm
      exact ⟨z, ht⟩
  refine ⟨fun hF ↦ ⟨hF.isRestriction, ⟨fun {U} y ↦ ?_⟩⟩, fun ⟨hF, hJ⟩ ↦ ⟨hF, fun {U} y ↦
    ⟨_, hJ.imageSieve_mem y, fun V f ↦ (key y f).1⟩⟩⟩
  obtain ⟨S, hS, hy⟩ := hF.exists_covering y
  exact J.superset_covering (fun V f hf ↦ (key y f).2 (hy f hf)) hS

variable {F J} in
/-- A restriction along a locally surjective morphism is a local equivalence. -/
lemma IsRestriction.isLocalEquivalence (hF : F.IsRestriction)
    [Presheaf.IsLocallySurjective J F.homX] : F.IsLocalEquivalence J where
  isRestriction := hF
  exists_covering y := ⟨_, Presheaf.imageSieve_mem J F.homX y, fun _ _ ⟨x, hx⟩ ↦
    ⟨x, G'.e.app _ (F.homX.app _ x), G'.s_e _, (G'.t_e _).trans hx⟩⟩

variable {F J} in
/-- A morphism of groupoid objects which is an isomorphism on arrows is a local equivalence. -/
lemma isLocalEquivalence_of_isIso [IsIso F.homR] : F.IsLocalEquivalence J :=
  have := F.isIso_homX_of_isIso_homR
  F.isRestriction_of_isIso.isLocalEquivalence

end TauCeti.CategoryTheory.GroupoidObject.Hom

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

section Restrict

variable (G : GroupoidObject.{w} C) {X' : Cᵒᵖ ⥤ Type w} (g : X' ⟶ G.X)

/-- The presheaf of arrows of the restriction of `G` along `g : X' ⟶ X`: triples `(x, y, r)` of two
sections of `X'` and an arrow `r` of `G` from `g x` to `g y`. -/
@[expose, simps]
def restrictArrows : Cᵒᵖ ⥤ Type w where
  obj U := {q : (X'.obj U × X'.obj U) × G.R.obj U //
    G.s.app U q.2 = g.app U q.1.1 ∧ G.t.app U q.2 = g.app U q.1.2}
  map φ := ↾fun q ↦ ⟨((X'.map φ q.val.1.1, X'.map φ q.val.1.2), G.R.map φ q.val.2), by
    simp only [NatTrans.naturality_apply, q.property.1, q.property.2, and_self]⟩
  map_id U := by ext q <;> simp
  map_comp φ ψ := by ext q <;> simp

/-- The **restriction** of a groupoid object `G = (X, R)` along a morphism `g : X' ⟶ X`: its
presheaf of objects is `X'`, and its arrows from `x` to `y` are the arrows of `G` from `g x` to
`g y`. -/
@[expose, simps X R]
def restrict : GroupoidObject.{w} C where
  X := X'
  R := G.restrictArrows g
  s := { app U := ↾fun q ↦ q.val.1.1 }
  t := { app U := ↾fun q ↦ q.val.1.2 }
  e :=
    { app U := ↾fun x ↦ ⟨((x, x), G.e.app U (g.app U x)), G.s_e _, G.t_e _⟩
      naturality U V φ := by
        ext x
        have h := (congrArg (G.e.app V) (NatTrans.naturality_apply g φ x)).trans
          (NatTrans.naturality_apply G.e φ (g.app U x))
        exact Subtype.ext (Prod.ext rfl h) }
  i :=
    { app U := ↾fun q ↦ ⟨((q.val.1.2, q.val.1.1), G.i.app U q.val.2), (G.s_i _).trans q.property.2,
        (G.t_i _).trans q.property.1⟩
      naturality U V φ := by
        ext q
        have h := NatTrans.naturality_apply G.i φ q.val.2
        exact Subtype.ext (Prod.ext rfl h) }
  c U q q' h := ⟨((q.val.1.1, q'.val.1.2), G.c q.val.2 q'.val.2
    (q.property.2.trans ((congrArg (g.app U) h).trans q'.property.1.symm))),
      (G.s_c _ _ _).trans q.property.1, (G.t_c _ _ _).trans q'.property.2⟩
  map_c _ _ φ _ _ _ := Subtype.ext (Prod.ext rfl (G.map_c φ _ _ _))
  s_e _ _ := rfl
  t_e _ _ := rfl
  s_c _ _ _ _ := rfl
  t_c _ _ _ _ := rfl
  e_c _ _ := Subtype.ext (Prod.ext rfl (G.e_c' _ _ _))
  c_e _ _ := Subtype.ext (Prod.ext rfl (G.c_e' _ _ _))
  c_assoc _ _ _ _ _ _ := Subtype.ext (Prod.ext rfl (G.c_assoc _ _ _ _ _))
  s_i _ _ := rfl
  t_i _ _ := rfl
  c_i U q := Subtype.ext (Prod.ext rfl ((G.c_i _).trans (congrArg (G.e.app U) q.property.1)))
  i_c U q := Subtype.ext (Prod.ext rfl ((G.i_c _).trans (congrArg (G.e.app U) q.property.2)))

variable {U : Cᵒᵖ}

/-- The source of an arrow `(x, y, r)` of the restriction is `x`. -/
@[simp]
lemma restrict_s_app_apply (q : (G.restrictArrows g).obj U) :
    (G.restrict g).s.app U q = q.val.1.1 :=
  rfl

/-- The target of an arrow `(x, y, r)` of the restriction is `y`. -/
@[simp]
lemma restrict_t_app_apply (q : (G.restrictArrows g).obj U) :
    (G.restrict g).t.app U q = q.val.1.2 :=
  rfl

/-- The identity of `x` in the restriction is given by the identity of `g x`. -/
@[simp]
lemma restrict_e_app_apply (x : X'.obj U) :
    (G.restrict g).e.app U x =
      (⟨((x, x), G.e.app U (g.app U x)), G.s_e _, G.t_e _⟩ : (G.restrictArrows g).obj U) :=
  rfl

/-- The inverse of an arrow `(x, y, r)` of the restriction is `(y, x, i r)`. -/
@[simp]
lemma restrict_i_app_apply (q : (G.restrictArrows g).obj U) :
    (G.restrict g).i.app U q =
      (⟨((q.val.1.2, q.val.1.1), G.i.app U q.val.2), (G.s_i _).trans q.property.2,
        (G.t_i _).trans q.property.1⟩ : (G.restrictArrows g).obj U) :=
  rfl

/-- The composite of `(x, y, r)` followed by `(y, z, r')` in the restriction is
`(x, z, c r r')`. -/
@[simp]
lemma restrict_c (q q' : (G.restrictArrows g).obj U)
    (h : (G.restrict g).t.app U q = (G.restrict g).s.app U q') :
    (G.restrict g).c q q' h =
      (⟨((q.val.1.1, q'.val.1.2), G.c q.val.2 q'.val.2
        (q.property.2.trans ((congrArg (g.app U) h).trans q'.property.1.symm))),
          (G.s_c _ _ _).trans q.property.1, (G.t_c _ _ _).trans q'.property.2⟩ :
        (G.restrictArrows g).obj U) :=
  rfl

/-- The projection from the restriction of `G` along `g` to `G`: it is `g` on objects and
`(x, y, r) ↦ r` on arrows. -/
@[expose, simps homX homR_app]
def restrictHom : Hom (G.restrict g) G where
  homX := g
  homR := { app U := ↾fun q ↦ q.val.2 }
  s_homR _ q := q.property.1
  t_homR _ q := q.property.2
  homR_c _ _ _ _ := rfl

/-- The restriction of `G` along `g` is a restriction: its presheaf of arrows is the fibre product
of `X' × X'` and `R` over `X × X`. -/
theorem isRestriction_restrictHom : (G.restrictHom g).IsRestriction :=
  (Hom.isRestriction_iff _).2 fun _ x y r hs ht ↦
    ⟨⟨((x, y), r), hs, ht⟩, ⟨rfl, rfl, rfl⟩, fun _ ⟨h₁, h₂, h₃⟩ ↦
      Subtype.ext (Prod.ext (Prod.ext h₂ h₃) h₁)⟩

end Restrict

end TauCeti.CategoryTheory.GroupoidObject
