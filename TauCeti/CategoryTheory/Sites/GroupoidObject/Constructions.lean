/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction

/-!
# Constructions of groupoid objects

This file constructs groupoid objects in presheaves of sets from simpler data.

* The *discrete* groupoid object of a presheaf `P`, whose only arrows are the identities.
* The *restriction* of a groupoid object `G = (X, R)` along a morphism `g : X' ⟶ X`, with arrows
  from `x` to `y` the arrows of `G` from `g x` to `g y`. Its presheaf of arrows is the fibre product
  `R ×_{X × X} (X' × X')` (Stacks, Section 78.17). For the discrete groupoid object of `B` and a
  morphism `X ⟶ B` it is the *pair groupoid* `X ×_B X ⇉ X`.
* The *base change* of a groupoid object over `B`, that is one with a morphism `π : X ⟶ B` whose
  composites with the source and the target agree, along a morphism `f : B' ⟶ B`.
* The groupoid object of an internal equivalence relation `R ⇉ X` in presheaves of sets, for
  instance of the relation on representable presheaves given by an internal equivalence relation of
  `C` (`CategoryTheory.IsEquivalenceRelation.yoneda_map`).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.discrete`
* `TauCeti.CategoryTheory.GroupoidObject.restrict`,
  `TauCeti.CategoryTheory.GroupoidObject.restrictHom`,
  `TauCeti.CategoryTheory.GroupoidObject.isRestriction_restrictHom`
* `TauCeti.CategoryTheory.GroupoidObject.baseChange`,
  `TauCeti.CategoryTheory.GroupoidObject.baseChangeHom`,
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_baseChange_X`,
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_baseChange_R`
* `TauCeti.CategoryTheory.GroupoidObject.ofIsEquivalenceRelation`

## References

* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
-/

public section

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C]

/-- The discrete groupoid object of a presheaf `P`: its only arrows are the identities. -/
@[expose, simps]
def discrete (P : Cᵒᵖ ⥤ Type w) : GroupoidObject.{w} C where
  X := P
  R := P
  s := 𝟙 P
  t := 𝟙 P
  e := 𝟙 P
  i := 𝟙 P
  c _ f _ _ := f
  map_c _ _ _ _ _ _ := rfl
  s_e _ _ := rfl
  t_e _ _ := rfl
  s_c _ _ _ _ := rfl
  t_c _ _ _ h := h
  e_c _ _ := rfl
  c_e _ _ := rfl
  c_assoc _ _ _ _ _ _ := rfl
  s_i _ _ := rfl
  t_i _ _ := rfl
  c_i _ _ := rfl
  i_c _ _ := rfl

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

section BaseChange

variable (G : GroupoidObject.{w} C) {B B' : Cᵒᵖ ⥤ Type w} (π : G.X ⟶ B)
  (hπ : G.s ≫ π = G.t ≫ π) (f : B' ⟶ B)

/-- The **base change** of a groupoid object `G = (X, R)` over `B` along `f : B' ⟶ B`: the groupoid
object `(X ×_B B', R ×_B B')`, with the structure of `G` on the first component. -/
@[expose, simps X R s t e i]
noncomputable def baseChange : GroupoidObject.{w} C where
  X := pullback π f
  R := pullback (G.s ≫ π) f
  s := pullback.lift (pullback.fst _ _ ≫ G.s) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)
  t := pullback.lift (pullback.fst _ _ ≫ G.t) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hπ.symm).trans pullback.condition))
  e := pullback.lift (pullback.fst _ _ ≫ G.e) (pullback.snd _ _) (by
    have h : G.e ≫ G.s = 𝟙 _ := by ext U x; exact G.s_e x
    rw [Category.assoc, reassoc_of% h, pullback.condition])
  i := pullback.lift (pullback.fst _ _ ≫ G.i) (pullback.snd _ _) (by
    have h : G.i ≫ G.s = G.t := by ext U x; exact G.s_i x
    rw [Category.assoc, reassoc_of% h, ← hπ, pullback.condition])
  c U q q' h := FunctorToTypes.pullbackMk
    (G.c ((pullback.fst (G.s ≫ π) f).app U q) ((pullback.fst (G.s ≫ π) f).app U q') (by
      simpa using congrArg ((pullback.fst π f).app U) h))
    ((pullback.snd (G.s ≫ π) f).app U q)
    ((congrArg (π.app U) (G.s_c _ _ _)).trans
      congr($(pullback.condition (f := G.s ≫ π) (g := f)).app U q))
  map_c U V φ q q' h := by
    rw [FunctorToTypes.map_pullbackMk]
    exact FunctorToTypes.pullbackMk_congr ((G.map_c φ _ _ _).trans
      (by congr 1 <;> rw [NatTrans.naturality_apply])) (NatTrans.naturality_apply _ _ _).symm _
  s_e U x := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  t_e U x := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  s_c U q q' h := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  t_c U q q' h := FunctorToTypes.pullback_app_ext
    (by simp)
    (by simpa using congrArg ((pullback.snd π f).app U) h)
  e_c U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  c_e U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  c_assoc U q q' q'' h h' := FunctorToTypes.pullback_app_ext
    (by simpa using G.c_assoc _ _ _ _ _) (by simp)
  s_i U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  t_i U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  c_i U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)
  i_c U q := FunctorToTypes.pullback_app_ext
    (by simp) (by simp)

/-- The first component of a composite in the base change is the composite in `G` of the first
components. -/
@[simp]
lemma fst_app_baseChange_c {U : Cᵒᵖ} (q q' : (G.baseChange π hπ f).R.obj U)
    (h : (G.baseChange π hπ f).t.app U q = (G.baseChange π hπ f).s.app U q') :
    (pullback.fst (G.s ≫ π) f).app U ((G.baseChange π hπ f).c q q' h) =
      G.c ((pullback.fst (G.s ≫ π) f).app U q) ((pullback.fst (G.s ≫ π) f).app U q')
        ((FunctorToTypes.fst_app_lift_app _ _ _ q).symm.trans
          ((congrArg ((pullback.fst π f).app U) h).trans
            (FunctorToTypes.fst_app_lift_app _ _ _ q'))) :=
  FunctorToTypes.fst_app_pullbackMk _ _ _

/-- The second component of a composite in the base change is the common second component of the two
arrows. -/
@[simp]
lemma snd_app_baseChange_c {U : Cᵒᵖ} (q q' : (G.baseChange π hπ f).R.obj U)
    (h : (G.baseChange π hπ f).t.app U q = (G.baseChange π hπ f).s.app U q') :
    (pullback.snd (G.s ≫ π) f).app U ((G.baseChange π hπ f).c q q' h) =
      (pullback.snd (G.s ≫ π) f).app U q :=
  FunctorToTypes.snd_app_pullbackMk _ _ _

/-- The projection from the base change of `G` to `G`. -/
@[expose, simps]
noncomputable def baseChangeHom : Hom (G.baseChange π hπ f) G where
  homX := pullback.fst π f
  homR := pullback.fst (G.s ≫ π) f
  s_homR _ x := (FunctorToTypes.fst_app_lift_app (pullback.fst _ _ ≫ G.s) _ _ x).symm
  t_homR _ x := (FunctorToTypes.fst_app_lift_app (pullback.fst _ _ ≫ G.t) _ _ x).symm
  homR_c _ _ _ _ := G.fst_app_baseChange_c π hπ f _ _ _

/-- The composites of the source and the target of the base change with the projection to `B'`
agree. -/
lemma baseChange_s_comp_snd : (G.baseChange π hπ f).s ≫ pullback.snd π f =
    (G.baseChange π hπ f).t ≫ pullback.snd π f :=
  (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- The presheaf of objects of the base change is the fibre product `X ×_B B'`. -/
theorem isPullback_baseChange_X :
    IsPullback (G.baseChangeHom π hπ f).homX (pullback.snd π f) π f :=
  .of_hasPullback π f

/-- The presheaf of arrows of the base change is the fibre product `R ×_B B'`. -/
theorem isPullback_baseChange_R :
    IsPullback (G.baseChangeHom π hπ f).homR (pullback.snd (G.s ≫ π) f) (G.s ≫ π) f :=
  .of_hasPullback (G.s ≫ π) f

end BaseChange

section EquivalenceRelation

variable {R X : Cᵒᵖ ⥤ Type w} {s t : R ⟶ X}

private lemma s_app_trans (h : IsEquivalenceRelation t s) {U : Cᵒᵖ} (f g : R.obj U)
    (hfg : s.app U g = t.app U f) :
    s.app U (h.trans.app U (FunctorToTypes.pullbackMk g f hfg)) = s.app U f :=
  congr($(h.transitivity₂).app U _).trans
    (congrArg (s.app U) (FunctorToTypes.snd_app_pullbackMk _ _ _))

private lemma t_app_trans (h : IsEquivalenceRelation t s) {U : Cᵒᵖ} (f g : R.obj U)
    (hfg : s.app U g = t.app U f) :
    t.app U (h.trans.app U (FunctorToTypes.pullbackMk g f hfg)) = t.app U g :=
  congr($(h.transitivity₁).app U _).trans
    (congrArg (t.app U) (FunctorToTypes.fst_app_pullbackMk _ _ _))

/-- The groupoid object of an internal equivalence relation `(t, s) : R ⟶ X × X` in presheaves of
sets: there is one arrow from `x` to `y` if `(y, x)` is a section of `R`, and no arrow otherwise.
The identities, inverses and composites are given by reflexivity, symmetry and transitivity. -/
@[expose, simps X R s t e i]
noncomputable def ofIsEquivalenceRelation (h : IsEquivalenceRelation t s) :
    GroupoidObject.{w} C where
  X := X
  R := R
  s := s
  t := t
  e := h.refl
  i := h.symm
  c U f g hfg := h.trans.app U (FunctorToTypes.pullbackMk g f hfg.symm)
  map_c U V φ f g hfg := by
    rw [← NatTrans.naturality_apply, FunctorToTypes.map_pullbackMk]
  s_e U x := congr($(h.reflexivity₂).app U x)
  t_e U x := congr($(h.reflexivity₁).app U x)
  s_c _ f g hfg := by
    exact s_app_trans h f g hfg.symm
  t_c _ f g hfg := by
    exact t_app_trans h f g hfg.symm
  e_c U f := by
    exact h.swap.app_ext
      ((s_app_trans h _ _ _).trans congr($(h.reflexivity₂).app U (s.app U f))) (t_app_trans h _ _ _)
  c_e U f := by
    exact h.swap.app_ext (s_app_trans h _ _ _)
      ((t_app_trans h _ _ _).trans congr($(h.reflexivity₁).app U (t.app U f)))
  c_assoc U f g k hfg hgk := by
    exact h.swap.app_ext
      ((s_app_trans h _ _ _).trans ((s_app_trans h _ _ _).trans (s_app_trans h _ _ _).symm))
      ((t_app_trans h _ _ _).trans ((t_app_trans h _ _ _).trans (t_app_trans h _ _ _)).symm)
  s_i U f := congr($(h.symmetry₂).app U f)
  t_i U f := congr($(h.symmetry₁).app U f)
  c_i U f := by
    exact h.swap.app_ext
      ((s_app_trans h _ _ _).trans congr($(h.reflexivity₂).app U (s.app U f)).symm)
      ((t_app_trans h _ _ _).trans (congr($(h.symmetry₁).app U f).trans
        congr($(h.reflexivity₁).app U (s.app U f)).symm))
  i_c U f := by
    exact h.swap.app_ext
      ((s_app_trans h _ _ _).trans (congr($(h.symmetry₂).app U f).trans
        congr($(h.reflexivity₂).app U (t.app U f)).symm))
      ((t_app_trans h _ _ _).trans congr($(h.reflexivity₁).app U (t.app U f)).symm)

end EquivalenceRelation

end TauCeti.CategoryTheory.GroupoidObject
