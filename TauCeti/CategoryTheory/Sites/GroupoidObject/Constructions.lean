/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import TauCeti.CategoryTheory.Sites.GroupoidObject

/-!
# Constructions of groupoid objects

This file constructs groupoid objects in presheaves of sets from simpler data.

* The *discrete* groupoid object of a presheaf `P`, whose only arrows are the identities.
* The *base change* of a groupoid object over `B`, that is one with a morphism `π : X ⟶ B` whose
  composites with the source and the target agree, along a morphism `f : B' ⟶ B`.
* The groupoid object of an internal equivalence relation `R ⇉ X` in presheaves of sets, for
  instance of the relation on representable presheaves given by an internal equivalence relation of
  `C` (`CategoryTheory.IsEquivalenceRelation.yoneda_map`).

The restriction of a groupoid object along a morphism to its presheaf of objects is in
`TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.discrete`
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

/-- If the pair `(a, b)` of morphisms to `R` composes to `k`, then so do the elements which they
define. This turns the unit and inverse laws of an internal equivalence relation into equations on
elements. -/
private lemma trans_app_pullbackMk (h : IsEquivalenceRelation t s) {a b k : R ⟶ R}
    {w : a ≫ s = b ≫ t} (e : pullback.lift a b w ≫ h.trans = k) {U : Cᵒᵖ} (f : R.obj U) :
    h.trans.app U (FunctorToTypes.pullbackMk (a.app U f) (b.app U f) congr($(w).app U f)) =
      k.app U f :=
  (congrArg (h.trans.app U) (FunctorToTypes.lift_app_eq_pullbackMk a b w f)).symm.trans
    congr($(e).app U f)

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
  e_c _ f := by exact trans_app_pullbackMk h h.lift_id_refl_trans f
  c_e _ f := by exact trans_app_pullbackMk h h.lift_refl_id_trans f
  c_assoc U f g k hfg hgk := by
    have : JointlyMono₂ s t := IsEquivalenceRelation.jointlyMono₂ (h := h.swap)
    exact JointlyMono₂.app_ext s t
      ((s_app_trans h _ _ _).trans ((s_app_trans h _ _ _).trans (s_app_trans h _ _ _).symm))
      ((t_app_trans h _ _ _).trans ((t_app_trans h _ _ _).trans (t_app_trans h _ _ _)).symm)
  s_i U f := congr($(h.symmetry₂).app U f)
  t_i U f := congr($(h.symmetry₁).app U f)
  c_i _ f := by exact trans_app_pullbackMk h h.lift_symm_id_trans f
  i_c _ f := by exact trans_app_pullbackMk h h.lift_id_symm_trans f

/-- Composites in the groupoid object of an internal equivalence relation are given by
transitivity. -/
@[simp]
lemma ofIsEquivalenceRelation_c (h : IsEquivalenceRelation t s) {U : Cᵒᵖ} (f g : R.obj U)
    (hfg : (ofIsEquivalenceRelation h).t.app U f = (ofIsEquivalenceRelation h).s.app U g) :
    (ofIsEquivalenceRelation h).c f g hfg =
      h.trans.app U (FunctorToTypes.pullbackMk g f hfg.symm) :=
  (rfl)

end EquivalenceRelation

end TauCeti.CategoryTheory.GroupoidObject
