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
* The *restriction* of a groupoid object along a functor `P : D ⥤ C`, whose sections over `U` are
  the sections over `P U`. Its quotient stack is compared with the restriction of the quotient stack
  in `TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Precomp`.
* The *base change* of a groupoid object over `B`, that is one with a morphism `π : X ⟶ B` whose
  composites with the source and the target agree, along a morphism `f : B' ⟶ B`.
* The groupoid object of an internal equivalence relation `R ⇉ X` in presheaves of sets, for
  instance of the relation on representable presheaves given by an internal equivalence relation of
  `C` (`CategoryTheory.IsEquivalenceRelation.yoneda_map`).

The restriction of a groupoid object along a morphism to its presheaf of objects is in
`TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.discrete`
* `TauCeti.CategoryTheory.GroupoidObject.precomp`, with
  `TauCeti.CategoryTheory.GroupoidObject.precompFiberFunctor` identifying its groupoids of sections
  over `U` with those of `G` over `P U`.
* `TauCeti.CategoryTheory.GroupoidObject.baseChange`,
  `TauCeti.CategoryTheory.GroupoidObject.baseChangeHom`,
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_baseChange_X`,
  `TauCeti.CategoryTheory.GroupoidObject.isPullback_baseChange_R`
* `TauCeti.CategoryTheory.GroupoidObject.ofIsEquivalenceRelation`

## References

* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
-/

public section

universe w' w v u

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

section Precomp

variable {D : Type*} [Category* D]

/-- The **restriction** of a groupoid object `G = (X, R)` on `C` along a functor `P : D ⥤ C`: the
groupoid object on `D` with presheaves of objects and of arrows `X ∘ P` and `R ∘ P`, so that its
sections over `U` are the sections of `G` over `P U`, with the structure maps of `G`. -/
@[expose, simps X R s t e i]
def precomp (G : GroupoidObject.{w} C) (P : D ⥤ C) : GroupoidObject.{w} D where
  X := P.op ⋙ G.X
  R := P.op ⋙ G.R
  s := Functor.whiskerLeft P.op G.s
  t := Functor.whiskerLeft P.op G.t
  e := Functor.whiskerLeft P.op G.e
  i := Functor.whiskerLeft P.op G.i
  c _ f g h := G.c f g h
  map_c _ _ φ f g h := G.map_c (P.op.map φ) f g h
  s_e _ x := G.s_e x
  t_e _ x := G.t_e x
  s_c _ f g h := G.s_c f g h
  t_c _ f g h := G.t_c f g h
  e_c _ f := G.e_c f
  c_e _ f := G.c_e f
  c_assoc _ f g k h₁ h₂ := G.c_assoc f g k h₁ h₂
  s_i _ f := G.s_i f
  t_i _ f := G.t_i f
  c_i _ f := G.c_i f
  i_c _ f := G.i_c f

/-- Composites in the restriction of `G` along `P` are composites in `G`. -/
@[simp]
lemma precomp_c (G : GroupoidObject.{w} C) (P : D ⥤ C) {U : Dᵒᵖ} (f g : G.R.obj (P.op.obj U))
    (h : G.t.app (P.op.obj U) f = G.s.app (P.op.obj U) g) : (G.precomp P).c f g h = G.c f g h :=
  (rfl)

variable (G : GroupoidObject.{w} C) (P : D ⥤ C)

/-- The groupoid of sections of the restriction of `G` along `P` over `U` is the groupoid of
sections of `G` over `P U`: this functor keeps the underlying sections of objects and arrows. -/
-- The body is exposed so that `simps` can generate its projection lemmas.
@[expose, simps]
def precompFiberFunctor (U : Dᵒᵖ) : Fiber.{w'} (G.precomp P) U ⥤ Fiber.{w'} G (P.op.obj U) where
  obj x := ⟨x.as⟩
  map φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `precompFiberFunctor` is fully faithful: arrows of `G.precomp P` over `U` are arrows
of `G` over `P U`. -/
def fullyFaithfulPrecompFiberFunctor (U : Dᵒᵖ) :
    (precompFiberFunctor.{w'} G P U).FullyFaithful where
  preimage φ := ⟨φ.arr, φ.s_arr, φ.t_arr⟩

/-- The functor `precompFiberFunctor` is essentially surjective, in fact surjective on objects. -/
instance essSurj_precompFiberFunctor (U : Dᵒᵖ) : (precompFiberFunctor.{w'} G P U).EssSurj :=
  ⟨fun x ↦ ⟨⟨x.as⟩, ⟨Iso.refl _⟩⟩⟩

/-- The functor `precompFiberFunctor` is an equivalence of groupoids. -/
instance isEquivalence_precompFiberFunctor (U : Dᵒᵖ) :
    (precompFiberFunctor.{w'} G P U).IsEquivalence where
  faithful := (fullyFaithfulPrecompFiberFunctor G P U).faithful
  full := (fullyFaithfulPrecompFiberFunctor G P U).full

end Precomp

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

/-- The groupoid object of an internal equivalence relation `(t, s) : R ⟶ X × X` in presheaves of
sets: there is one arrow from `x` to `y` if `(y, x)` is a section of `R`, and no arrow otherwise.
The identities, inverses and composites are given by reflexivity, symmetry and transitivity. -/
@[expose, implicit_reducible, simps X R s t e i]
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
  s_e _ x := h.reflexivity₂_app x
  t_e _ x := h.reflexivity₁_app x
  s_c _ f g hfg := h.transitivity₂_app g f hfg.symm
  t_c _ f g hfg := h.transitivity₁_app g f hfg.symm
  e_c _ f := h.trans_app_self_refl f
  c_e _ f := h.trans_app_refl_self f
  c_assoc _ _ _ _ _ _ := JointlyMono₂.app_ext t s (by simp) (by simp)
  s_i _ f := h.symmetry₂_app f
  t_i _ f := h.symmetry₁_app f
  c_i _ f := h.trans_app_symm_self f
  i_c _ f := h.trans_app_self_symm f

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
