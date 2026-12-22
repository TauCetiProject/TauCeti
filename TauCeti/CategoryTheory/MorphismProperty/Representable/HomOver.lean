/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The presheaf of morphisms out of the fibres of a representable morphism

Let `f : Z ⟶ B` be a representable morphism of presheaves on a category `C`, and let
`p : Z ⟶ W` and `x : X ⟶ W` be morphisms of presheaves. For `T : C` and a point `a` of `B(T)`
the fibre `T ×_B Z` is an object `Z_a` of `C`. This file constructs the presheaf
`hf.homOver p x` on `C` whose `T`-points are the pairs `(a, b)` of a point `a` of `B(T)` and a
morphism `b : Z_a ⟶ X` with `b ≫ x = pr_Z ≫ p`, and proves its universal property: morphisms
`V ⟶ hf.homOver p x` over `B` are the same as morphisms `V ×_B Z ⟶ X` over `W`.

Two choices of `p` matter. For `W = B` and `p = f` one obtains the presheaf of relative
morphisms `Mor_B(Z, X)`, and for `W = Z` and `p = 𝟙 Z` the Weil restriction `Res_{Z/B}(X)`. Both
are treated in `TauCeti.CategoryTheory.MorphismProperty.Representable.WeilRestriction`.

The fibre `Z_a` is Mathlib's chosen object `Functor.relativelyRepresentable.pullback`, so points
over equal but not syntactically equal base points have different fibres. To avoid transporting
along such equalities, we study a point `(a, b)` through its values
`P.eval g z : X(S)` at the points `(g, z)` of `Z_a`, where `g : S ⟶ T` and `z` is a point of
`Z(S)` over `a|_S`. A point is determined by its base point and these values
(`HomOverPoint.ext_eval`), and restriction along `T' ⟶ T` only composes `g`.

## Main declarations

All declarations are in the namespace `CategoryTheory.Functor.relativelyRepresentable`.

* `fibreLift`: the morphism `S ⟶ Z_a` determined by `g : S ⟶ T` and a point of `Z(S)` over `a|_S`.
* `HomOverPoint`, `HomOverPoint.eval`: a pair `(a, b)` as above, and the values of `b`.
* `homOver`, `homOverπ`: the presheaf of these pairs and its projection to `B`.
* `homOverFunctor`: its functoriality in `X`, as a functor `Over W ⥤ Over B`.
* `homOverEquiv`: the universal property, for an arbitrary pullback `V ×_B Z`.
* `homOverUncurry_yonedaEquiv_symm`: on the fibre `Z_a`, the universal property sends the Yoneda
  morphism of `(a, b)` to `b`.
* `homOverAdjunction`: `V ↦ V ×_B Z`, regarded over `W`, is left adjoint to `homOverFunctor`.
* `homOverTransfer`, `isPullback_homOverTransfer`: compatibility with base change on `B` and `W`.

## References

* [Stacks, Lemma 97.10.1, 05Y3](https://stacks.math.columbia.edu/tag/05Y3) (relative morphisms)
* [Stacks, Section 97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8) (restriction of scalars)
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Functor.relativelyRepresentable

variable {C : Type u} [Category.{v} C] {Z B W X Y V P : Cᵒᵖ ⥤ Type v} {f : Z ⟶ B}
  (hf : yoneda.relativelyRepresentable f)

section Fibre

variable {T : C} (a : B.obj (op T))

/-- The fibre `T ×_B Z` of a representable morphism `f : Z ⟶ B` over a point `a` of `B(T)`. -/
noncomputable abbrev fibre : C := hf.pullback (yonedaEquiv.symm a)

/-- The projection `T ×_B Z ⟶ T` of the fibre over a point of `B(T)`. -/
noncomputable abbrev fibreSnd : hf.fibre a ⟶ T := hf.snd (yonedaEquiv.symm a)

/-- The projection `T ×_B Z ⟶ Z` of the fibre over a point of `B(T)`, as a point of `Z`. -/
noncomputable def fibreFst : Z.obj (op (hf.fibre a)) := yonedaEquiv (hf.fst (yonedaEquiv.symm a))

/-- The Yoneda morphism of `fibreFst` is Mathlib's first projection. -/
@[simp]
theorem yonedaEquiv_symm_fibreFst :
    yonedaEquiv.symm (hf.fibreFst a) = hf.fst (yonedaEquiv.symm a) :=
  yonedaEquiv.symm_apply_apply _

/-- The two projections of the fibre over `a` agree in `B`. -/
@[simp]
theorem app_fibreFst : f.app _ (hf.fibreFst a) = B.map (hf.fibreSnd a).op a := by
  rw [fibreFst, ← yonedaEquiv_comp, hf.w, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

variable {a} {S S' : C}

/-- The morphism `S ⟶ T ×_B Z` determined by `g : S ⟶ T` and a point `z` of `Z(S)` with the same
image in `B(S)`. -/
noncomputable def fibreLift (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op a) :
    S ⟶ hf.fibre a :=
  hf.lift (yonedaEquiv.symm z) g (by
    rw [yonedaEquiv_symm_naturality_right, h, yonedaEquiv_symm_naturality_left])

variable (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op a)

@[reassoc (attr := simp)]
theorem fibreLift_snd : hf.fibreLift g z h ≫ hf.fibreSnd a = g :=
  hf.lift_snd _ _ _

@[simp]
theorem map_fibreLift_fibreFst : Z.map (hf.fibreLift g z h).op (hf.fibreFst a) = z := by
  rw [fibreFst, yonedaEquiv_naturality, fibreLift, hf.lift_fst, Equiv.apply_symm_apply]

/-- Morphisms into the fibre are determined by their two components. -/
theorem fibre_hom_ext {k l : S ⟶ hf.fibre a} (h₁ : k ≫ hf.fibreSnd a = l ≫ hf.fibreSnd a)
    (h₂ : Z.map k.op (hf.fibreFst a) = Z.map l.op (hf.fibreFst a)) : k = l := by
  refine hf.hom_ext (yonedaEquiv.injective ?_) h₁
  simpa only [fibreFst, yonedaEquiv_naturality] using h₂

/-- Every morphism into the fibre is the lift of its components. -/
theorem fibreLift_comp_snd (k : S ⟶ hf.fibre a) :
    hf.fibreLift (k ≫ hf.fibreSnd a) (Z.map k.op (hf.fibreFst a))
      (by simp [NatTrans.naturality_apply]) = k :=
  hf.fibre_hom_ext (by simp) (by simp)

@[reassoc]
theorem comp_fibreLift (k : S' ⟶ S) :
    k ≫ hf.fibreLift g z h = hf.fibreLift (k ≫ g) (Z.map k.op z)
      (by simp [NatTrans.naturality_apply, h]) :=
  hf.fibre_hom_ext (by simp) (by simp)

end Fibre

variable (p : Z ⟶ W) (x : X ⟶ W) (y : Y ⟶ W)

/-- A `T`-point of the presheaf of morphisms over `W` out of the fibres of `f : Z ⟶ B`: a point
`a` of `B(T)` together with a morphism `b : T ×_B Z ⟶ X`, given as a point of `X`, such that
`b ≫ x = pr_Z ≫ p`. -/
structure HomOverPoint (T : C) where
  /-- The point of the base. -/
  base : B.obj (op T)
  /-- The morphism `T ×_B Z ⟶ X`, as a point of `X`. -/
  hom : X.obj (op (hf.fibre base))
  /-- The morphism lies over `W`. -/
  app_hom : x.app _ hom = p.app _ (hf.fibreFst base)

namespace HomOverPoint

variable {hf p x} {T S S' : C} (Q R : hf.HomOverPoint p x T)

/-- The value of the morphism `b : T ×_B Z ⟶ X` of a point `(a, b)` at the `S`-point of
`T ×_B Z` with components `g : S ⟶ T` and `z`. -/
noncomputable def eval (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op Q.base) :
    X.obj (op S) :=
  X.map (hf.fibreLift g z h).op Q.hom

variable (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op Q.base)

/-- The values of a point lie over `W`. -/
@[simp]
theorem app_eval : x.app _ (Q.eval g z h) = p.app _ z := by
  simp [eval, NatTrans.naturality_apply, Q.app_hom, ← NatTrans.naturality_apply p]

/-- The values of a point are natural in the test object. -/
theorem map_eval (k : S' ⟶ S) :
    X.map k.op (Q.eval g z h) = Q.eval (k ≫ g) (Z.map k.op z)
      (by simp [NatTrans.naturality_apply, h]) := by
  rw [eval, eval, ← Functor.map_comp_apply, ← op_comp, comp_fibreLift]

/-- The morphism of a point is its value at the universal point of the fibre. -/
@[simp]
theorem eval_fibre :
    Q.eval (hf.fibreSnd Q.base) (hf.fibreFst Q.base) (hf.app_fibreFst _) = Q.hom := by
  have : hf.fibreLift (hf.fibreSnd Q.base) (hf.fibreFst Q.base) (hf.app_fibreFst _) = 𝟙 _ :=
    hf.fibre_hom_ext (by simp) (by simp)
  simp [eval, this]

variable {Q R}

/-- Two points with the same base point and the same values are equal. -/
theorem ext_eval (hb : Q.base = R.base)
    (he : ∀ ⦃S : C⦄ (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op Q.base),
      Q.eval g z h = R.eval g z (hb ▸ h)) : Q = R := by
  obtain ⟨a, b, hab⟩ := Q
  obtain ⟨a', b', hab'⟩ := R
  obtain rfl : a = a' := hb
  obtain rfl : b = b' :=
    (eval_fibre (⟨a, b, hab⟩ : hf.HomOverPoint p x T)).symm.trans <|
      (he (hf.fibreSnd a) (hf.fibreFst a) (hf.app_fibreFst a)).trans <|
        eval_fibre (⟨a, b', hab'⟩ : hf.HomOverPoint p x T)
  rfl

/-- Two points are equal if their base points agree and their morphisms agree after transport
along the canonical map between the two chosen fibres. -/
theorem ext_hom (hb : Q.base = R.base)
    (hh : X.map (hf.fibreLift (a := R.base) (hf.fibreSnd Q.base) (hf.fibreFst Q.base)
      (by rw [app_fibreFst, hb])).op R.hom = Q.hom) : Q = R := by
  obtain ⟨a, b, hab⟩ := Q
  obtain ⟨a', b', hab'⟩ := R
  obtain rfl : a = a' := hb
  obtain rfl : b' = b := (eval_fibre (⟨a, b', hab'⟩ : hf.HomOverPoint p x T)).symm.trans hh
  rfl

variable (Q)

/-- Equal points have equal values at equal arguments. -/
theorem eval_congr {Q R : hf.HomOverPoint p x T} (hQ : Q = R) {g g' : S ⟶ T} (hg : g = g')
    {z z' : Z.obj (op S)} (hz : z = z') (h : f.app _ z = B.map g.op Q.base) :
    Q.eval g z h = R.eval g' z' (by rw [← hQ, ← hg, ← hz, h]) := by
  subst hQ hg hz
  rfl

/-- The restriction of a point `(a, b)` along `g : S ⟶ T`: it has base point `a|_S`, and its
morphism is the composite of `b` with the canonical map `S ×_B Z ⟶ T ×_B Z`. Its body is exposed
because the base point occurs in the type of the morphism. -/
@[expose, implicit_reducible]
noncomputable def restrict (g : S ⟶ T) : hf.HomOverPoint p x S where
  base := B.map g.op Q.base
  hom := Q.eval (hf.fibreSnd _ ≫ g) (hf.fibreFst _) (by simp)
  app_hom := Q.app_eval _ _ _

@[simp]
theorem restrict_base : (Q.restrict g).base = B.map g.op Q.base := (rfl)

/-- The morphism of a restricted point is the precomposition with the canonical fibre map. -/
theorem restrict_hom : (Q.restrict g).hom =
    X.map (hf.fibreLift (a := Q.base) (hf.fibreSnd (B.map g.op Q.base) ≫ g)
      (hf.fibreFst (B.map g.op Q.base)) (by simp)).op Q.hom := (rfl)

/-- Restriction of a point along `g` composes the first component of its values with `g`. -/
@[simp]
theorem restrict_eval (k : S' ⟶ S) (z : Z.obj (op S'))
    (h : f.app _ z = B.map k.op (Q.restrict g).base) :
    (Q.restrict g).eval k z h = Q.eval (k ≫ g) z (by simpa using h) := by
  have h' : f.app _ z = B.map k.op (B.map g.op Q.base) := h
  exact (Q.map_eval _ _ _ (hf.fibreLift k z h')).trans
    (eval_congr rfl (by simp) (hf.map_fibreLift_fibreFst k z h') _)

/-- The restriction of a value along `g`, for a point of the fibre with first component `𝟙 T`, is
a value of the restricted point. -/
theorem map_eval_id (z : Z.obj (op T)) (h : f.app _ z = B.map (𝟙 T).op Q.base) :
    X.map g.op (Q.eval (𝟙 T) z h) = (Q.restrict g).eval (𝟙 S) (Z.map g.op z)
      (by rw [NatTrans.naturality_apply, h]; simp) := by
  rw [map_eval, restrict_eval]
  exact eval_congr rfl (by simp) rfl _

/-- Restriction along the identity does nothing. -/
@[simp]
theorem restrict_id : Q.restrict (𝟙 T) = Q :=
  ext_eval (by simp) (by simp)

/-- Restriction of points is compatible with composition. -/
theorem restrict_comp (k : S' ⟶ S) : Q.restrict (k ≫ g) = (Q.restrict g).restrict k :=
  ext_eval (by simp) (by simp)

variable {y}

/-- Postcomposition of a point `(a, b)` with a morphism `m : X ⟶ Y` over `W` is `(a, b ≫ m)`. Its
body is exposed because the base point occurs in the type of the morphism. -/
@[expose, implicit_reducible]
noncomputable def postcomp (m : X ⟶ Y) (hm : m ≫ y = x) : hf.HomOverPoint p y T where
  base := Q.base
  hom := m.app _ Q.hom
  app_hom := by simpa [Q.app_hom] using congr($(hm).app _ Q.hom)

variable (m : X ⟶ Y) (hm : m ≫ y = x)

@[simp]
theorem postcomp_base : (Q.postcomp m hm).base = Q.base := (rfl)

@[simp]
theorem postcomp_hom : (Q.postcomp m hm).hom = m.app _ Q.hom := (rfl)

/-- The values of a postcomposed point are the images of its values. -/
@[simp]
theorem postcomp_eval (h : f.app _ z = B.map g.op (Q.postcomp m hm).base) :
    (Q.postcomp m hm).eval g z h = m.app _ (Q.eval g z h) :=
  (NatTrans.naturality_apply m _ _).symm

/-- Postcomposition is compatible with restriction. -/
theorem postcomp_restrict : (Q.postcomp m hm).restrict g = (Q.restrict g).postcomp m hm :=
  ext_eval (by simp) fun S k z h ↦ by
    rw [restrict_eval, postcomp_eval, postcomp_eval, restrict_eval]

@[simp]
theorem postcomp_id : Q.postcomp (𝟙 X) (Category.id_comp x) = Q :=
  ext_eval (by simp) (by simp)

@[simp]
theorem postcomp_postcomp {X' : Cᵒᵖ ⥤ Type v} {x' : X' ⟶ W} (m' : Y ⟶ X') (hm' : m' ≫ x' = y) :
    (Q.postcomp m hm).postcomp m' hm' =
      Q.postcomp (m ≫ m') (by rw [Category.assoc, hm', hm]) :=
  ext_eval (by simp) fun S g z h ↦ by
    rw [postcomp_eval, postcomp_eval, postcomp_eval, NatTrans.comp_app_apply]

end HomOverPoint

/-- The presheaf of morphisms over `W` out of the fibres of a representable morphism
`f : Z ⟶ B`. Its `T`-points are the pairs of a point `a` of `B(T)` and a morphism
`b : T ×_B Z ⟶ X` with `b ≫ x = pr_Z ≫ p`. Its body is exposed so that its points are,
definitionally, terms of `HomOverPoint`. -/
@[expose, implicit_reducible]
noncomputable def homOver : Cᵒᵖ ⥤ Type v where
  obj T := hf.HomOverPoint p x T.unop
  map g := ↾fun Q ↦ Q.restrict g.unop
  map_id T := by
    ext Q
    exact HomOverPoint.restrict_id Q
  map_comp g g' := by
    ext Q
    exact HomOverPoint.restrict_comp Q g.unop g'.unop

variable {p x y}

/-- The presheaf `hf.homOver p x` restricts points by `HomOverPoint.restrict`. -/
@[simp]
theorem homOver_map_apply {T T' : Cᵒᵖ} (g : T ⟶ T') (Q : hf.HomOverPoint p x T.unop) :
    (hf.homOver p x).map g Q = Q.restrict g.unop := (rfl)

variable (p x) in
/-- The projection of `hf.homOver p x` to `B`, sending `(a, b)` to `a`. -/
noncomputable def homOverπ : hf.homOver p x ⟶ B where
  app T := ↾fun Q ↦ HomOverPoint.base Q

@[simp]
theorem homOverπ_app_apply {T : Cᵒᵖ} (Q : hf.HomOverPoint p x T.unop) :
    (hf.homOverπ p x).app T Q = Q.base := (rfl)

variable (p) in
/-- Postcomposition with a morphism `m : X ⟶ Y` over `W`, sending `(a, b)` to `(a, b ≫ m)`. -/
noncomputable def homOverMap (m : X ⟶ Y) (hm : m ≫ y = x) :
    hf.homOver p x ⟶ hf.homOver p y where
  app T := ↾fun Q ↦ HomOverPoint.postcomp Q m hm
  naturality _ _ g := by
    ext Q
    exact (HomOverPoint.postcomp_restrict Q g.unop m hm).symm

@[simp]
theorem homOverMap_app_apply (m : X ⟶ Y) (hm : m ≫ y = x) {T : Cᵒᵖ}
    (Q : hf.HomOverPoint p x T.unop) :
    (hf.homOverMap p m hm).app T Q = Q.postcomp m hm := (rfl)

@[reassoc (attr := simp)]
theorem homOverMap_π (m : X ⟶ Y) (hm : m ≫ y = x) :
    hf.homOverMap p m hm ≫ hf.homOverπ p y = hf.homOverπ p x := by
  ext T Q
  exact HomOverPoint.postcomp_base Q m hm

/-- Morphisms into `hf.homOver p x` agree if they have the same base points and values. -/
theorem homOver_hom_ext {u u' : V ⟶ hf.homOver p x}
    (hb : u ≫ hf.homOverπ p x = u' ≫ hf.homOverπ p x)
    (he : ∀ ⦃T S : C⦄ (s : V.obj (op T)) (g : S ⟶ T) (z : Z.obj (op S))
      (h : f.app _ z = B.map g.op (HomOverPoint.base (u.app _ s)))
      (h' : f.app _ z = B.map g.op (HomOverPoint.base (u'.app _ s))),
      HomOverPoint.eval (u.app _ s) g z h = HomOverPoint.eval (u'.app _ s) g z h') : u = u' := by
  ext T s
  have hs : HomOverPoint.base (u.app T s) = HomOverPoint.base (u'.app T s) :=
    congr($(hb).app T s)
  exact HomOverPoint.ext_eval hs fun S g z h ↦ he (T := T.unop) s g z h _

@[simp]
theorem homOverMap_id : hf.homOverMap p (𝟙 X) (Category.id_comp x) = 𝟙 _ := by
  ext T Q
  exact HomOverPoint.postcomp_id Q

variable {X' : Cᵒᵖ ⥤ Type v} {x' : X' ⟶ W}

@[reassoc (attr := simp)]
theorem homOverMap_comp (m : X ⟶ Y) (hm : m ≫ y = x) (m' : Y ⟶ X') (hm' : m' ≫ x' = y) :
    hf.homOverMap p m hm ≫ hf.homOverMap p m' hm' =
      hf.homOverMap p (m ≫ m') (by rw [Category.assoc, hm', hm]) := by
  ext T Q
  exact HomOverPoint.postcomp_postcomp Q m hm m' hm'

variable (p) in
/-- The presheaf of morphisms over `W` out of the fibres of `f : Z ⟶ B`, as a functor from
presheaves over `W` to presheaves over `B`. -/
@[expose, simps]
noncomputable def homOverFunctor : Over W ⥤ Over B where
  obj X := Over.mk (hf.homOverπ p X.hom)
  map m := Over.homMk (hf.homOverMap p m.left (Over.w m))

section UniversalProperty

variable {q₁ : P ⟶ Z} {q₂ : P ⟶ V} {b : V ⟶ B}

/-- Compatible points of `Z` and `V` come from a point of a pullback `V ×_B Z`. -/
private theorem exists_of_isPullback (H : IsPullback q₁ q₂ f b) {S : Cᵒᵖ} (z : Z.obj S)
    (s : V.obj S) (h : f.app _ z = b.app _ s) : ∃ t : P.obj S, q₁.app _ t = z ∧ q₂.app _ t = s :=
  Limits.Types.exists_of_isPullback (H.map ((evaluation _ _).obj S)) z s h

/-- The point of `hf.homOver p x` attached to a point `s` of `V` by a morphism
`c : V ×_B Z ⟶ X` over `W`. Its body is exposed because the base point occurs in the type of the
morphism. -/
@[expose, implicit_reducible]
noncomputable def homOverPointOfHom (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    {T : C} (s : V.obj (op T)) : hf.HomOverPoint p x T where
  base := b.app _ s
  hom := yonedaEquiv (H.lift (hf.fst _) (yoneda.map (hf.fibreSnd _) ≫ yonedaEquiv.symm s)
    (by rw [Category.assoc, yonedaEquiv_symm_naturality_right, hf.w]) ≫ c)
  app_hom := by
    rw [← yonedaEquiv_comp, Category.assoc, hc, H.lift_fst_assoc, yonedaEquiv_comp, fibreFst]

@[simp]
theorem homOverPointOfHom_base (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    {T : C} (s : V.obj (op T)) : (hf.homOverPointOfHom H c hc s).base = b.app _ s := (rfl)

/-- The value of `homOverPointOfHom` at `(g, q₁ t)` is `c t`, for each point `t` of `V ×_B Z` over
the restriction of `s` along `g`. -/
theorem homOverPointOfHom_eval (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    {T S : C} (s : V.obj (op T)) (g : S ⟶ T) (z : Z.obj (op S))
    (h : f.app _ z = B.map g.op (hf.homOverPointOfHom H c hc s).base) (t : P.obj (op S))
    (h₁ : q₁.app _ t = z) (h₂ : q₂.app _ t = V.map g.op s) :
    (hf.homOverPointOfHom H c hc s).eval g z h = c.app _ t := by
  refine (yonedaEquiv_naturality (_ ≫ c) (hf.fibreLift g z h)).trans ?_
  rw [← Category.assoc, yonedaEquiv_comp]
  congr 1
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply H.hom_ext
  · rw [Category.assoc, H.lift_fst, fibreLift, hf.lift_fst, yonedaEquiv_symm_naturality_right, h₁]
  · rw [Category.assoc, H.lift_snd, ← Category.assoc, ← Functor.map_comp, fibreLift_snd,
      yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_right, h₂]

/-- The point attached to a restricted point of `V` is the restriction of the attached point. -/
theorem homOverPointOfHom_map (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    {T S : C} (g : S ⟶ T) (s : V.obj (op T)) :
    hf.homOverPointOfHom H c hc (V.map g.op s) = (hf.homOverPointOfHom H c hc s).restrict g := by
  refine HomOverPoint.ext_eval (by simp) fun S' k z h ↦ ?_
  obtain ⟨t, h₁, h₂⟩ := exists_of_isPullback H z (V.map k.op (V.map g.op s))
    (h.trans (NatTrans.naturality_apply b k.op _).symm)
  rw [HomOverPoint.restrict_eval, hf.homOverPointOfHom_eval H c hc _ _ _ _ t h₁ h₂,
    hf.homOverPointOfHom_eval H c hc _ _ _ _ t h₁ (by simp [h₂])]

/-- The morphism `V ⟶ hf.homOver p x` over `B` corresponding to a morphism `c : V ×_B Z ⟶ X` over
`W`. -/
noncomputable def homOverCurry (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p) :
    V ⟶ hf.homOver p x where
  app T := ↾fun s ↦ hf.homOverPointOfHom H c hc (T := T.unop) s
  naturality T T' g := by
    ext s
    exact hf.homOverPointOfHom_map H c hc g.unop s

@[simp]
theorem homOverCurry_app_apply (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    {T : Cᵒᵖ} (s : V.obj T) :
    (hf.homOverCurry H c hc).app T s = hf.homOverPointOfHom H c hc (T := T.unop) s := (rfl)

@[reassoc (attr := simp)]
theorem homOverCurry_π (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p) :
    hf.homOverCurry H c hc ≫ hf.homOverπ p x = b := by
  ext T s
  exact hf.homOverPointOfHom_base H c hc (T := T.unop) s

/-- A morphism `u : V ⟶ hf.homOver p x` sends restrictions to restrictions. -/
theorem app_map_eq_restrict (u : V ⟶ hf.homOver p x) {T S : C} (g : S ⟶ T) (s : V.obj (op T)) :
    u.app _ (V.map g.op s) = HomOverPoint.restrict (u.app _ s) g :=
  NatTrans.naturality_apply u g.op s

/-- The point of `B` below the image of a point `t` of `V ×_B Z` is the image of `q₁ t`. -/
theorem app_eq_map_base (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) {T : C} (t : P.obj (op T)) :
    f.app _ (q₁.app _ t) = B.map (𝟙 T).op (HomOverPoint.base (u.app _ (q₂.app _ t))) := by
  subst hu
  rw [op_id, Functor.map_id_apply]
  exact congr($(w).app _ t)

/-- The naturality of `homOverUncurry`, on points. -/
private theorem eval_app_map (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) {T S : C} (g : S ⟶ T) (t : P.obj (op T)) :
    HomOverPoint.eval (u.app _ (q₂.app _ (P.map g.op t))) (𝟙 S) (q₁.app _ (P.map g.op t))
        (hf.app_eq_map_base w u hu _) =
      X.map g.op (HomOverPoint.eval (u.app _ (q₂.app _ t)) (𝟙 T) (q₁.app _ t)
        (hf.app_eq_map_base w u hu t)) := by
  rw [HomOverPoint.map_eval_id]
  congr 1
  · rw [← hf.app_map_eq_restrict u g (q₂.app _ t)]
    exact congrArg _ (NatTrans.naturality_apply q₂ g.op t)
  · exact NatTrans.naturality_apply q₁ g.op t

/-- The morphism `V ×_B Z ⟶ X` corresponding to a morphism `u : V ⟶ hf.homOver p x` over `B`: at
a point with components `s` and `z` it is the value of `u(s)` at `z`. -/
noncomputable def homOverUncurry (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) : P ⟶ X where
  app T := ↾fun t ↦ HomOverPoint.eval (S := T.unop) (T := T.unop) (u.app T (q₂.app T t)) (𝟙 _)
    (q₁.app T t) (hf.app_eq_map_base w u hu t)
  naturality T T' g := by
    ext t
    exact hf.eval_app_map w u hu g.unop t

theorem homOverUncurry_app_apply (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) {T : C} (t : P.obj (op T)) :
    (hf.homOverUncurry w u hu).app _ t = HomOverPoint.eval (u.app _ (q₂.app _ t)) (𝟙 _)
      (q₁.app _ t) (hf.app_eq_map_base w u hu t) := (rfl)

@[reassoc (attr := simp)]
theorem homOverUncurry_comp (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) : hf.homOverUncurry w u hu ≫ x = q₁ ≫ p := by
  ext T t
  exact HomOverPoint.app_eval _ _ _ (hf.app_eq_map_base w u hu (T := T.unop) t)

@[simp]
theorem homOverUncurry_curry (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p) :
    hf.homOverUncurry H.w (hf.homOverCurry H c hc) (hf.homOverCurry_π H c hc) = c := by
  ext T t
  exact hf.homOverPointOfHom_eval H c hc (T := T.unop) (S := T.unop) (q₂.app T t) (𝟙 _) _ _ t rfl
    (by simp)

@[simp]
theorem homOverCurry_uncurry (H : IsPullback q₁ q₂ f b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) :
    hf.homOverCurry H (hf.homOverUncurry H.w u hu) (hf.homOverUncurry_comp H.w u hu) = u := by
  refine hf.homOver_hom_ext ((hf.homOverCurry_π _ _ _).trans hu.symm) fun T S s g z h h' ↦ ?_
  have hz : f.app _ z = b.app _ (V.map g.op s) := by
    rw [NatTrans.naturality_apply, ← hu]; exact h'
  obtain ⟨t, h₁, h₂⟩ := exists_of_isPullback H z (V.map g.op s) hz
  refine (hf.homOverPointOfHom_eval H _ (hf.homOverUncurry_comp H.w u hu) s g z h t h₁ h₂).trans ?_
  exact (HomOverPoint.eval_congr ((congrArg _ h₂).trans (hf.app_map_eq_restrict u g s)) rfl h₁
    _).trans ((HomOverPoint.restrict_eval _ _ _ _ _).trans
      (HomOverPoint.eval_congr rfl (Category.id_comp g) rfl _))

/-- **The universal property of `hf.homOver p x`.** For a pullback `P = V ×_B Z`, morphisms
`V ⟶ hf.homOver p x` over `B` correspond to morphisms `V ×_B Z ⟶ X` over `W`. -/
noncomputable def homOverEquiv (H : IsPullback q₁ q₂ f b) :
    {u : V ⟶ hf.homOver p x // u ≫ hf.homOverπ p x = b} ≃ {c : P ⟶ X // c ≫ x = q₁ ≫ p} where
  toFun u := ⟨hf.homOverUncurry H.w u.val u.property, hf.homOverUncurry_comp H.w u.val u.property⟩
  invFun c := ⟨hf.homOverCurry H c.val c.property, hf.homOverCurry_π H c.val c.property⟩
  left_inv u := Subtype.ext (hf.homOverCurry_uncurry H u.val u.property)
  right_inv c := Subtype.ext (hf.homOverUncurry_curry H c.val c.property)

@[simp]
theorem homOverEquiv_apply_coe (H : IsPullback q₁ q₂ f b)
    (u : {u : V ⟶ hf.homOver p x // u ≫ hf.homOverπ p x = b}) :
    (hf.homOverEquiv H u : P ⟶ X) = hf.homOverUncurry H.w u.val u.property := (rfl)

@[simp]
theorem homOverEquiv_symm_apply_coe (H : IsPullback q₁ q₂ f b)
    (c : {c : P ⟶ X // c ≫ x = q₁ ≫ p}) :
    ((hf.homOverEquiv H).symm c : V ⟶ hf.homOver p x) =
      hf.homOverCurry H c.val c.property := (rfl)

/-- The Yoneda morphism of a point `(a, b)` lies over the Yoneda morphism of `a`. -/
@[simp]
theorem yonedaEquiv_symm_π {T : C} (Q : hf.HomOverPoint p x T) :
    (yonedaEquiv (X := T) (F := hf.homOver p x)).symm Q ≫ hf.homOverπ p x =
      yonedaEquiv.symm Q.base :=
  yonedaEquiv_symm_naturality_right _ _ _

/-- On the fibre `T ×_B Z` over the base point of a point `(a, b)`, the universal property sends
the Yoneda morphism of `(a, b)` to `b`. -/
theorem homOverUncurry_yonedaEquiv_symm {T : C} (Q : hf.HomOverPoint p x T) :
    hf.homOverUncurry (hf.w (yonedaEquiv.symm Q.base))
      ((yonedaEquiv (X := T) (F := hf.homOver p x)).symm Q) (hf.yonedaEquiv_symm_π Q) =
        yonedaEquiv.symm Q.hom := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_apply, homOverUncurry_app_apply]
  refine (HomOverPoint.eval_congr (yonedaEquiv_symm_app_apply (F := hf.homOver p x) Q _ _) rfl rfl
    _).trans ?_
  refine (Q.restrict_eval _ _ _ _).trans ?_
  exact (HomOverPoint.eval_congr rfl (by simp) rfl _).trans Q.eval_fibre

/-- Uncurrying is natural in the presheaf over `B`. -/
theorem homOverUncurry_precomp {V' P' : Cᵒᵖ ⥤ Type v} {q₁' : P' ⟶ Z} {q₂' : P' ⟶ V'}
    {b' : V' ⟶ B} (w : q₁ ≫ f = q₂ ≫ b) (w' : q₁' ≫ f = q₂' ≫ b') (k : V' ⟶ V) (l : P' ⟶ P)
    (hl₁ : l ≫ q₁ = q₁') (hl₂ : l ≫ q₂ = q₂' ≫ k) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) (hu' : (k ≫ u) ≫ hf.homOverπ p x = b') :
    hf.homOverUncurry w' (k ≫ u) hu' = l ≫ hf.homOverUncurry w u hu := by
  subst hl₁
  ext T t
  exact HomOverPoint.eval_congr (congrArg (u.app T) congr($(hl₂).app T t)).symm rfl rfl _

/-- Uncurrying is natural in the presheaf over `W`. -/
theorem homOverUncurry_postcomp (w : q₁ ≫ f = q₂ ≫ b) (u : V ⟶ hf.homOver p x)
    (hu : u ≫ hf.homOverπ p x = b) (m : X ⟶ Y) (hm : m ≫ y = x) :
    hf.homOverUncurry w (u ≫ hf.homOverMap p m hm) (by simp [hu]) =
      hf.homOverUncurry w u hu ≫ m := by
  ext T t
  exact HomOverPoint.postcomp_eval _ _ _ m hm _

/-- Currying is natural in the presheaf over `W`. -/
theorem homOverCurry_postcomp (H : IsPullback q₁ q₂ f b) (c : P ⟶ X) (hc : c ≫ x = q₁ ≫ p)
    (m : X ⟶ Y) (hm : m ≫ y = x) :
    hf.homOverCurry H (c ≫ m) (by rw [Category.assoc, hm, hc]) =
      hf.homOverCurry H c hc ≫ hf.homOverMap p m hm := by
  rw [← hf.homOverCurry_uncurry H (hf.homOverCurry H c hc ≫ hf.homOverMap p m hm) (by simp)]
  congr 1
  rw [homOverUncurry_postcomp _ _ _ (hf.homOverCurry_π H c hc), homOverUncurry_curry]

variable (p) in
/-- Base change along the representable morphism `f : Z ⟶ B`, regarded over `W` through
`p : Z ⟶ W`, is left adjoint to `hf.homOverFunctor p`. -/
noncomputable def homOverAdjunction : Over.pullback f ⋙ Over.map p ⊣ hf.homOverFunctor p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V _ ↦
        { toFun := fun c ↦ Over.homMk (hf.homOverCurry (IsPullback.of_hasPullback V.hom f).flip
            c.left (Over.w c)) (hf.homOverCurry_π _ _ _)
          invFun := fun u ↦ Over.homMk (hf.homOverUncurry (IsPullback.of_hasPullback V.hom f).flip.w
            u.left (Over.w u)) (hf.homOverUncurry_comp _ _ _)
          left_inv := fun c ↦ Over.OverMorphism.ext <|
            hf.homOverUncurry_curry (IsPullback.of_hasPullback V.hom f).flip c.left (Over.w c)
          right_inv := fun u ↦ Over.OverMorphism.ext <|
            hf.homOverCurry_uncurry (IsPullback.of_hasPullback V.hom f).flip u.left (Over.w u) }
      homEquiv_naturality_left_symm := fun k u ↦ Over.OverMorphism.ext <|
        hf.homOverUncurry_precomp (IsPullback.of_hasPullback _ f).flip.w
          (IsPullback.of_hasPullback _ f).flip.w k.left _ (pullback.lift_snd _ _ _)
          (pullback.lift_fst _ _ _) u.left (Over.w u) (Over.w (k ≫ u))
      homEquiv_naturality_right := fun c m ↦ Over.OverMorphism.ext <|
        hf.homOverCurry_postcomp _ c.left (Over.w c) m.left (Over.w m) }

/-- Morphisms into `hf.homOver p x` over `B` agree if the corresponding morphisms out of a pullback
`V ×_B Z` agree. -/
theorem homOverUncurry_injective (H : IsPullback q₁ q₂ f b) {u u' : V ⟶ hf.homOver p x}
    (hu : u ≫ hf.homOverπ p x = b) (hu' : u' ≫ hf.homOverπ p x = b)
    (h : hf.homOverUncurry H.w u hu = hf.homOverUncurry H.w u' hu') : u = u' :=
  congrArg Subtype.val ((hf.homOverEquiv H).injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩)
    (Subtype.ext h))

variable (p) in
/-- The adjunction sends a morphism out of `V ×_B Z` to its curried form. -/
theorem homOverAdjunction_homEquiv_apply_left (V : Over B) (X : Over W)
    (c : (Over.pullback f ⋙ Over.map p).obj V ⟶ X) :
    ((hf.homOverAdjunction p).homEquiv V X c).left =
      hf.homOverCurry (IsPullback.of_hasPullback V.hom f).flip c.left (Over.w c) := by
  rw [homOverAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl -- the hom equivalence of the adjunction is constructed from this map

variable (p) in
/-- The inverse of the adjunction sends a morphism into `hf.homOver p x` to its uncurried form. -/
theorem homOverAdjunction_homEquiv_symm_apply_left (V : Over B) (X : Over W)
    (u : V ⟶ (hf.homOverFunctor p).obj X) :
    (((hf.homOverAdjunction p).homEquiv V X).symm u).left =
      hf.homOverUncurry (IsPullback.of_hasPullback V.hom f).flip.w u.left (Over.w u) := by
  rw [homOverAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl -- the hom equivalence of the adjunction is constructed from this map

/-- If `x : X ⟶ W` is a monomorphism, a pair `(a, b)` is determined by `a`. -/
instance mono_homOverπ [Mono x] : Mono (hf.homOverπ p x) where
  right_cancellation u u' h := by
    refine hf.homOverUncurry_injective (IsPullback.of_hasPullback _ f).flip rfl h.symm ?_
    rw [← cancel_mono x, homOverUncurry_comp, homOverUncurry_comp]

/-- If `x : X ⟶ W` is an isomorphism, so is the projection of `hf.homOver p x` to `B`: the only
morphism `T ×_B Z ⟶ X` over `W` is `pr_Z ≫ p ≫ x⁻¹`. -/
instance isIso_homOverπ [IsIso x] : IsIso (hf.homOverπ p x) := by
  have h := hf.homOverCurry_π (IsPullback.of_hasPullback (𝟙 B) f).flip
    (p := p) (x := x) (pullback.snd (𝟙 B) f ≫ p ≫ CategoryTheory.inv x) (by simp)
  exact ⟨_, by rw [← cancel_mono (hf.homOverπ p x), Category.assoc, h]; simp, h⟩

/-- When `f` is the identity of `B`, the fibres of `f` are the test objects, so the presheaf of
pairs `(a, b)` is the fibre product of `x : X ⟶ W` and `p : B ⟶ W`. -/
theorem isPullback_homOver_id (h : yoneda.relativelyRepresentable (𝟙 B)) (p : B ⟶ W) (x : X ⟶ W) :
    IsPullback (h.homOverUncurry (IsPullback.id_vert (h.homOverπ p x)).w (𝟙 _)
      (Category.id_comp _)) (h.homOverπ p x) x p := by
  have key {V : Cᵒᵖ ⥤ Type v} (t : V ⟶ B) (l : V ⟶ h.homOver p x) (hl : l ≫ h.homOverπ p x = t) :
      h.homOverUncurry (IsPullback.id_vert t).w l hl =
        l ≫ h.homOverUncurry (IsPullback.id_vert (h.homOverπ p x)).w (𝟙 _)
          (Category.id_comp _) := by
    subst hl
    simpa using h.homOverUncurry_precomp (IsPullback.id_vert (h.homOverπ p x)).w
      (IsPullback.id_vert (l ≫ h.homOverπ p x)).w l l rfl (by simp) (𝟙 _) (Category.id_comp _)
      (by simp)
  refine ⟨⟨homOverUncurry_comp ..⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ h.homOverCurry (IsPullback.id_vert s.snd) s.fst s.condition) (fun s ↦ ?_)
    (fun s ↦ homOverCurry_π ..) fun s l h₁ h₂ ↦ ?_⟩⟩
  · rw [← key s.snd _ (homOverCurry_π ..), homOverUncurry_curry]
  · refine h.homOverUncurry_injective (IsPullback.id_vert s.snd) h₂ (homOverCurry_π ..) ?_
    rw [key _ _ h₂, h₁, homOverUncurry_curry]

end UniversalProperty

section Transfer

variable {Z' B' W' : Cᵒᵖ ⥤ Type v} {f' : Z' ⟶ B'} (hf' : yoneda.relativelyRepresentable f')
  {g : Z' ⟶ Z} {β : B' ⟶ B} (H : IsPullback g f' f β) {p' : Z' ⟶ W'} {x' : X' ⟶ W'}
  {q : W' ⟶ W} (hp : p' ≫ q = g ≫ p) {r : X' ⟶ X} (hr : r ≫ x = x' ≫ q)

/-- Let `f'` be the base change of `f` along `β : B' ⟶ B`. A morphism `r : X' ⟶ X` compatible with
`q : W' ⟶ W` induces a morphism `hf'.homOver p' x' ⟶ hf.homOver p x` over `β`, sending a pair
`(a', b')` to `(β a', b' ≫ r)`, where the fibres of `f'` over `a'` and of `f` over `β a'` are
identified. See `homOverUncurry_transfer`. -/
noncomputable def homOverTransfer : hf'.homOver p' x' ⟶ hf.homOver p x :=
  hf.homOverCurry
    ((IsPullback.of_hasPullback (hf'.homOverπ p' x') f').flip.paste_horiz H)
    (hf'.homOverUncurry (IsPullback.of_hasPullback (hf'.homOverπ p' x') f').flip.w (𝟙 _)
      (Category.id_comp _) ≫ r)
    (by simp only [Category.assoc, hr, homOverUncurry_comp_assoc, hp])

@[reassoc (attr := simp)]
theorem homOverTransfer_π :
    hf.homOverTransfer hf' H hp hr ≫ hf.homOverπ p x = hf'.homOverπ p' x' ≫ β :=
  hf.homOverCurry_π _ _ _

variable {q₁ : P ⟶ Z'} {q₂ : P ⟶ V} {b : V ⟶ B'}

/-- On the level of morphisms `V ×_{B'} Z' ⟶ X'`, the morphism `homOverTransfer` is
postcomposition with `r : X' ⟶ X`. -/
theorem homOverUncurry_transfer (w : q₁ ≫ f' = q₂ ≫ b) (u : V ⟶ hf'.homOver p' x')
    (hu : u ≫ hf'.homOverπ p' x' = b) :
    hf.homOverUncurry (q₁ := q₁ ≫ g) (q₂ := q₂) (b := b ≫ β)
        (by rw [Category.assoc, H.w, reassoc_of% w])
        (u ≫ hf.homOverTransfer hf' H hp hr)
        (by rw [Category.assoc, homOverTransfer_π, reassoc_of% hu]) =
      hf'.homOverUncurry w u hu ≫ r := by
  have H' := (IsPullback.of_hasPullback (hf'.homOverπ p' x') f').flip
  have hl : q₁ ≫ f' = (q₂ ≫ u) ≫ hf'.homOverπ p' x' := by rw [Category.assoc, hu, w]
  rw [hf.homOverUncurry_precomp (H'.paste_horiz H).w _ u (H'.lift q₁ (q₂ ≫ u) hl) (by simp)
    (by simp) _ (hf.homOverTransfer_π hf' H hp hr)]
  refine (congrArg (_ ≫ ·) (hf.homOverUncurry_curry (H'.paste_horiz H) _ _)).trans ?_
  rw [← Category.assoc, ← hf'.homOverUncurry_precomp H'.w w u _ (by simp) (by simp) _
    (Category.id_comp _) (by simp [hu])]
  simp

/-- Transfer is natural with respect to postcomposition. -/
@[reassoc]
theorem homOverMap_transfer {Y' : Cᵒᵖ ⥤ Type v} {y' : Y' ⟶ W'} {r' : Y' ⟶ Y}
    (hr' : r' ≫ y = y' ≫ q) (m : X ⟶ Y) (hm : m ≫ y = x) (m' : X' ⟶ Y') (hm' : m' ≫ y' = x')
    (h : m' ≫ r' = r ≫ m) :
    hf'.homOverMap p' m' hm' ≫ hf.homOverTransfer hf' H hp hr' =
      hf.homOverTransfer hf' H hp hr ≫ hf.homOverMap p m hm := by
  have H' := (IsPullback.of_hasPullback (hf'.homOverπ p' x') f').flip
  refine hf.homOverUncurry_injective (H'.paste_horiz H) (by simp) (by simp) ?_
  have e₁ := hf.homOverUncurry_transfer hf' H hp hr' H'.w (hf'.homOverMap p' m' hm') (by simp)
  have e₂ := hf'.homOverUncurry_postcomp H'.w (𝟙 _) (Category.id_comp _) m' hm'
  have e₃ := hf.homOverUncurry_transfer hf' H hp hr H'.w (𝟙 _) (Category.id_comp _)
  simp only [Category.id_comp] at e₂ e₃
  rw [e₁, e₂, Category.assoc, h, ← Category.assoc, ← e₃,
    hf.homOverUncurry_postcomp _ _ (hf.homOverTransfer_π hf' H hp hr)]

/-- Transfer along identities is the identity. -/
@[simp]
theorem homOverTransfer_id :
    hf.homOverTransfer hf (IsPullback.id_horiz f) (β := 𝟙 B) (q := 𝟙 W) (r := 𝟙 X)
      ((Category.comp_id p).trans (Category.id_comp p).symm)
      ((Category.id_comp x).trans (Category.comp_id x).symm) = 𝟙 _ := by
  have H' := (IsPullback.of_hasPullback (hf.homOverπ p x) f).flip
  refine hf.homOverUncurry_injective H' (by simp) (by simp) ?_
  simpa using hf.homOverUncurry_transfer hf (IsPullback.id_horiz f) (β := 𝟙 B) (q := 𝟙 W)
    (p := p) (x := x) (r := 𝟙 X) (by simp) (by simp) H'.w (𝟙 _) (Category.id_comp _)

/-- Transfer along two successive base changes is transfer along the composite base change. -/
@[reassoc]
theorem homOverTransfer_comp {Z'' B'' W'' X'' : Cᵒᵖ ⥤ Type v} {f'' : Z'' ⟶ B''}
    (hf'' : yoneda.relativelyRepresentable f'') {g' : Z'' ⟶ Z'} {β' : B'' ⟶ B'}
    (H₂ : IsPullback g' f'' f' β') {p'' : Z'' ⟶ W''} {x'' : X'' ⟶ W''} {q' : W'' ⟶ W'}
    (hp' : p'' ≫ q' = g' ≫ p') {r' : X'' ⟶ X'} (hr' : r' ≫ x' = x'' ≫ q') :
    hf'.homOverTransfer hf'' H₂ hp' hr' ≫ hf.homOverTransfer hf' H hp hr =
      hf.homOverTransfer hf'' (H₂.paste_horiz H) (p' := p'') (q := q' ≫ q) (r := r' ≫ r)
        (by rw [reassoc_of% hp', hp, Category.assoc])
        (by rw [Category.assoc, hr, reassoc_of% hr']) := by
  have H' := (IsPullback.of_hasPullback (hf''.homOverπ p'' x'') f'').flip
  refine hf.homOverUncurry_injective (H'.paste_horiz (H₂.paste_horiz H)) (by simp) (by simp) ?_
  have e₁ := hf.homOverUncurry_transfer hf'' (H₂.paste_horiz H) (p := p) (x := x) (p' := p'')
    (x' := x'') (q := q' ≫ q) (r := r' ≫ r) (by rw [reassoc_of% hp', hp, Category.assoc])
    (by rw [Category.assoc, hr, reassoc_of% hr']) H'.w (𝟙 _) (Category.id_comp _)
  have e₂ := hf.homOverUncurry_transfer hf' H hp hr (H'.paste_horiz H₂).w
    (hf'.homOverTransfer hf'' H₂ hp' hr') (by simp)
  have e₃ := hf'.homOverUncurry_transfer hf'' H₂ hp' hr' H'.w (𝟙 _) (Category.id_comp _)
  simp only [Category.id_comp] at e₁ e₃
  rw [e₁]
  simp only [e₃, Category.assoc] at e₂ ⊢
  exact e₂

/-- The existence and uniqueness of lifts in the square of `isPullback_homOverTransfer`. -/
private theorem existsUnique_homOverTransfer (HX : IsPullback r x' x q)
    (s : V ⟶ hf.homOver p x) (t : V ⟶ B') (hst : s ≫ hf.homOverπ p x = t ≫ β) :
    ∃! l : V ⟶ hf'.homOver p' x',
      l ≫ hf.homOverTransfer hf' H hp HX.w = s ∧ l ≫ hf'.homOverπ p' x' = t := by
  have H' := (IsPullback.of_hasPullback t f').flip
  have hs := hf.homOverUncurry_comp (H'.paste_horiz H).w s hst
  rw [Category.assoc, ← hp, ← Category.assoc] at hs
  refine ⟨hf'.homOverCurry H' (HX.lift _ _ hs) (HX.lift_snd _ _ _), ⟨?_, homOverCurry_π ..⟩, ?_⟩
  · refine hf.homOverUncurry_injective (H'.paste_horiz H) (by simp) hst ?_
    rw [hf.homOverUncurry_transfer hf' H hp HX.w H'.w _ (homOverCurry_π ..), homOverUncurry_curry,
      HX.lift_fst]
  · rintro l ⟨rfl, rfl⟩
    refine hf'.homOverUncurry_injective H' rfl (homOverCurry_π ..) ?_
    rw [homOverUncurry_curry]
    apply HX.hom_ext
    · rw [HX.lift_fst, hf.homOverUncurry_transfer hf' H hp HX.w H'.w _ rfl]
    · rw [HX.lift_snd, homOverUncurry_comp]

/-- **Base change.** Let `f'` be the base change of `f` along `β : B' ⟶ B`, and let `x'` be the
base change of `x` along `q : W' ⟶ W`. Then `hf'.homOver p' x'` is the base change of
`hf.homOver p x` along `β`. -/
theorem isPullback_homOverTransfer (HX : IsPullback r x' x q) :
    IsPullback (hf.homOverTransfer hf' H hp HX.w) (hf'.homOverπ p' x') (hf.homOverπ p x) β := by
  have h (s : PullbackCone (hf.homOverπ p x) β) :=
    hf.existsUnique_homOverTransfer hf' H hp HX s.fst s.snd s.condition
  exact ⟨⟨homOverTransfer_π ..⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (h s).choose)
    (fun s ↦ (h s).choose_spec.1.1) (fun s ↦ (h s).choose_spec.1.2)
    fun s l h₁ h₂ ↦ (h s).choose_spec.2 l ⟨h₁, h₂⟩⟩⟩

end Transfer

end CategoryTheory.Functor.relativelyRepresentable
