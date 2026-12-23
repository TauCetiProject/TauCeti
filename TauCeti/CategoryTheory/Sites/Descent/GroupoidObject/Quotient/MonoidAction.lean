/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Cocycle
public import TauCeti.CategoryTheory.Sites.Descent.MonoidAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.MonoidAction

/-!
# The action of a presheaf of monoids on a quotient stack

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets, and `M` a presheaf of
monoids acting on `G`. Then `M` acts on the quotient stack `[X/R]`: a section `c` of `M` over `U`
sends the object with sections `x i` of `X` along a covering family of `U` and transition arrows
`r a b` to the object with sections `c • x i` and transition arrows `c • r a b` along the same
family, and a morphism with arrows `r a b` to the one with arrows `c • r a b`. The unit,
multiplication and restriction isomorphisms of the action are given by identity arrows between equal
local sections.

For each section `c` of `M`, `c • π x` is isomorphic to `π (c • x)`, naturally in the section `x`
of the groupoid of `G`, where `π` is the projection from the prestack of `G` to `[X/R]`; the
compatibility of these isomorphisms with the unit, multiplication and restriction isomorphisms of
the actions is not proved here. If a section `z` of `M` contracts `G` to a section `x₀` of `X`, then
it contracts `[X/R]` to the image of `x₀`. For example, the zero
of the affine line contracts the quotient stack of a cone by a vector bundle to its vertex.

## Main declarations

* `TauCeti.Stack.quotient.monoidAction J α`: the action on the quotient stack induced by an action
  `α` of a presheaf of monoids on a groupoid object.
* `TauCeti.Stack.quotient.toObjFunctorSmulIso`: for each `c`, the projection to the quotient stack
  commutes with `c • -` up to a natural isomorphism.
* `TauCeti.Stack.quotient.contractIso`: the quotient stack is contracted by a section which
  contracts the groupoid object.
-/

public noncomputable section

universe t w' w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

open Stackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {M : Cᵒᵖ ⥤ MonCat.{t}} {G : GroupoidObject.{w} C}
  [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] (α : GroupoidObject.MonoidAction M G)
  {U V : C}

namespace smul

omit [HasPullbacks C] in
private lemma map_map (M : Cᵒᵖ ⥤ MonCat.{t}) {T : C} (g : T ⟶ V) (q : V ⟶ U) (c : M.obj (op U)) :
    M.map g.op (M.map q.op c) = M.map (g ≫ q).op c := by
  simp

variable {J}

/-- The object `c • A` of the quotient stack: its covering family is that of `A`, and its sections
and transition arrows are those of `A` multiplied by the restrictions of `c`. -/
abbrev obj (c : M.obj (op U)) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U :=
  ofCocycle A.f A.mem (fun i ↦ α.smulX (M.map (A.f i).op c) (sec A i))
    (fun _ i _ a b h ↦ α.smulR (M.map (a ≫ A.f i).op c) (transition A a b h))
    (fun T i j a b h ↦ by rw [α.s_smulR, s_transition, α.map_smulX, map_map])
    (fun T i j a b h ↦ by rw [α.t_smulR, t_transition, α.map_smulX, map_map, h])
    (fun T i j a b h T' g ↦ by
      rw [α.map_smulR, map_transition, map_map]
      simp only [Category.assoc])
    (fun T i a ↦ by rw [transition_self, α.smulR_e, α.map_smulX, map_map])
    (fun T i j k a b b' h h' ↦ by
      simp only [← h]
      rw [← α.smulR_c _ _ _ (by simp), c_transition_transition])

variable (c : M.obj (op U)) {A B D : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U}

omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
/-- The sections of `c • A` are the products of the restrictions of `c` with the sections of `A`. -/
lemma sec_obj (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (i : A.ι) :
    sec (obj α c A) i = α.smulX (M.map (A.f i).op c) (sec A i) :=
  sec_ofCocycle _ _ _ _ _ _ _ _ _ _

omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
/-- The restriction along `x` of a section of `c • A` is the product of the restriction of `c` with
the restriction of the section of `A`. -/
private lemma map_sec_obj (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) ⦃T : C⦄ ⦃i : A.ι⦄
    (x : T ⟶ A.X i) :
    G.X.map x.op (sec (obj α c A) i) =
      α.smulX (M.map (x ≫ A.f i).op c) (G.X.map x.op (sec A i)) := by
  rw [sec_obj, α.map_smulX, map_map]

/-- The morphism `c • φ : c • A ⟶ c • B`, whose arrows are those of `φ` multiplied by the
restrictions of `c`. -/
def map (φ : A ⟶ B) : obj α c A ⟶ obj α c B :=
  homOfArrow (fun _ i _ a b h ↦ α.smulR (M.map (a ≫ A.f i).op c) (arrow φ a b h))
    (fun T i j a b h ↦ by rw [α.s_smulR, s_arrow]; exact (map_sec_obj α c A a).symm)
    (fun T i j a b h ↦ by rw [α.t_smulR, t_arrow, h]; exact (map_sec_obj α c B b).symm)
    (fun T i j a b h T' g ↦ by
      rw [α.map_smulR, map_arrow, map_map]
      simp only [Category.assoc])
    (fun T i i' j j' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle, ← h, ← ha]
      rw [← α.smulR_c _ _ _ (by simp), c_transition_arrow, ← α.smulR_c _ _ _ (by simp),
        c_arrow_transition])

/-- The arrows of `c • φ` are the products of the restrictions of `c` with the arrows of `φ`. -/
@[simp]
lemma arrow_map (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j) :
    arrow (map α c φ) a b h = α.smulR (M.map (a ≫ A.f i).op c) (arrow φ a b h) := by
  rw [map, arrow_homOfArrow]

/-- The endofunctor `A ↦ c • A` of the fibre of the quotient stack over `U`. It is exposed because
the statement of `functor_map` uses that its value on an object `A` is `obj α c A`. -/
@[expose]
def functor : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U ⥤
    Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U where
  obj := obj α c
  map := map α c
  map_id A := hom_ext_arrow fun T i j a b h ↦ by
    rw [arrow_map, arrow_id, arrow_id, transition_ofCocycle]
  map_comp φ ψ := eq_comp_of_arrow fun T i j k a b d h h' ↦ by
    simp only [arrow_map, arrow_comp φ ψ a b d h h', α.smulR_c, h]

/-- The value of `functor α c` on an object. -/
@[simp]
lemma functor_obj (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    (functor α c).obj A = obj α c A :=
  (rfl)

/-- The value of `functor α c` on a morphism. -/
@[simp]
lemma functor_map (φ : A ⟶ B) : (functor α c).map φ = map α c φ :=
  (rfl)

/-- The morphism `1 • A ⟶ A` given by identity arrows between equal local sections. -/
def oneHom (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hc : c = 1) :
    obj α c A ⟶ A :=
  homOfArrow (fun _ _ _ a b h ↦ transition A a b h)
    (fun T i j a b h ↦ by simp [hc])
    (fun T i j a b h ↦ by simp)
    (fun T i j a b h T' g ↦ by simp)
    (fun T i i' j j' a a' b b' h h' ha hb ↦ by
      simp only [transition_ofCocycle, hc, _root_.map_one, α.one_smulR, c_transition_transition])

/-- The arrows of `oneHom` are the transition arrows of `A`. -/
@[simp]
lemma arrow_oneHom (hc : c = 1) ⦃T : C⦄ ⦃i j : A.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ A.X j)
    (h : a ≫ A.f i = b ≫ A.f j) : arrow (oneHom α c A hc) a b h = transition A a b h := by
  rw [oneHom, arrow_homOfArrow]

/-- The morphism `(a * b) • A ⟶ a • (b • A)` given by identity arrows between equal local
sections. -/
def mulHom (a b : M.obj (op U)) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)
    (hc : c = a * b) : obj α c A ⟶ obj α a (obj α b A) :=
  homOfArrow (fun _ i _ x y h ↦ α.smulR (M.map (x ≫ A.f i).op c) (transition A x y h))
    (fun T i j x y h ↦ by rw [α.s_smulR, s_transition]; exact (map_sec_obj α c A x).symm)
    (fun T i j x y h ↦ by
      rw [α.t_smulR, t_transition, sec_ofCocycle, sec_ofCocycle, α.map_smulX, α.map_smulX,
        map_map, map_map, h, hc, _root_.map_mul, α.mul_smulX])
    (fun T i j x y h T' g ↦ by
      rw [α.map_smulR, map_transition, map_map]
      simp only [Category.assoc])
    (fun T i i' j j' x x' y y' h h' hx hy ↦ by
      simp only [transition_ofCocycle, ← h, ← hx, hc, _root_.map_mul, α.mul_smulR]
      rw [← α.smulR_c _ _ _ (by simp), ← α.smulR_c _ _ _ (by simp), c_transition_transition,
        ← α.smulR_c _ _ _ (by simp), ← α.smulR_c _ _ _ (by simp), c_transition_transition])

/-- The arrows of `mulHom` are the transition arrows of `(a * b) • A`. -/
@[simp]
lemma arrow_mulHom (a b : M.obj (op U)) (hc : c = a * b) ⦃T : C⦄ ⦃i j : A.ι⦄ (x : T ⟶ A.X i)
    (y : T ⟶ A.X j) (h : x ≫ A.f i = y ≫ A.f j) :
    arrow (mulHom α c a b A hc) x y h =
      α.smulR (M.map (x ≫ A.f i).op c) (transition A x y h) := by
  rw [mulHom, arrow_homOfArrow]

/-- If `d` is the restriction of `c` along `q`, then `c` and `d` have the same restriction to a
local section of a pullback along `q`. -/
private lemma map_snd_eq {T W : C} {f : W ⟶ U} {q : V ⟶ U} {d : M.obj (op V)}
    (hd : d = M.map q.op c) (x : T ⟶ pullback f q) :
    M.map (x ≫ pullback.snd f q).op d = M.map ((x ≫ pullback.fst f q) ≫ f).op c := by
  rw [hd, map_map]
  simp only [Category.assoc, pullback.condition]

omit [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
/-- The restriction along `x` of a section of `(c • A)|_V` is the product of the restriction of
`d = c|_V` with the restriction of the section of `A|_V`. -/
private lemma map_sec_pullObj_obj (q : V ⟶ U) (d : M.obj (op V))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hd : d = M.map q.op c)
    ⦃T : C⦄ ⦃i : A.ι⦄ (x : T ⟶ pullback (A.f i) q) :
    G.X.map x.op (sec (Obj.pullObj q (obj α c A)) i) =
      α.smulX (M.map (x ≫ pullback.snd (A.f i) q).op d)
        (G.X.map x.op (sec (Obj.pullObj q A) i)) := by
  rw [map_snd_eq c hd x, sec_pullObj, sec_pullObj, sec_obj]
  simp only [α.map_smulX, map_map, Category.assoc]

/-- The morphism `(c • A)|_V ⟶ c|_V • A|_V` given by identity arrows between equal local
sections. -/
def resHom (q : V ⟶ U) (d : M.obj (op V))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hd : d = M.map q.op c) :
    Obj.pullObj q (obj α c A) ⟶ obj α d (Obj.pullObj q A) :=
  homOfArrow (fun _ i _ x y h ↦ α.smulR (M.map (x ≫ pullback.snd (A.f i) q).op d)
      (transition (Obj.pullObj q A) x y h))
    (fun T i j x y h ↦ by
      rw [α.s_smulR, s_transition, map_sec_pullObj_obj α c q d A hd])
    (fun T i j x y h ↦ by
      rw [α.t_smulR, t_transition, h]
      exact (map_sec_obj α d (Obj.pullObj q A) y).symm)
    (fun T i j x y h T' g ↦ by
      rw [α.map_smulR, map_transition, map_map]
      simp only [Category.assoc])
    (fun T i i' j j' x x' y y' h h' hx hy ↦ by
      have ht : transition (Obj.pullObj q (obj α c A)) x x' hx =
          α.smulR (M.map (x ≫ pullback.snd (A.f i) q).op d)
            (transition (Obj.pullObj q A) x x' hx) := by
        rw [transition_pullObj, transition_pullObj, map_snd_eq (f := A.f i) c hd x]
        exact transition_ofCocycle _ _ _ _ _ _ _ _ _ _ _ _
      simp only [ht, transition_ofCocycle, ← h, ← hx]
      rw [← α.smulR_c _ _ _ (by simp),
        ← α.smulR_c _ _ _ (by simp), c_transition_transition, c_transition_transition])

/-- The arrows of `resHom` are the transition arrows of `c|_V • A|_V`. -/
@[simp]
lemma arrow_resHom (q : V ⟶ U) (d : M.obj (op V)) (hd : d = M.map q.op c) ⦃T : C⦄ ⦃i j : A.ι⦄
    (x : T ⟶ pullback (A.f i) q) (y : T ⟶ pullback (A.f j) q)
    (h : x ≫ pullback.snd _ _ = y ≫ pullback.snd _ _) :
    arrow (resHom α c q d A hd) x y h = α.smulR (M.map (x ≫ pullback.snd (A.f i) q).op d)
      (transition (Obj.pullObj q A) x y h) := by
  rw [resHom, arrow_homOfArrow]

/-! ### Naturality and coherence

At equal local sections, the arrows of the isomorphisms above are identity arrows, so composites
with them are computed by `arrow_comp_of_left` and `arrow_comp_of_right`. -/

private lemma arrow_oneHom_self (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)
    (hc : c = 1) ⦃T : C⦄ ⦃i : A.ι⦄ (x : T ⟶ A.X i) :
    arrow (oneHom α c A hc) x x rfl =
      G.e.app _ (G.X.map x.op (sec (obj α c A) i)) := by
  simp [hc]

private lemma arrow_mulHom_self (a b : M.obj (op U))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hc : c = a * b)
    ⦃T : C⦄ ⦃i : A.ι⦄ (x : T ⟶ A.X i) :
    arrow (mulHom α c a b A hc) x x rfl =
      G.e.app _ (G.X.map x.op (sec (obj α c A) i)) := by
  rw [arrow_mulHom, transition_self, α.smulR_e, map_sec_obj]

private lemma arrow_resHom_self (q : V ⟶ U) (d : M.obj (op V))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)
    (hd : d = M.map q.op c) ⦃T : C⦄ ⦃i : A.ι⦄ (x : T ⟶ pullback (A.f i) q) :
    arrow (resHom α c q d A hd) x x rfl =
      G.e.app _ (G.X.map x.op (sec (Obj.pullObj q (obj α c A)) i)) := by
  rw [arrow_resHom, transition_self, α.smulR_e, map_sec_pullObj_obj α c q d A hd]

private lemma map_comp_oneHom (hc : c = 1) (φ : A ⟶ B) :
    map α c φ ≫ oneHom α c B hc = oneHom α c A hc ≫ φ :=
  hom_ext_arrow fun T i j x y h ↦ by
    rw [arrow_comp_of_right (map α c φ) (oneHom α c B hc) x y y h rfl
        (arrow_oneHom_self α c B hc y),
      arrow_comp_of_left (oneHom α c A hc) φ x x y rfl h (arrow_oneHom_self α c A hc x),
      arrow_map, hc, _root_.map_one, α.one_smulR]

private lemma map_comp_mulHom (a b : M.obj (op U)) (hc : c = a * b) (φ : A ⟶ B) :
    map α c φ ≫ mulHom α c a b B hc = mulHom α c a b A hc ≫ map α a (map α b φ) :=
  hom_ext_arrow fun T i j x y h ↦ by
    rw [arrow_comp_of_right (map α c φ) (mulHom α c a b B hc) x y y h rfl
        (arrow_mulHom_self α c a b B hc y),
      arrow_comp_of_left (mulHom α c a b A hc) (map α a (map α b φ)) x x y rfl h
        (arrow_mulHom_self α c a b A hc x), arrow_map, arrow_map, arrow_map, hc, _root_.map_mul,
      α.mul_smulR]

private lemma pullFunctor_map_comp_resHom (q : V ⟶ U) (d : M.obj (op V)) (hd : d = M.map q.op c)
    (φ : A ⟶ B) :
    (Obj.pullFunctor J _ q).map (map α c φ) ≫ resHom α c q d B hd =
      resHom α c q d A hd ≫ map α d ((Obj.pullFunctor J _ q).map φ) :=
  hom_ext_arrow fun T i j x y h ↦ by
    rw [arrow_comp_of_right ((Obj.pullFunctor J _ q).map (map α c φ)) (resHom α c q d B hd) x y y h
        rfl (arrow_resHom_self α c q d B hd y),
      arrow_comp_of_left (resHom α c q d A hd) (map α d ((Obj.pullFunctor J _ q).map φ)) x x y rfl h
        (arrow_resHom_self α c q d A hd x), arrow_map, arrow_pullFunctor_map q φ x y h,
      arrow_pullFunctor_map q (map α c φ) x y h, arrow_map,
      map_snd_eq (f := A.f i) c hd x]

private lemma mulHom_assoc (a b ab bc : M.obj (op U)) {c abc : M.obj (op U)} (hab : ab = a * b)
    (hbc : bc = b * c) (h : abc = ab * c) (h' : abc = a * bc)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    mulHom α abc ab c A h ≫ mulHom α ab a b (obj α c A) hab =
      mulHom α abc a bc A h' ≫ map α a (mulHom α bc b c A hbc) :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left (mulHom α abc ab c A h) (mulHom α ab a b (obj α c A) hab) x x y rfl hxy
        (arrow_mulHom_self _ _ _ _ _ _ _),
      arrow_comp_of_left (mulHom α abc a bc A h') (map α a (mulHom α bc b c A hbc)) x x y rfl hxy
        (arrow_mulHom_self _ _ _ _ _ _ _)]
    simp only [arrow_map, arrow_mulHom, transition_ofCocycle, hab, hbc, _root_.map_mul, α.mul_smulR]

private lemma mulHom_comp_oneHom (a : M.obj (op U)) (ha : a = 1) (h : c = a * c)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    mulHom α c a c A h ≫ oneHom α a (obj α c A) ha = 𝟙 _ :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left (mulHom α c a c A h) (oneHom α a (obj α c A) ha) x x y rfl hxy
      (arrow_mulHom_self _ _ _ _ _ _ _), arrow_id, arrow_oneHom]

private lemma mulHom_comp_map_oneHom (a : M.obj (op U)) (ha : a = 1) (h : c = c * a)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    mulHom α c c a A h ≫ map α c (oneHom α a A ha) = 𝟙 _ :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left (mulHom α c c a A h) (map α c (oneHom α a A ha)) x x y rfl hxy
      (arrow_mulHom_self _ _ _ _ _ _ _), arrow_id, arrow_map, arrow_oneHom, transition_ofCocycle]

private lemma resHom_id (h : c = M.map (𝟙 U).op c)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    resHom α c (𝟙 U) c A h ≫ map α c ((Obj.pullFunctorId J _ U).hom.app A) =
      (Obj.pullFunctorId J _ U).hom.app (obj α c A) :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left (resHom α c (𝟙 U) c A h) (map α c ((Obj.pullFunctorId J _ U).hom.app A))
        x x y rfl hxy (arrow_resHom_self _ _ _ _ _ _ _), arrow_map,
      arrow_pullFunctorId_hom_app A x y hxy,
      arrow_pullFunctorId_hom_app (obj α c A) x y hxy, transition_ofCocycle]
    simp only [Category.assoc, pullback.condition, Category.comp_id]

private lemma resHom_comp {W : C} (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (hgf : g ≫ f = gf)
    (d : M.obj (op V)) (e : M.obj (op W)) (hd : d = M.map f.op c) (he : e = M.map g.op d)
    (h : e = M.map gf.op c) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    (Obj.pullFunctorComp J _ f g gf hgf).hom.app (obj α c A) ≫
        (Obj.pullFunctor J _ g).map (resHom α c f d A hd) ≫
          resHom α d g e (Obj.pullObj f A) he =
      resHom α c gf e A h ≫ map α e ((Obj.pullFunctorComp J _ f g gf hgf).hom.app A) :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    -- The local section of the iterated pullback given by the local section `x` of the pullback
    -- along `gf`.
    let m : T ⟶ pullback (pullback.snd (A.f i) f) g :=
      pullback.lift (pullback.lift (x ≫ pullback.fst (A.f i) gf) (x ≫ pullback.snd (A.f i) gf ≫ g)
        (by simp only [Category.assoc, pullback.condition, hgf]))
        (x ≫ pullback.snd (A.f i) gf) (by simp)
    have hm₁ : m ≫ pullback.fst _ _ ≫ pullback.fst _ _ = x ≫ pullback.fst (A.f i) gf := by
      simp [m]
    have hm₂ : m ≫ pullback.snd _ _ = x ≫ pullback.snd (A.f i) gf := by simp [m]
    rw [arrow_comp_of_left ((Obj.pullFunctorComp J _ f g gf hgf).hom.app (obj α c A))
        ((Obj.pullFunctor J _ g).map (resHom α c f d A hd) ≫ resHom α d g e (Obj.pullObj f A) he)
        x m y hm₂.symm (hm₂.trans hxy) (by
          rw [arrow_pullFunctorComp_hom_app]
          simp only [hm₁, transition_self, sec_pullObj, ← op_comp, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp]),
      arrow_comp_of_left ((Obj.pullFunctor J _ g).map (resHom α c f d A hd))
        (resHom α d g e (Obj.pullObj f A) he) m m y rfl (hm₂.trans hxy) (by
          rw [arrow_pullFunctor_map g (resHom α c f d A hd) m m rfl, arrow_resHom_self]
          simp only [sec_pullObj, Category.assoc, ← op_comp, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp]),
      arrow_comp_of_left (resHom α c gf e A h)
        (map α e ((Obj.pullFunctorComp J _ f g gf hgf).hom.app A)) x x y rfl hxy
        (arrow_resHom_self _ _ _ _ _ _ _), arrow_map, arrow_resHom,
      transition_pullObj, transition_pullObj,
      arrow_pullFunctorComp_hom_app]
    simp only [Category.assoc, hm₁, hm₂]

private lemma resHom_oneHom (q : V ⟶ U) (d : M.obj (op V)) (hd : d = M.map q.op c) (hc : c = 1)
    (hd' : d = 1) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    resHom α c q d A hd ≫ oneHom α d (Obj.pullObj q A) hd' =
      (Obj.pullFunctor J _ q).map (oneHom α c A hc) :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left (resHom α c q d A hd) (oneHom α d (Obj.pullObj q A) hd') x x y rfl hxy
        (arrow_resHom_self _ _ _ _ _ _ _),
      arrow_pullFunctor_map (A := obj α c A) (B := A), arrow_oneHom,
      arrow_oneHom, transition_pullObj]

private lemma mulHom_resHom (q : V ⟶ U) (a b : M.obj (op U)) (a' b' c' : M.obj (op V))
    (ha : a' = M.map q.op a) (hb : b' = M.map q.op b) (hc : c' = M.map q.op c)
    (h : c = a * b) (h' : c' = a' * b')
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    (Obj.pullFunctor J _ q).map (mulHom α c a b A h) ≫
        resHom α a q a' (obj α b A) ha ≫ map α a' (resHom α b q b' A hb) =
      resHom α c q c' A hc ≫ mulHom α c' a' b' (Obj.pullObj q A) h' :=
  hom_ext_arrow fun T i j x y hxy ↦ by
    rw [arrow_comp_of_left ((Obj.pullFunctor J _ q).map (mulHom α c a b A h))
        (resHom α a q a' (obj α b A) ha ≫ map α a' (resHom α b q b' A hb)) x x y rfl hxy
        (by
          rw [arrow_pullFunctor_map q (mulHom α c a b A h) x x rfl, arrow_mulHom_self]
          simp only [sec_pullObj, ← op_comp, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp]),
      arrow_comp_of_left (resHom α a q a' (obj α b A) ha) (map α a' (resHom α b q b' A hb)) x x y
        rfl hxy (arrow_resHom_self _ _ _ _ _ _ _),
      arrow_comp_of_left (resHom α c q c' A hc) (mulHom α c' a' b' (Obj.pullObj q A) h') x x y rfl
        hxy (arrow_resHom_self _ _ _ _ _ _ _), arrow_map, arrow_mulHom,
      arrow_resHom, h', _root_.map_mul,
      α.mul_smulR]

/-- The isomorphism `1 • A ≅ A`. -/
def oneIso (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hc : c = 1) :
    obj α c A ≅ A :=
  asIso (oneHom α c A hc)

/-- The isomorphism `(a * b) • A ≅ a • (b • A)`. -/
def mulIso (a b : M.obj (op U)) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)
    (hc : c = a * b) : obj α c A ≅ obj α a (obj α b A) :=
  asIso (mulHom α c a b A hc)

/-- The isomorphism `(c • A)|_V ≅ c|_V • A|_V`. -/
def resIso (q : V ⟶ U) (d : M.obj (op V))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hd : d = M.map q.op c) :
    Obj.pullObj q (obj α c A) ≅ obj α d (Obj.pullObj q A) :=
  asIso (resHom α c q d A hd)

/-- The forward morphism of `oneIso` is `oneHom`. -/
@[simp]
lemma oneIso_hom (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hc : c = 1) :
    (oneIso α c A hc).hom = oneHom α c A hc :=
  (rfl)

/-- The forward morphism of `mulIso` is `mulHom`. -/
@[simp]
lemma mulIso_hom (a b : M.obj (op U)) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)
    (hc : c = a * b) : (mulIso α c a b A hc).hom = mulHom α c a b A hc :=
  (rfl)

/-- The forward morphism of `resIso` is `resHom`. -/
@[simp]
lemma resIso_hom (q : V ⟶ U) (d : M.obj (op V))
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) (hd : d = M.map q.op c) :
    (resIso α c q d A hd).hom = resHom α c q d A hd :=
  (rfl)

end smul

/-- **The action on a quotient stack.** An action of a presheaf of monoids `M` on a groupoid object
`G = (X, R)` induces an action of `M` on the quotient stack `[X/R]`. It is exposed because the
statements of `monoidAction_oneIso_hom_app` and the lemmas after it use that its endofunctor for `c`
is `smul.functor α c`. -/
@[expose]
def monoidAction : MonoidAction M (quotient J G) where
  -- The proofs are tactic blocks because the body is exposed and the coherence lemmas are private.
  smul c := smul.functor α c
  oneIso c hc := NatIso.ofComponents (fun A ↦ smul.oneIso α c A hc)
    (by exact smul.map_comp_oneHom α c hc)
  mulIso a b c h := NatIso.ofComponents (fun A ↦ smul.mulIso α c a b A h)
    (by exact smul.map_comp_mulHom α c a b h)
  resIso f c d h := NatIso.ofComponents (fun A ↦ smul.resIso α c f d A h)
    (by exact smul.pullFunctor_map_comp_resHom α c f d h)
  mul_assoc a b _ ab bc _ hab hbc h h' A := by exact smul.mulHom_assoc α a b ab bc hab hbc h h' A
  one_mul a c ha h A := by exact smul.mulHom_comp_oneHom α c a ha h A
  mul_one a c ha h A := by exact smul.mulHom_comp_map_oneHom α c a ha h A
  res_id c h A := by exact smul.resHom_id α c h A
  res_comp f g c d e hd he h A := by exact smul.resHom_comp α c f g _ rfl d e hd he h A
  res_one f c d h hc hd A := by exact smul.resHom_oneHom α c f d h hc hd A
  res_mul f a b c a' b' c' ha hb hc h h' A := by
    exact smul.mulHom_resHom α c f a b a' b' c' ha hb hc h h' A

/-- The endofunctor given by a section `c` of `M` is `A ↦ c • A`. -/
@[simp]
lemma monoidAction_smul (c : M.obj (op U)) :
    (monoidAction J α).smul c = smul.functor α c :=
  (rfl)

/-- The unit isomorphism of `monoidAction J α` is given by `smul.oneHom`. -/
@[simp]
lemma monoidAction_oneIso_hom_app (c : M.obj (op U)) (hc : c = 1)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    ((monoidAction J α).oneIso c hc).hom.app A = smul.oneHom α c A hc :=
  (rfl)

/-- The multiplication isomorphism of `monoidAction J α` is given by `smul.mulHom`. -/
@[simp]
lemma monoidAction_mulIso_hom_app (a b c : M.obj (op U)) (hc : c = a * b)
    (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    ((monoidAction J α).mulIso a b c hc).hom.app A = smul.mulHom α c a b A hc :=
  (rfl)

/-- The restriction isomorphism of `monoidAction J α` is given by `smul.resHom`. -/
@[simp]
lemma monoidAction_resIso_hom_app (q : V ⟶ U) (c : M.obj (op U)) (d : M.obj (op V))
    (hd : d = M.map q.op c) (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    ((monoidAction J α).resIso q c d hd).hom.app A = smul.resHom α c q d A hd :=
  (rfl)

section Unit

/- For a section `x` of `X` over `U`, the covering family of `(Obj.toObjFunctor J _ U).obj x` is by
definition the single morphism `𝟙 U`, so its members are `U`. The object `smul.obj α c A` has the
same covering family as `A`. The proofs in this section use these definitional equalities by
unification: they identify `T ⟶ A.X i` with `T ⟶ U` and `a ≫ A.f i` with `a ≫ 𝟙 U` for both
objects. -/

variable (c : M.obj (op U)) (x : Fiber.{max (w + 1) u v} G (op U))

private lemma sec_smul_toObjFunctor_obj (i : PUnit.{w + 1}) :
    sec (smul.obj α c ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj x)) i =
      α.smulX c x.as := by
  refine (smul.sec_obj α c ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj x) i).trans ?_
  exact congrArg₂ (α.smulX · ·) (congr($(M.map_id (op U)) c)) (sec_toObjFunctor_obj x i)

omit [HasPullbacks C] in
private lemma map_e_map {T T' : C} (g : T' ⟶ T) (a : T ⟶ U) (y : G.X.obj (op U)) :
    G.R.map g.op (G.e.app _ (G.X.map a.op y)) = G.e.app _ (G.X.map (g ≫ a).op y) := by
  simp

/-- The isomorphism `c • π x ≅ π (c • x)` given by identity arrows, where `π` is the projection from
the prestack of `G` to the quotient stack. -/
def toObjFunctorSmulIsoApp : smul.obj α c ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj x) ≅
    (Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj ((α.fiberFunctor c).obj x) :=
  asIso (homToUnit _ _ (fun T _ (a : T ⟶ U) ↦ G.e.app _ (G.X.map a.op (α.smulX c x.as)))
    (fun T i a ↦ (G.s_e _).trans
      (congrArg (G.X.map a.op) (sec_smul_toObjFunctor_obj J α c x i).symm))
    (fun T i (a : T ⟶ U) ↦ (G.t_e _).trans
      (congrArg (fun b : T ⟶ U ↦ G.X.map b.op (α.smulX c x.as)) (Category.comp_id a).symm))
    (fun T i a T' g ↦ map_e_map g a _)
    (fun T i i' (a a' : T ⟶ U) (h : a ≫ 𝟙 U = a' ≫ 𝟙 U) ↦ by
      obtain rfl : a = a' := by simpa using h
      simp only [transition_self, e_c']))

/-- The arrows of `toObjFunctorSmulIsoApp` are identity arrows. -/
@[simp]
lemma arrow_toObjFunctorSmulIsoApp_hom ⦃T : C⦄ ⦃i j : PUnit.{w + 1}⦄ (a b : T ⟶ U)
    (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    arrow (toObjFunctorSmulIsoApp J α c x).hom (i := i) (j := j) a b h =
      G.e.app _ (G.X.map a.op (α.smulX c x.as)) :=
  arrow_homToUnit _ _ _ _ _ _ _ _ _ _

/-- For a section `c` of `M`, the projection `π` from the prestack of `G` to the quotient stack
commutes with `c • -` up to isomorphism: `c • π x` is isomorphic to `π (c • x)`, naturally in the
object `x` of the groupoid of sections of `G`. -/
def toObjFunctorSmulIso : Obj.toObjFunctor.{w} J (toPseudofunctor G) U ⋙ (monoidAction J α).smul c ≅
    α.fiberFunctor c ⋙ Obj.toObjFunctor.{w} J (toPseudofunctor G) U :=
  NatIso.ofComponents (toObjFunctorSmulIsoApp J α c)
    (fun {x y} φ ↦ hom_ext_arrow fun T i j (a b : T ⟶ U) (h : a ≫ 𝟙 U = b ≫ 𝟙 U) ↦ by
      obtain rfl : a = b := by simpa using h
      refine (arrow_comp_of_right
        (smul.map α c ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).map φ))
        (toObjFunctorSmulIsoApp J α c y).hom (j := j) a a a rfl rfl ?_).trans
        (Eq.trans ?_ (arrow_comp_of_left (toObjFunctorSmulIsoApp J α c x).hom
          ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).map ((α.fiberFunctor c).map φ))
          (j := i) a a a rfl rfl ?_).symm)
      · exact (arrow_toObjFunctorSmulIsoApp_hom J α c y a a rfl).trans
          (congrArg (fun z ↦ G.e.app _ (G.X.map a.op z)) (sec_smul_toObjFunctor_obj J α c y j).symm)
      · refine (smul.arrow_map α c ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).map φ)
          a a rfl).trans ?_
        refine Eq.trans ?_ (arrow_toObjFunctor_map ((α.fiberFunctor c).map φ) a a rfl).symm
        refine Eq.trans ?_ (α.map_smulR a.op c φ.arr).symm
        exact congrArg₂ (α.smulR · ·) (congrArg (fun q : T ⟶ U ↦ M.map q.op c) (Category.comp_id a))
          (arrow_toObjFunctor_map φ a a rfl)
      · exact (arrow_toObjFunctorSmulIsoApp_hom J α c x a a rfl).trans
          (congrArg (fun z ↦ G.e.app _ (G.X.map a.op z))
            (sec_smul_toObjFunctor_obj J α c x i).symm))

/-- The components of `toObjFunctorSmulIso` are the isomorphisms `toObjFunctorSmulIsoApp`. -/
@[simp]
lemma toObjFunctorSmulIso_hom_app :
    (toObjFunctorSmulIso J α c).hom.app x = (toObjFunctorSmulIsoApp J α c x).hom :=
  (rfl)

end Unit

section Contraction

variable (z : M.obj (op U)) (x₀ : Fiber.{max (w + 1) u v} G (op U))
  (hX : ∀ ⦃T : C⦄ (q : T ⟶ U) (x : G.X.obj (op T)),
    α.smulX (M.map q.op z) x = G.X.map q.op x₀.as)
  (hR : ∀ ⦃T : C⦄ (q : T ⟶ U) (r : G.R.obj (op T)),
    α.smulR (M.map q.op z) r = G.e.app _ (G.X.map q.op x₀.as))

/-- The isomorphism `z • A ≅ π x₀` given by identity arrows, for a section `z` of `M` which
contracts `G` to the section `x₀` of `X`. -/
def contractIsoApp (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) : smul.obj α z A ≅
    (Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj x₀ :=
  asIso (homToUnit _ _ (fun _ i a ↦ G.e.app _ (G.X.map (a ≫ A.f i).op x₀.as))
    (fun T i a ↦ by
      rw [G.s_e]
      exact ((smul.map_sec_obj α z A a).trans (hX _ _)).symm)
    (fun T i a ↦ G.t_e _)
    (fun T i a T' g ↦ by simp)
    (fun T i i' a a' h ↦ by simp only [transition_ofCocycle, hR, e_c']; rw [h]))

/-- The arrows of `contractIsoApp` are identity arrows. -/
@[simp]
lemma arrow_contractIsoApp_hom (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) ⦃T : C⦄
    ⦃i : A.ι⦄ ⦃j : PUnit.{w + 1}⦄ (a : T ⟶ A.X i) (b : T ⟶ U) (h : a ≫ A.f i = b ≫ 𝟙 U) :
    arrow (contractIsoApp J α z x₀ hX hR A).hom (j := j) a b h =
      G.e.app _ (G.X.map (a ≫ A.f i).op x₀.as) :=
  arrow_homToUnit _ _ _ _ _ _ _ _ _ _

private lemma map_comp_contractIsoApp_hom {A B : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U}
    (φ : A ⟶ B) : smul.map α z φ ≫ (contractIsoApp J α z x₀ hX hR B).hom =
      (contractIsoApp J α z x₀ hX hR A).hom :=
  hom_ext_arrow_of_sieve _ B.mem fun T i j a b h hq ↦ by
    obtain ⟨k, d, hd⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hq
    refine (arrow_comp_of_left (smul.map α z φ) (contractIsoApp J α z x₀ hX hR B).hom a d b hd
      (hd.symm.trans h) ?_).trans ((arrow_contractIsoApp_hom J α z x₀ hX hR B d b _).trans
        (Eq.trans ?_ (arrow_contractIsoApp_hom J α z x₀ hX hR A a b h).symm))
    · rw [smul.arrow_map, hR]
      exact congrArg (fun y ↦ G.e.app _ y) ((smul.map_sec_obj α z A a).trans (hX _ _)).symm
    · rw [← hd]

/-- If the section `z` of `M` contracts `G` to the section `x₀` of `X`, that is, `z • x = x₀` for
all sections `x` of `X` and `z • r` is the identity arrow of `x₀` for all sections `r` of `R`, then
it contracts the quotient stack to the image of `x₀`: the functor `A ↦ z • A` is isomorphic to the
constant functor at `π x₀`. -/
def contractIso : (monoidAction J α).smul z ≅
    (Functor.const _).obj ((Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj x₀) :=
  NatIso.ofComponents (contractIsoApp J α z x₀ hX hR)
    (fun φ ↦ (map_comp_contractIsoApp_hom J α z x₀ hX hR φ).trans (Category.comp_id _).symm)

/-- The components of `contractIso` are the isomorphisms `contractIsoApp`. -/
@[simp]
lemma contractIso_hom_app (A : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U) :
    (contractIso J α z x₀ hX hR).hom.app A = (contractIsoApp J α z x₀ hX hR A).hom :=
  (rfl)

end Contraction

end TauCeti.Stack.quotient

end
