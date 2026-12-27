/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Strict.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Path.Functor

/-!
# 2-computads and the free strict 2-category

A *`2`-computad* consists of objects, a quiver of generating `1`-morphisms between them, and, for
each pair of parallel paths `p`, `q` of generating `1`-morphisms, a type of generating
`2`-morphisms `p ⇒ q`. This file constructs the strict `2`-category it generates freely.

The objects of the free strict `2`-category `S.Free` are those of `S` and its `1`-morphisms are the
paths of generating `1`-morphisms, composed by concatenation. Its `2`-morphisms are formal
expressions `TwoComputad.Expr`, built from the generators and the equalities of paths by vertical
composition and whiskering, modulo the axioms of a strict `2`-category (`TwoComputad.Rel`). As in
Mathlib's `CategoryTheory.FreeBicategory`, on which the construction is modelled, the laws are
imposed on the syntax; here there are generating `2`-morphisms, and the `1`-morphisms are strict.

An *interpretation* of `S` in a bicategory `C` (`TwoComputad.Interpretation`) sends the objects and
generating `1`-morphisms to objects and `1`-morphisms of `C`, and each generating `2`-morphism to a
`2`-morphism between the left-bracketed composites of the images of its boundary paths. It extends
to a pseudofunctor `S.Free ⥤ᵖ C`, and for strict `C`, interpretations are the same as strict
pseudofunctors.

## Main definitions

* `TauCeti.TwoComputad`: `2`-computads.
* `TauCeti.TwoComputad.Free`: the free strict `2`-category on a `2`-computad.
* `TauCeti.TwoComputad.Interpretation`: interpretations of a `2`-computad in a bicategory.
* `TauCeti.TwoComputad.Interpretation.lift`,
  `TauCeti.TwoComputad.Interpretation.strictLift`: the induced pseudofunctor, and the induced
  strict pseudofunctor when the target is strict.
* `TauCeti.TwoComputad.interpretationEquiv`: the universal property.
* `TauCeti.TwoComputad.addCells`: the `2`-computad with additional generating `2`-morphisms, with
  the strict pseudofunctor `TauCeti.TwoComputad.Free.inclusion` between free strict `2`-categories,
  and the restriction and extension of interpretations.

## Main results

* `TauCeti.TwoComputad.Free.hom₂_induction`: induction on `2`-morphisms.
* `TauCeti.TwoComputad.Free.eq_of_hom₂`, `TauCeti.TwoComputad.Free.isThin_hom`: without
  generating `2`-morphisms, the only `2`-morphisms are identities.

## References

* Ross Street, *Limits indexed by category-valued 2-functors*, J. Pure Appl. Algebra **8** (1976):
  computads.
-/

public section

universe w w' w₂ v v₂ u u₂

namespace TauCeti

open CategoryTheory Bicategory Quiver

/-- A `2`-computad: objects, generating `1`-morphisms between them, and generating `2`-morphisms
between parallel paths of generating `1`-morphisms. -/
structure TwoComputad where
  /-- The objects. -/
  Obj : Type u
  /-- The generating `1`-morphisms. -/
  [quiver : Quiver.{v} Obj]
  /-- The generating `2`-morphisms between two parallel paths. -/
  Cell : ∀ {a b : Obj}, Path a b → Path a b → Type w

namespace TwoComputad

attribute [instance] quiver

variable (S : TwoComputad.{w, v, u})

/-- Formal expressions for the `2`-morphisms of the free strict `2`-category on `S`. The structural
`2`-morphisms are those given by equalities of paths. -/
inductive Expr : ∀ {a b : S.Obj}, Path a b → Path a b → Type (max u v w)
  /-- The structural `2`-morphism given by an equality of paths. -/
  | eqToHom {a b} {p q : Path a b} (h : p = q) : Expr p q
  /-- A generating `2`-morphism. -/
  | of {a b} {p q : Path a b} (α : S.Cell p q) : Expr p q
  /-- Vertical composition. -/
  | vcomp {a b} {p q r : Path a b} (η : Expr p q) (θ : Expr q r) : Expr p r
  /-- Left whiskering by a path. -/
  | whiskerLeft {a b c} (p : Path a b) {q r : Path b c} (η : Expr q r) :
      Expr (p.comp q) (p.comp r)
  /-- Right whiskering by a path. -/
  | whiskerRight {a b c} {p q : Path a b} (η : Expr p q) (r : Path b c) :
      Expr (p.comp r) (q.comp r)

variable {S} in
/-- The axioms of a strict `2`-category, imposed on formal expressions. -/
inductive Rel : ∀ {a b : S.Obj} {p q : Path a b}, S.Expr p q → S.Expr p q → Prop
  | vcomp_right {a b} {p q r : Path a b} (η : S.Expr p q) {θ θ' : S.Expr q r} :
      Rel θ θ' → Rel (η.vcomp θ) (η.vcomp θ')
  | vcomp_left {a b} {p q r : Path a b} {η η' : S.Expr p q} (θ : S.Expr q r) :
      Rel η η' → Rel (η.vcomp θ) (η'.vcomp θ)
  | whiskerLeft {a b c} (p : Path a b) {q r : Path b c} {η η' : S.Expr q r} :
      Rel η η' → Rel (η.whiskerLeft p) (η'.whiskerLeft p)
  | whiskerRight {a b c} {p q : Path a b} {η η' : S.Expr p q} (r : Path b c) :
      Rel η η' → Rel (η.whiskerRight r) (η'.whiskerRight r)
  | id_comp {a b} {p q : Path a b} (η : S.Expr p q) : Rel (.vcomp (.eqToHom rfl) η) η
  | comp_id {a b} {p q : Path a b} (η : S.Expr p q) : Rel (.vcomp η (.eqToHom rfl)) η
  | assoc {a b} {p q r s : Path a b} (η : S.Expr p q) (θ : S.Expr q r) (ι : S.Expr r s) :
      Rel ((η.vcomp θ).vcomp ι) (η.vcomp (θ.vcomp ι))
  | whiskerLeft_id {a b c} (p : Path a b) (q : Path b c) :
      Rel (.whiskerLeft p (.eqToHom (rfl : q = q))) (.eqToHom rfl)
  | whiskerLeft_comp {a b c} (p : Path a b) {q r s : Path b c} (η : S.Expr q r)
      (θ : S.Expr r s) :
      Rel (.whiskerLeft p (η.vcomp θ)) ((η.whiskerLeft p).vcomp (θ.whiskerLeft p))
  | id_whiskerLeft {a b} {p q : Path a b} (η : S.Expr p q) :
      Rel (.whiskerLeft .nil η)
        (.vcomp (.eqToHom (Path.nil_comp p)) (η.vcomp (.eqToHom (Path.nil_comp q).symm)))
  | comp_whiskerLeft {a b c d} (p : Path a b) (q : Path b c) {r s : Path c d} (η : S.Expr r s) :
      Rel (.whiskerLeft (p.comp q) η)
        (.vcomp (.eqToHom (Path.comp_assoc p q r))
          (((η.whiskerLeft q).whiskerLeft p).vcomp (.eqToHom (Path.comp_assoc p q s).symm)))
  | id_whiskerRight {a b c} (p : Path a b) (q : Path b c) :
      Rel (.whiskerRight (.eqToHom (rfl : p = p)) q) (.eqToHom rfl)
  | comp_whiskerRight {a b c} {p q r : Path a b} (η : S.Expr p q) (θ : S.Expr q r)
      (s : Path b c) :
      Rel (.whiskerRight (η.vcomp θ) s) ((η.whiskerRight s).vcomp (θ.whiskerRight s))
  | whiskerRight_id {a b} {p q : Path a b} (η : S.Expr p q) :
      Rel (.whiskerRight η .nil)
        (.vcomp (.eqToHom (Path.comp_nil p)) (η.vcomp (.eqToHom (Path.comp_nil q).symm)))
  | whiskerRight_comp {a b c d} {p q : Path a b} (η : S.Expr p q) (r : Path b c)
      (s : Path c d) :
      Rel (.whiskerRight η (r.comp s))
        (.vcomp (.eqToHom (Path.comp_assoc p r s).symm)
          (((η.whiskerRight r).whiskerRight s).vcomp (.eqToHom (Path.comp_assoc q r s))))
  | whisker_assoc {a b c d} (p : Path a b) {q r : Path b c} (η : S.Expr q r) (s : Path c d) :
      Rel (.whiskerRight (η.whiskerLeft p) s)
        (.vcomp (.eqToHom (Path.comp_assoc p q s))
          (((η.whiskerRight s).whiskerLeft p).vcomp (.eqToHom (Path.comp_assoc p r s).symm)))
  | whisker_exchange {a b c} {p q : Path a b} {r s : Path b c} (η : S.Expr p q)
      (θ : S.Expr r s) :
      Rel ((θ.whiskerLeft p).vcomp (η.whiskerRight s)) ((η.whiskerRight r).vcomp (θ.whiskerLeft q))

/-- The free strict `2`-category on a `2`-computad `S`, whose `1`-morphisms are the paths of
generating `1`-morphisms. -/
structure Free where
  /-- The underlying object of `S`. -/
  as : S.Obj

namespace Free

instance : CategoryStruct.{max u v} S.Free where
  Hom x y := Path x.as y.as
  id x := Path.nil (a := x.as)
  comp p q := Path.comp p q

variable {S}

theorem id_def (x : S.Free) : 𝟙 x = Path.nil (a := x.as) := rfl

theorem comp_def {x y z : S.Free} (p : x ⟶ y) (q : y ⟶ z) : p ≫ q = Path.comp p q := rfl

instance homCategory (x y : S.Free) : Category.{max u v w} (x ⟶ y) where
  Hom p q := Quot (Rel (S := S) (p := p) (q := q))
  id p := Quot.mk _ (.eqToHom rfl)
  comp := Quot.map₂ .vcomp (fun η _ _ ↦ .vcomp_right η) (fun _ _ θ ↦ .vcomp_left θ)
  id_comp := by rintro _ _ ⟨η⟩; exact Quot.sound (.id_comp η)
  comp_id := by rintro _ _ ⟨η⟩; exact Quot.sound (.comp_id η)
  assoc := by rintro _ _ _ _ ⟨η⟩ ⟨θ⟩ ⟨ι⟩; exact Quot.sound (.assoc η θ ι)

/-- The `2`-morphism represented by a formal expression. -/
private def homMk {x y : S.Free} {p q : x ⟶ y} (η : S.Expr p q) : p ⟶ q :=
  Quot.mk _ η

private theorem homMk_eqToHom {x y : S.Free} {p q : x ⟶ y} (h : p = q) :
    homMk (Expr.eqToHom (S := S) h) = eqToHom h := by
  subst h
  rfl

private theorem homMk_whiskerLeft_eqToHom {x y z : S.Free} (p : x ⟶ y) {q r : y ⟶ z} (h : q = r) :
    homMk (x := x) (y := z) (Expr.whiskerLeft p (Expr.eqToHom (S := S) h)) =
      eqToHom (congrArg (p ≫ ·) h) := by
  subst h
  exact Quot.sound (.whiskerLeft_id _ _)

private theorem homMk_eqToHom_whiskerRight {x y z : S.Free} {p q : x ⟶ y} (h : p = q)
    (r : y ⟶ z) :
    homMk (x := x) (y := z) (Expr.whiskerRight (Expr.eqToHom (S := S) h) r) =
      eqToHom (congrArg (· ≫ r) h) := by
  subst h
  exact Quot.sound (.id_whiskerRight _ _)

private theorem homMk_pentagon {x y z t u : S.Free} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t)
    (s : t ⟶ u) :
    Quot.map (Expr.whiskerRight · s) (fun _ _ ↦ Rel.whiskerRight s)
        (eqToHom (Path.comp_assoc p q r) : (p ≫ q) ≫ r ⟶ p ≫ q ≫ r) ≫
      (eqToHom (Path.comp_assoc p (q ≫ r) s) : (p ≫ q ≫ r) ≫ s ⟶ p ≫ (q ≫ r) ≫ s) ≫
        Quot.map (Expr.whiskerLeft p) (fun _ _ ↦ Rel.whiskerLeft p)
          (eqToHom (Path.comp_assoc q r s) : (q ≫ r) ≫ s ⟶ q ≫ r ≫ s) =
      (eqToHom (Path.comp_assoc (p ≫ q) r s) : ((p ≫ q) ≫ r) ≫ s ⟶ (p ≫ q) ≫ r ≫ s) ≫
        (eqToHom (Path.comp_assoc p q (r ≫ s)) : (p ≫ q) ≫ r ≫ s ⟶ p ≫ q ≫ r ≫ s) := by
  rw [← homMk_eqToHom (Path.comp_assoc p q r), ← homMk_eqToHom (Path.comp_assoc q r s)]
  refine (congrArg₂ (fun x y ↦ x ≫ eqToHom _ ≫ y) (homMk_eqToHom_whiskerRight _ s)
    (homMk_whiskerLeft_eqToHom p _)).trans ?_
  simp

private theorem homMk_triangle {x y z : S.Free} (p : x ⟶ y) (q : y ⟶ z) :
    (eqToHom (Path.comp_assoc p (𝟙 y) q) : (p ≫ 𝟙 y) ≫ q ⟶ p ≫ 𝟙 y ≫ q) ≫
        Quot.map (Expr.whiskerLeft p) (fun _ _ ↦ Rel.whiskerLeft p)
          (eqToHom (Path.nil_comp q) : 𝟙 y ≫ q ⟶ q) =
      Quot.map (Expr.whiskerRight · q) (fun _ _ ↦ Rel.whiskerRight q)
        (eqToHom (Path.comp_nil p) : p ≫ 𝟙 y ⟶ p) := by
  rw [← homMk_eqToHom (Path.comp_nil p), ← homMk_eqToHom (Path.nil_comp q)]
  refine (congrArg (eqToHom _ ≫ ·) (homMk_whiskerLeft_eqToHom p _)).trans ?_
  refine Eq.trans ?_ (homMk_eqToHom_whiskerRight _ q).symm
  simp

/-- The bicategory structure: whiskering is formal, and the associators and unitors are given by the
equalities of paths. -/
instance bicategory : Bicategory.{max u v w, max u v} S.Free where
  homCategory := homCategory
  whiskerLeft p _ _ := Quot.map (.whiskerLeft p) fun _ _ ↦ .whiskerLeft p
  whiskerRight η r := Quot.map (.whiskerRight · r) (fun _ _ ↦ .whiskerRight r) η
  associator p q r := eqToIso (Path.comp_assoc p q r)
  leftUnitor p := eqToIso (Path.nil_comp p)
  rightUnitor p := eqToIso (Path.comp_nil p)
  whiskerLeft_id p q := Quot.sound (.whiskerLeft_id p q)
  whiskerLeft_comp p _ _ _ := by
    rintro ⟨η⟩ ⟨θ⟩
    exact Quot.sound (.whiskerLeft_comp p η θ)
  id_whiskerLeft := by
    rintro _ _ _ _ ⟨η⟩
    rw [eqToIso.hom, eqToIso.inv, ← homMk_eqToHom, ← homMk_eqToHom]
    exact Quot.sound (.id_whiskerLeft η)
  comp_whiskerLeft p q _ _ := by
    rintro ⟨η⟩
    rw [eqToIso.hom, eqToIso.inv, ← homMk_eqToHom, ← homMk_eqToHom]
    exact Quot.sound (.comp_whiskerLeft p q η)
  id_whiskerRight p q := Quot.sound (.id_whiskerRight p q)
  comp_whiskerRight := by
    rintro _ _ _ _ _ _ ⟨η⟩ ⟨θ⟩ r
    exact Quot.sound (.comp_whiskerRight η θ r)
  whiskerRight_id := by
    rintro _ _ _ _ ⟨η⟩
    rw [eqToIso.hom, eqToIso.inv, ← homMk_eqToHom, ← homMk_eqToHom]
    exact Quot.sound (.whiskerRight_id η)
  whiskerRight_comp := by
    rintro _ _ _ _ _ _ ⟨η⟩ r s
    rw [eqToIso.hom, eqToIso.inv, ← homMk_eqToHom, ← homMk_eqToHom]
    exact Quot.sound (.whiskerRight_comp η r s)
  whisker_assoc p _ _ := by
    rintro ⟨η⟩ s
    rw [eqToIso.hom, eqToIso.inv, ← homMk_eqToHom, ← homMk_eqToHom]
    exact Quot.sound (.whisker_assoc p η s)
  whisker_exchange := by
    rintro _ _ _ _ _ _ _ ⟨η⟩ ⟨θ⟩
    exact Quot.sound (.whisker_exchange η θ)
  pentagon p q r s := by exact homMk_pentagon p q r s
  triangle p q := by exact homMk_triangle p q

instance strict : Bicategory.Strict S.Free where
  id_comp p := Path.nil_comp p
  comp_id p := Path.comp_nil p
  assoc p q r := Path.comp_assoc p q r

/-- A path of generating `1`-morphisms, as a `1`-morphism of the free strict `2`-category. -/
abbrev ofPath {a b : S.Obj} (p : Path a b) : (⟨a⟩ : S.Free) ⟶ ⟨b⟩ := p

/-- A generating `2`-morphism, as a `2`-morphism of the free strict `2`-category. -/
def cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) : ofPath p ⟶ ofPath q :=
  homMk (x := ⟨a⟩) (y := ⟨b⟩) (.of α)

/-- To prove a property of all `2`-morphisms of the free strict `2`-category, it suffices to prove
it for equalities of paths and generating `2`-morphisms, and to prove that it is preserved by
vertical composition and whiskering. -/
@[elab_as_elim]
theorem hom₂_induction {P : ∀ {x y : S.Free} {p q : x ⟶ y}, (p ⟶ q) → Prop}
    (eqToHom : ∀ {x y : S.Free} {p q : x ⟶ y} (h : p = q), P (CategoryTheory.eqToHom h))
    (cell : ∀ {a b : S.Obj} {p q : Path a b} (α : S.Cell p q), P (cell α))
    (comp : ∀ {x y : S.Free} {p q r : x ⟶ y} (η : p ⟶ q) (θ : q ⟶ r), P η → P θ → P (η ≫ θ))
    (whiskerLeft : ∀ {x y z : S.Free} (p : x ⟶ y) {q r : y ⟶ z} (η : q ⟶ r), P η → P (p ◁ η))
    (whiskerRight : ∀ {x y z : S.Free} {p q : x ⟶ y} (η : p ⟶ q) (r : y ⟶ z), P η → P (η ▷ r))
    {x y : S.Free} {p q : x ⟶ y} (η : p ⟶ q) : P η := by
  obtain ⟨η⟩ := η
  suffices H : ∀ {a b : S.Obj} {p q : Path a b} (η : S.Expr p q),
      P (homMk (x := ⟨a⟩) (y := ⟨b⟩) η) from H η
  intro a b p q η
  induction η with
  | eqToHom h => exact homMk_eqToHom (S := S) (x := ⟨_⟩) (y := ⟨_⟩) h ▸ eqToHom h
  | of α => exact cell α
  | vcomp η θ hη hθ => exact comp _ _ hη hθ
  | whiskerLeft p η hη => exact whiskerLeft (y := ⟨_⟩) p _ hη
  | whiskerRight η r hη => exact whiskerRight (y := ⟨_⟩) _ r hη

/-- Without generating `2`-morphisms, the source and target of a `2`-morphism are equal. -/
theorem eq_of_hom₂ [∀ (a b : S.Obj) (p q : Path a b), IsEmpty (S.Cell p q)] {x y : S.Free}
    {p q : x ⟶ y} (η : p ⟶ q) : p = q := by
  induction η using hom₂_induction with
  | eqToHom h => exact h
  | cell α => exact isEmptyElim α
  | comp _ _ h h' => exact h.trans h'
  | whiskerLeft p _ h => exact congrArg (p ≫ ·) h
  | whiskerRight _ r h => exact congrArg (· ≫ r) h

/-- Without generating `2`-morphisms, each `2`-morphism is the one given by the equality of its
source and target. -/
theorem eq_eqToHom [∀ (a b : S.Obj) (p q : Path a b), IsEmpty (S.Cell p q)] {x y : S.Free}
    {p q : x ⟶ y} (η : p ⟶ q) : η = eqToHom (eq_of_hom₂ η) := by
  induction η using hom₂_induction with
  | eqToHom h => rfl
  | cell α => exact isEmptyElim α
  | comp _ _ h h' => rw [h, h']; simp
  | whiskerLeft p _ h => rw [h]; simp
  | whiskerRight _ r h => rw [h]; simp

/-- Without generating `2`-morphisms, the hom-categories are thin. -/
instance isThin_hom [∀ (a b : S.Obj) (p q : Path a b), IsEmpty (S.Cell p q)] (x y : S.Free) :
    Quiver.IsThin (x ⟶ y) :=
  fun _ _ ↦ ⟨fun η θ ↦ (eq_eqToHom η).trans (eq_eqToHom θ).symm⟩

end Free

/-! ### Interpretations -/

/-- An interpretation of a `2`-computad in a bicategory `C`: a map of the objects and generating
`1`-morphisms, and for each generating `2`-morphism a `2`-morphism of `C` between the composites,
bracketed from the left, of the images of its boundary paths. -/
@[ext]
structure Interpretation (C : Type u₂) [Bicategory.{w₂, v₂} C] extends S.Obj ⥤q C where
  /-- The image of a generating `2`-morphism. -/
  cell : ∀ {a b : S.Obj} {p q : Path a b}, S.Cell p q →
    ((toPrefunctor.mapPath p).eval ⟶ (toPrefunctor.mapPath q).eval)

namespace Interpretation

variable {S} {C : Type u₂} [Bicategory.{w₂, v₂} C] (I : S.Interpretation C)

/-- The image of a path under an interpretation, as a `1`-morphism of the strict bicategory of paths
of `C`. -/
abbrev path {a b : S.Obj} (p : Path a b) : (⟨I.obj a⟩ : Bicategory.Paths C) ⟶ ⟨I.obj b⟩ :=
  I.toPrefunctor.mapPath p

theorem path_nil (a : S.Obj) : I.path (.nil : Path a a) = 𝟙 _ := rfl

theorem path_comp {a b c : S.Obj} (p : Path a b) (q : Path b c) :
    I.path (p.comp q) = I.path p ≫ I.path q :=
  I.toPrefunctor.mapPath_comp p q

/-- The image of a formal expression under an interpretation, in the strict bicategory of paths of
`C`. This is an implementation detail of `pathLift`; use `lift` and its computation lemmas. -/
def expr : ∀ {a b : S.Obj} {p q : Path a b}, S.Expr p q → (I.path p ⟶ I.path q)
  | _, _, _, _, .eqToHom h => eqToHom (congrArg I.path h)
  | _, _, _, _, .of α => I.cell α
  | _, _, _, _, .vcomp η θ => expr η ≫ expr θ
  | _, _, _, _, .whiskerLeft p η =>
    eqToHom (I.path_comp p _) ≫ I.path p ◁ expr η ≫ eqToHom (I.path_comp p _).symm
  | _, _, _, _, .whiskerRight η r =>
    eqToHom (I.path_comp _ r) ≫ expr η ▷ I.path r ≫ eqToHom (I.path_comp _ r).symm

private theorem expr_eq_of_rel {a b : S.Obj} {p q : Path a b} {η θ : S.Expr p q}
    (h : Rel η θ) : I.expr η = I.expr θ := by
  induction h with
  | vcomp_right _ _ ih | vcomp_left _ _ ih | whiskerLeft _ _ ih | whiskerRight _ _ ih =>
    simp only [expr, ih]
  | id_whiskerLeft η =>
    simp only [expr]
    exact conj_id_whiskerLeft (I.path_nil _) _ _ _ _ _
  | comp_whiskerLeft p q η =>
    simp only [expr, congr_whiskerLeft (I.path_comp p q)]
    simp [Strict.associator_eqToIso]
  | whiskerRight_id η =>
    simp only [expr]
    exact conj_whiskerRight_id (I.path_nil _) _ _ _ _ _
  | whiskerRight_comp η r s =>
    simp only [expr, whiskerRight_congr (I.path_comp r s)]
    simp [Strict.associator_eqToIso]
  | whisker_assoc p η s => simp [expr, Strict.associator_eqToIso]
  | whisker_exchange η θ => simp [expr, whisker_exchange_assoc]
  | _ => simp [expr]

/-- The strict pseudofunctor from the free strict `2`-category to the strict bicategory of paths of
`C` induced by an interpretation in `C`. -/
@[expose, implicit_reducible]
def pathLift : StrictPseudofunctor S.Free (Bicategory.Paths C) :=
  StrictPseudofunctor.mk'' {
    obj x := ⟨I.obj x.as⟩
    map p := I.path p
    map₂ := Quot.lift I.expr fun _ _ h ↦ by exact I.expr_eq_of_rel h
    map₂_id _ := by simp only [CategoryStruct.id, expr, eqToHom_refl]
    map₂_comp := by rintro _ _ _ _ _ ⟨_⟩ ⟨_⟩; rfl
    map_id _ := rfl
    map_comp p q := I.path_comp p q
    map₂_whisker_left := by rintro _ _ _ _ _ _ ⟨_⟩; rfl
    map₂_whisker_right := by rintro _ _ _ _ _ ⟨_⟩ _; rfl }

@[simp]
theorem pathLift_obj (a : S.Obj) : I.pathLift.obj ⟨a⟩ = ⟨I.obj a⟩ := rfl

@[simp]
theorem pathLift_map_ofPath {a b : S.Obj} (p : Path a b) :
    I.pathLift.map (Free.ofPath p) = I.path p := rfl

@[simp]
theorem pathLift_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    I.pathLift.map₂ (Free.cell α) = I.cell α := (rfl)

/-- The pseudofunctor from the free strict `2`-category induced by an interpretation. It sends a
path to the composite, bracketed from the left, of the images of its arrows. -/
-- Override the data so exported cell types compute directly as evaluated paths.
@[expose, implicit_reducible]
def lift : S.Free ⥤ᵖ C :=
  { I.pathLift.toPseudofunctor.comp (Paths.evaluation C) with
    obj x := I.obj x.as
    map p := (I.toPrefunctor.mapPath p).eval
    map₂ η := I.pathLift.map₂ η }

/-- Evaluation of the path-valued lift is the induced pseudofunctor. -/
theorem pathLift_comp_evaluation :
    I.pathLift.toPseudofunctor.comp (Paths.evaluation C) = I.lift := rfl

@[simp]
theorem lift_mapId (a : S.Obj) : I.lift.mapId ⟨a⟩ = Iso.refl _ := by
  ext
  -- Evaluation acts identically on 2-cells; both unit comparisons are identities.
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

@[simp]
theorem lift_mapComp {a b c : S.Obj} (p : Path a b) (q : Path b c) :
    I.lift.mapComp (Free.ofPath p) (Free.ofPath q) =
      eqToIso (congrArg Quiver.Path.eval (I.path_comp p q)) ≪≫
        Quiver.Path.evalComp (I.path p) (I.path q) := by
  ext
  -- Evaluation sends the path boundary transport to transport of the evaluated boundary.
  change (Paths.evaluation C).map₂ (eqToHom (I.path_comp p q)) ≫
    (Quiver.Path.evalComp (I.path p) (I.path q)).hom = _
  rw [PrelaxFunctor.map₂_eqToHom]
  rfl

/-- The composition comparison on two generating arrows is the identity. -/
theorem lift_mapComp_arrow {x y z : S.Obj}
    (e : x ⟶ y) (e' : y ⟶ z) :
    I.lift.mapComp (Free.ofPath e.toPath)
      (Free.ofPath e'.toPath) = Iso.refl _ := by
  refine (I.lift_mapComp _ _).trans (Iso.ext ?_)
  -- The path boundary equality is reflexive for generating arrows, so the first
  -- isomorphism contributes an identity. Interpreting each one-arrow path gives
  -- the one-arrow path of its image.
  exact (Category.id_comp _).trans
    (congrArg Iso.hom (Path.evalComp_toPath_toPath (I.map e) (I.map e')))

@[simp]
theorem lift_obj (a : S.Obj) : I.lift.obj ⟨a⟩ = I.obj a := rfl

@[simp]
theorem lift_map_ofPath {a b : S.Obj} (p : Path a b) :
    I.lift.map (Free.ofPath p) = (I.toPrefunctor.mapPath p).eval := rfl

@[simp]
theorem lift_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    I.lift.map₂ (Free.cell α) = I.cell α := (rfl)

/-- The strict pseudofunctor from the free strict `2`-category induced by an interpretation in a
strict bicategory. -/
@[expose, implicit_reducible]
def strictLift [Bicategory.Strict C] : StrictPseudofunctor S.Free C :=
  { I.pathLift.comp (Paths.strictEvaluation C) with
    toPseudofunctor := I.lift }

@[simp]
theorem strictLift_toPseudofunctor [Bicategory.Strict C] :
    I.strictLift.toPseudofunctor = I.lift := rfl

end Interpretation

section Equiv

variable {S} {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace Free

/-- Strict pseudofunctors out of the free strict `2`-category are equal when they agree on objects,
generating `1`-morphisms and generating `2`-morphisms. -/
theorem strictPseudofunctor_ext {F G : StrictPseudofunctor S.Free C}
    (obj : ∀ a : S.Obj, F.obj ⟨a⟩ = G.obj ⟨a⟩)
    (map : ∀ {a b : S.Obj} (e : a ⟶ b),
      HEq (F.map (ofPath e.toPath)) (G.map (ofPath e.toPath)))
    (map₂ : ∀ {a b : S.Obj} {p q : Path a b} (α : S.Cell p q),
      HEq (F.map₂ (cell α)) (G.map₂ (cell α))) : F = G := by
  have hobj (x : S.Free) : F.obj x = G.obj x := obj x.as
  have hmap {a b : S.Obj} (p : Path a b) : HEq (F.map (ofPath p)) (G.map (ofPath p)) := by
    induction p with
    | nil =>
      refine (heq_of_eq (F.map_id ⟨a⟩)).trans (HEq.trans ?_ (heq_of_eq (G.map_id ⟨a⟩)).symm)
      rw [obj a]
    | cons p e ih =>
      exact (heq_of_eq (F.map_comp (ofPath p) (ofPath e.toPath))).trans
        ((comp_heq (obj _) (obj _) (obj _) ih (map e)).trans
          (heq_of_eq (G.map_comp (ofPath p) (ofPath e.toPath))).symm)
  refine StrictPseudofunctor.hext hobj hmap fun {x y p q} η ↦ ?_
  induction η using hom₂_induction with
  | eqToHom h =>
    subst h
    rw [eqToHom_refl, F.map₂_id, G.map₂_id]
    exact id₂_heq (hobj _) (hobj _) (hmap _)
  | cell α => exact map₂ α
  | comp η θ hη hθ =>
    rw [F.map₂_comp, G.map₂_comp]
    exact comp₂_heq (hobj _) (hobj _) (hmap _) (hmap _) (hmap _) hη hθ
  | whiskerLeft p η hη =>
    exact (F.map₂_whisker_left_heq p η).trans ((whiskerLeft_heq (hobj _) (hobj _) (hobj _)
      (hmap p) (hmap _) (hmap _) hη).trans (G.map₂_whisker_left_heq p η).symm)
  | whiskerRight η r hη =>
    exact (F.map₂_whisker_right_heq η r).trans ((whiskerRight_heq (hobj _) (hobj _) (hobj _)
      (hmap _) (hmap _) (hmap r) hη).trans (G.map₂_whisker_right_heq η r).symm)

end Free

namespace Interpretation

private theorem map_ofPath (F : StrictPseudofunctor S.Free C) {a b : S.Obj} (p : Path a b) :
    F.map (Free.ofPath p) = (Prefunctor.mapPath
      { obj a := F.obj ⟨a⟩, map e := F.map (Free.ofPath e.toPath) : S.Obj ⥤q C } p).eval := by
  induction p with
  | nil => exact F.map_id ⟨a⟩
  | cons p e ih =>
    cases p with
    | nil => rfl
    | cons p e' =>
      exact (F.map_comp (Free.ofPath (p.cons e')) (Free.ofPath e.toPath)).trans
        (congrArg (· ≫ F.map (Free.ofPath e.toPath)) ih)

/-- The interpretation obtained by restricting a strict pseudofunctor to the generators. -/
-- The object and arrow maps must compute in the types of `2`-morphisms during simplification.
@[expose, implicit_reducible]
def ofStrictPseudofunctor (F : StrictPseudofunctor S.Free C) : S.Interpretation C where
  obj a := F.obj ⟨a⟩
  map e := F.map (Free.ofPath e.toPath)
  cell {_ _ p q} α := eqToHom (by exact (map_ofPath F p).symm) ≫ F.map₂ (Free.cell α) ≫
    eqToHom (by exact map_ofPath F q)

/-- Restriction evaluates each boundary path to its image under the strict pseudofunctor. -/
theorem ofStrictPseudofunctor_eval_mapPath (F : StrictPseudofunctor S.Free C)
    {a b : S.Obj} (p : Path a b) :
    F.map (Free.ofPath p) = ((ofStrictPseudofunctor F).toPrefunctor.mapPath p).eval :=
  map_ofPath F p

@[simp]
theorem ofStrictPseudofunctor_obj (F : StrictPseudofunctor S.Free C) (a : S.Obj) :
    (ofStrictPseudofunctor F).obj a = F.obj ⟨a⟩ := rfl

@[simp]
theorem ofStrictPseudofunctor_map (F : StrictPseudofunctor S.Free C) {a b : S.Obj} (e : a ⟶ b) :
    (ofStrictPseudofunctor F).map e = F.map (Free.ofPath e.toPath) := rfl

/-- The interpretation obtained from `F` takes the values of `F` on generating `2`-morphisms, up to
the equalities of their boundaries. -/
theorem ofStrictPseudofunctor_cell_heq (F : StrictPseudofunctor S.Free C) {a b : S.Obj}
    {p q : Path a b} (α : S.Cell p q) :
    HEq ((ofStrictPseudofunctor F).cell α) (F.map₂ (Free.cell α)) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

variable [Bicategory.Strict C]

@[simp]
theorem ofStrictPseudofunctor_strictLift (I : S.Interpretation C) :
    ofStrictPseudofunctor I.strictLift = I :=
  Interpretation.ext rfl HEq.rfl <| heq_of_eq <| by
    funext a b p q α
    exact eq_of_heq ((ofStrictPseudofunctor_cell_heq I.strictLift α).trans
      (heq_of_eq (I.lift_map₂_cell α)))

@[simp]
theorem strictLift_ofStrictPseudofunctor (F : StrictPseudofunctor S.Free C) :
    (ofStrictPseudofunctor F).strictLift = F :=
  Free.strictPseudofunctor_ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    fun α ↦ (heq_of_eq ((ofStrictPseudofunctor F).lift_map₂_cell α)).trans
      (ofStrictPseudofunctor_cell_heq F α)

end Interpretation

variable (S C) in
/-- **Universal property of the free strict `2`-category.** Strict pseudofunctors from the free
strict `2`-category on `S` to a strict bicategory `C` are the same as interpretations of `S` in
`C`. -/
def interpretationEquiv [Bicategory.Strict C] :
    S.Interpretation C ≃ StrictPseudofunctor S.Free C where
  toFun I := I.strictLift
  invFun := .ofStrictPseudofunctor
  left_inv := Interpretation.ofStrictPseudofunctor_strictLift
  right_inv := Interpretation.strictLift_ofStrictPseudofunctor

@[simp]
theorem interpretationEquiv_apply [Bicategory.Strict C] (I : S.Interpretation C) :
    interpretationEquiv S C I = I.strictLift := (rfl)

@[simp]
theorem interpretationEquiv_symm_apply [Bicategory.Strict C] (F : StrictPseudofunctor S.Free C) :
    (interpretationEquiv S C).symm F = .ofStrictPseudofunctor F := (rfl)

end Equiv

/-! ### Adding generating 2-morphisms -/

section AddCells

variable {S} (T : ∀ ⦃a b : S.Obj⦄, Path a b → Path a b → Type w')

variable (S) in
/-- The `2`-computad with the objects and generating `1`-morphisms of `S`, whose generating
`2`-morphisms are those of `S` and the members of `T`. -/
abbrev addCells : TwoComputad.{max w w', v, u} where
  Obj := S.Obj
  quiver := S.quiver
  Cell p q := S.Cell p q ⊕ T p q

/-- A formal expression in the generators of `S`, as one in the generators of `S.addCells T`. This
is an implementation detail of `Free.inclusion`. -/
def inclusionExpr : ∀ {a b : S.Obj} {p q : Path a b}, S.Expr p q → (S.addCells T).Expr p q
  | _, _, _, _, .eqToHom h => .eqToHom h
  | _, _, _, _, .of α => .of (.inl α)
  | _, _, _, _, .vcomp η θ => .vcomp (inclusionExpr η) (inclusionExpr θ)
  | _, _, _, _, .whiskerLeft p η => .whiskerLeft (S := S.addCells T) p (inclusionExpr η)
  | _, _, _, _, .whiskerRight η r => .whiskerRight (inclusionExpr η) r

private theorem rel_inclusionExpr {a b : S.Obj} {p q : Path a b} {η θ : S.Expr p q}
    (h : Rel η θ) : Rel (inclusionExpr T η) (inclusionExpr T θ) := by
  induction h <;> simp only [inclusionExpr] <;> constructor <;> assumption

/-- The strict pseudofunctor between free strict `2`-categories induced by adding generating
`2`-morphisms. It is the identity on objects and `1`-morphisms. -/
-- The object and arrow maps must compute in the types of `2`-morphisms during simplification.
@[expose, implicit_reducible]
def Free.inclusion : StrictPseudofunctor S.Free (S.addCells T).Free :=
  StrictPseudofunctor.mk'' {
    obj x := ⟨x.as⟩
    map {x y} p := ofPath (S := S.addCells T) (a := x.as) (b := y.as) p
    map₂ := Quot.map (inclusionExpr T) fun _ _ h ↦ by exact rel_inclusionExpr T h
    map₂_id _ := by exact rfl
    map₂_comp := by rintro _ _ _ _ _ ⟨_⟩ ⟨_⟩; exact rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    -- Whiskering of classes is whiskering of representatives, and the comparisons are identities.
    map₂_whisker_left := by
      rintro a _ c _ _ _ ⟨_⟩
      exact ((Category.id_comp (obj := (⟨a.as⟩ : (S.addCells T).Free) ⟶ ⟨c.as⟩) _).trans
        (Category.comp_id _)).symm
    map₂_whisker_right := by
      rintro a _ c _ _ ⟨_⟩ _
      exact ((Category.id_comp (obj := (⟨a.as⟩ : (S.addCells T).Free) ⟶ ⟨c.as⟩) _).trans
        (Category.comp_id _)).symm }

@[simp]
theorem Free.inclusion_obj (a : S.Obj) : (inclusion T).obj ⟨a⟩ = ⟨a⟩ := rfl

@[simp]
theorem Free.inclusion_map_ofPath {a b : S.Obj} (p : Path a b) :
    (inclusion T).map (ofPath p) = ofPath (S := S.addCells T) p := rfl

@[simp]
theorem Free.inclusion_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (inclusion T).map₂ (cell α) = cell (S := S.addCells T) (.inl α) := (rfl)

namespace Interpretation

variable {T} {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The restriction of an interpretation of `S.addCells T` to `S`. -/
@[expose, implicit_reducible]
def restrict (I : (S.addCells T).Interpretation C) : S.Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell α := I.cell (.inl α)

/-- The extension of an interpretation of `S` to `S.addCells T` by a value for each member of
`T`. -/
@[expose, implicit_reducible]
def extend (I : S.Interpretation C) (t : ∀ ⦃a b : S.Obj⦄ ⦃p q : Path a b⦄, T p q →
    ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (S.addCells T).Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell α := α.elim (fun α ↦ I.cell α) (fun τ ↦ t τ)

@[simp]
theorem restrict_toPrefunctor (I : (S.addCells T).Interpretation C) :
    I.restrict.toPrefunctor = I.toPrefunctor := rfl

@[simp]
theorem restrict_cell (I : (S.addCells T).Interpretation C) {a b : S.Obj} {p q : Path a b}
    (α : S.Cell p q) : I.restrict.cell α = I.cell (.inl α) := rfl

section Extend

variable (I : S.Interpretation C) (t : ∀ ⦃a b : S.Obj⦄ ⦃p q : Path a b⦄, T p q →
  ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval))

@[simp]
theorem extend_toPrefunctor : (I.extend t).toPrefunctor = I.toPrefunctor := rfl

@[simp]
theorem extend_cell_inl {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (I.extend t).cell (.inl α) = I.cell α := rfl

@[simp]
theorem extend_cell_inr {a b : S.Obj} {p q : Path a b} (τ : T p q) :
    (I.extend t).cell (.inr τ) = t τ := rfl

@[simp]
theorem restrict_extend : (I.extend t).restrict = I := rfl

end Extend

/-- An interpretation of `S.addCells T` is the extension of its restriction by its values on the
members of `T`. -/
@[simp]
theorem extend_restrict (I : (S.addCells T).Interpretation C) :
    I.restrict.extend (fun _ _ _ _ τ ↦ I.cell (.inr τ)) = I :=
  Interpretation.ext rfl HEq.rfl <| heq_of_eq <| by
    funext _ _ _ _ α
    cases α <;> rfl

private theorem expr_inclusionExpr (I : (S.addCells T).Interpretation C) {a b : S.Obj}
    {p q : Path a b} (η : S.Expr p q) : I.expr (inclusionExpr T η) = I.restrict.expr η := by
  induction η with
  | eqToHom | of => rfl
  | vcomp _ _ hη hθ => exact congrArg₂ (· ≫ ·) hη hθ
  | whiskerLeft p _ hη => exact congrArg (fun x ↦ eqToHom _ ≫ I.path p ◁ x ≫ eqToHom _) hη
  | whiskerRight _ r hη => exact congrArg (fun x ↦ eqToHom _ ≫ x ▷ I.path r ≫ eqToHom _) hη

/-- The pseudofunctors induced by an interpretation of `S.addCells T` and by its restriction to `S`
agree on the `2`-morphisms of the free strict `2`-category on `S`. -/
@[simp]
theorem lift_map₂_inclusion_map₂ (I : (S.addCells T).Interpretation C) {x y : S.Free}
    {p q : x ⟶ y} (η : p ⟶ q) :
    I.lift.map₂ ((Free.inclusion T).map₂ η) = I.restrict.lift.map₂ η := by
  obtain ⟨η⟩ := η
  exact expr_inclusionExpr I η

end Interpretation

end AddCells

end TwoComputad

end TauCeti
