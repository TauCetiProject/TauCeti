/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic

/-!
# Represented double isomorphisms from cell equivalences

A family of equivalences on cells with fixed boundaries defines a represented double
isomorphism once its forward maps preserve identities, pasting and the chosen representations.
Preservation of the representations by the inverse follows from the equivalence laws; it
does not need to be checked separately. This applies, in particular, to double isomorphisms
that fix all objects and generating arrows, such as the mates correspondence.

The construction extends `StrictDoubleIso.ofCellEquiv`, retaining its strict inverse laws
and supplying the generator and representation conditions of implicit double functors.
A represented double isomorphism can also be built from, and identified with, an existing
represented functor or isomorphism whose object and path maps agree heterogeneously with
the identity.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Example 3.10.
-/

public section

universe s t u h v

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} {E : ImplicitDoubleCategory.{t} O H V}
  (φ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d}, D.Cell p q l r ≃ E.Cell p q l r)
  (map_hId : ∀ {a b : O} (f : @Quiver.Path O V a b), φ (D.hId f) = E.hId f)
  (map_vId : ∀ {a b : O} (f : @Quiver.Path O H a b), φ (D.vId f) = E.vId f)
  (map_hComp : ∀ {a b c d e f : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H b c} {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n), φ (D.hComp α β) = E.hComp (φ α) (φ β))
  (map_vComp : ∀ {a b c d e f : O} {p : @Quiver.Path O H a b}
    {q : @Quiver.Path O H c d} {r : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t), φ (D.vComp α β) = E.vComp (φ α) (φ β))

namespace RepresentedImplicitDoubleIso

private def inverseFunctor : ImplicitDoubleFunctor E D where
  toStrictDoubleFunctor :=
    { (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv with
      obj a := a
      hMap f := f
      vMap f := f
      map α := φ.symm α }
  hGenerator f := f
  vGenerator f := f
  hMap_toPath _ := rfl
  vMap_toPath _ := rfl

private theorem inverse_preservesHorizontalRepresentation
    {R : D.HorizontalRepresentation} {S : E.HorizontalRepresentation}
    (hF : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp) R S) :
    ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (inverseFunctor φ map_hId map_vId map_hComp map_vComp) S R where
  map_unit a := (hF.map_unit a).symm
  map_mul f g := (hF.map_mul f g).symm
  map_unitIso_hom a := by
    rw [eq_comm, Cell.cast_eq_iff_heq, heq_comm]
    have h := congrArg (fun α ↦ (inverseFunctor φ map_hId map_vId map_hComp map_vComp).map α)
      (hF.map_unitIso_hom a)
    rw [StrictDoubleFunctor.map_cast] at h
    dsimp only [inverseFunctor, ImplicitDoubleFunctor.ofCellEquiv] at h
    rw [Equiv.symm_apply_apply] at h
    exact ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _)).symm
  map_mulIso_hom f g := by
    rw [eq_comm, Cell.cast_eq_iff_heq, heq_comm]
    have h := congrArg (fun α ↦ (inverseFunctor φ map_hId map_vId map_hComp map_vComp).map α)
      (hF.map_mulIso_hom f g)
    rw [StrictDoubleFunctor.map_cast] at h
    dsimp only [inverseFunctor, ImplicitDoubleFunctor.ofCellEquiv] at h
    rw [Equiv.symm_apply_apply] at h
    exact ((heq_of_eq h).trans (Cell.cast_heq _ _ _ _ _)).symm

/-- Construct a represented double isomorphism from equivalences of cells with the same
boundaries. Only the forward preservation laws are needed, including for the chosen
representations. Its body is reducible so the identity boundary maps compute in cell types. -/
@[simps! -isSimp]
abbrev ofCellEquiv {R : D.Representation} {S : E.Representation}
    (horizontal : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp)
      R.horizontal S.horizontal)
    (vertical : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
      (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).transpose
      R.vertical S.vertical) :
    RepresentedImplicitDoubleIso R S where
  hom :=
    { toImplicitDoubleFunctor :=
        ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp
      horizontal := horizontal
      vertical := vertical }
  inv :=
    -- Keep the inverse boundary maps reducible for cells with arbitrary path boundaries.
    { toImplicitDoubleFunctor :=
        { toStrictDoubleFunctor :=
            { (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv with
              obj a := a
              hMap f := f
              vMap f := f
              map α := φ.symm α }
          hGenerator f := f
          vGenerator f := f
          hMap_toPath _ := rfl
          vMap_toPath _ := rfl }
      horizontal := by
        exact inverse_preservesHorizontalRepresentation φ map_hId map_vId map_hComp map_vComp
          horizontal
      vertical := by
        exact inverse_preservesHorizontalRepresentation
          (D := D.transpose) (E := E.transpose)
          (fun {a b c d} {p q l r} ↦ @φ a c b d l r p q)
          map_vId map_hId (fun α β ↦ map_vComp α β) (fun α β ↦ map_hComp α β) vertical }
  hom_inv_id := RepresentedImplicitDoubleFunctor.ext (ImplicitDoubleFunctor.ext
    (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).hom_inv_id)
  inv_hom_id := RepresentedImplicitDoubleFunctor.ext (ImplicitDoubleFunctor.ext
    (StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).inv_hom_id)

attribute [simp] ofCellEquiv_hom_obj ofCellEquiv_hom_hMap ofCellEquiv_hom_vMap
  ofCellEquiv_hom_hGenerator ofCellEquiv_hom_vGenerator
  ofCellEquiv_inv_obj ofCellEquiv_inv_hMap ofCellEquiv_inv_vMap
  ofCellEquiv_inv_hGenerator ofCellEquiv_inv_vGenerator

section

variable {R : D.Representation} {S : E.Representation}
  (horizontal : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
    (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp)
    R.horizontal S.horizontal)
  (vertical : ImplicitDoubleFunctor.PreservesHorizontalRepresentation
    (ImplicitDoubleFunctor.ofCellEquiv φ map_hId map_vId map_hComp map_vComp).transpose
    R.vertical S.vertical)

/-- Forgetting generators and representations recovers the strict double isomorphism
constructed from the same cell equivalences. -/
@[simp]
theorem ofCellEquiv_toStrictDoubleIso :
    (ofCellEquiv φ map_hId map_vId map_hComp map_vComp horizontal vertical).toStrictDoubleIso =
      StrictDoubleIso.ofCellEquiv φ map_hId map_vId map_hComp map_vComp := by
  apply StrictDoubleIso.ext
  rfl

/-- A represented double isomorphism constructed by `ofCellEquiv` equals an existing one `e`
when its object and path maps are heterogeneously the identity and its cell map agrees
heterogeneously with `e.hom.map`. -/
theorem ofCellEquiv_eq_of_heq {e : RepresentedImplicitDoubleIso R S}
    (hobj : ∀ a, e.hom.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), e.hom.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), e.hom.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ e.hom.map α) :
    ofCellEquiv φ map_hId map_vId map_hComp map_vComp horizontal vertical = e := by
  apply RepresentedImplicitDoubleIso.ext
  apply RepresentedImplicitDoubleFunctor.ext
  apply ImplicitDoubleFunctor.ext
  refine StrictDoubleFunctor.hext (fun a ↦ (hobj a).symm)
    (fun {_ _} p ↦ (hhMap p).symm) (fun {_ _} l ↦ (hvMap l).symm) ?_
  intro a b c d p q l r α
  exact hφ α

end

private theorem map_hId_of_heq (F : ImplicitDoubleFunctor D E)
    (hobj : ∀ a, F.obj a = a) (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), F.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ F.map α)
    {a b : O} (l : @Quiver.Path O V a b) : φ (D.hId l) = E.hId l := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (F.map_hId l)).trans ?_)
  refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  have hc : ∀ {a' b' : O}, a' = a → b' = b →
      ∀ {l' : @Quiver.Path O V a' b'}, l' ≍ l → E.hId l' ≍ E.hId l := by
    rintro _ _ rfl rfl _ rfl; rfl
  exact hc (hobj a) (hobj b) (hvMap l)

private theorem map_vId_of_heq (F : ImplicitDoubleFunctor D E)
    (hobj : ∀ a, F.obj a = a) (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ F.map α)
    {a b : O} (p : @Quiver.Path O H a b) : φ (D.vId p) = E.vId p := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (F.map_vId p)).trans ?_)
  refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  have hc : ∀ {a' b' : O}, a' = a → b' = b →
      ∀ {p' : @Quiver.Path O H a' b'}, p' ≍ p → E.vId p' ≍ E.vId p := by
    rintro _ _ rfl rfl _ rfl; rfl
  exact hc (hobj a) (hobj b) (hhMap p)

private theorem map_hComp_of_heq (F : ImplicitDoubleFunctor D E)
    (hobj : ∀ a, F.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), F.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ F.map α)
    {a b c d e f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H b c}
    {r : @Quiver.Path O H d e} {t : @Quiver.Path O H e f}
    {l : @Quiver.Path O V a d} {m : @Quiver.Path O V b e} {n : @Quiver.Path O V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    φ (D.hComp α β) = E.hComp (φ α) (φ β) := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (F.map_hComp α β)).trans ?_)
  refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  have hc : ∀ {a' b' c' d' e' f' : O},
      a' = a → b' = b → c' = c → d' = d → e' = e → f' = f →
      ∀ {p' : @Quiver.Path O H a' b'} {q' : @Quiver.Path O H b' c'}
        {r' : @Quiver.Path O H d' e'} {t' : @Quiver.Path O H e' f'}
        {l' : @Quiver.Path O V a' d'} {m' : @Quiver.Path O V b' e'} {n' : @Quiver.Path O V c' f'},
      p' ≍ p → q' ≍ q → r' ≍ r → t' ≍ t → l' ≍ l → m' ≍ m → n' ≍ n →
      ∀ {α' : E.Cell p' r' l' m'} {β' : E.Cell q' t' m' n'},
      α' ≍ φ α → β' ≍ φ β → E.hComp α' β' ≍ E.hComp (φ α) (φ β) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl _ _ hα hβ
    cases eq_of_heq hα
    cases eq_of_heq hβ
    rfl
  exact hc (hobj a) (hobj b) (hobj c) (hobj d) (hobj e) (hobj f)
    (hhMap p) (hhMap q) (hhMap r) (hhMap t) (hvMap l) (hvMap m) (hvMap n)
    (hφ α).symm (hφ β).symm

private theorem map_vComp_of_heq (F : ImplicitDoubleFunctor D E)
    (hobj : ∀ a, F.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), F.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ F.map α)
    {a b c d e f : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
    {r : @Quiver.Path O H e f} {l : @Quiver.Path O V a c} {m : @Quiver.Path O V b d}
    {n : @Quiver.Path O V c e} {t : @Quiver.Path O V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    φ (D.vComp α β) = E.vComp (φ α) (φ β) := by
  apply eq_of_heq
  refine (hφ _).trans ((heq_of_eq (F.map_vComp α β)).trans ?_)
  refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  have hc : ∀ {a' b' c' d' e' f' : O},
      a' = a → b' = b → c' = c → d' = d → e' = e → f' = f →
      ∀ {p' : @Quiver.Path O H a' b'} {q' : @Quiver.Path O H c' d'}
        {r' : @Quiver.Path O H e' f'} {l' : @Quiver.Path O V a' c'}
        {m' : @Quiver.Path O V b' d'} {n' : @Quiver.Path O V c' e'} {t' : @Quiver.Path O V d' f'},
      p' ≍ p → q' ≍ q → r' ≍ r → l' ≍ l → m' ≍ m → n' ≍ n → t' ≍ t →
      ∀ {α' : E.Cell p' q' l' m'} {β' : E.Cell q' r' n' t'},
      α' ≍ φ α → β' ≍ φ β → E.vComp α' β' ≍ E.vComp (φ α) (φ β) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl _ _ hα hβ
    cases eq_of_heq hα
    cases eq_of_heq hβ
    rfl
  exact hc (hobj a) (hobj b) (hobj c) (hobj d) (hobj e) (hobj f)
    (hhMap p) (hhMap q) (hhMap r) (hvMap l) (hvMap m) (hvMap n) (hvMap t)
    (hφ α).symm (hφ β).symm

private theorem hGenerator_heq_of_hMap_heq (F : ImplicitDoubleFunctor D E)
    (hobj : ∀ a, F.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    {a b : O} (f : @Quiver.Hom O H a b) :
    F.hGenerator f ≍ f := by
  have h := (heq_of_eq (F.hMap_toPath f).symm).trans (hhMap (@Quiver.Hom.toPath O H a b f))
  have hc : ∀ {a' b' : O}, a' = a → b' = b →
      ∀ {g : @Quiver.Hom O H a' b'},
        @Quiver.Hom.toPath O H a' b' g ≍ @Quiver.Hom.toPath O H a b f → g ≍ f := by
    rintro _ _ rfl rfl g hg
    cases eq_of_heq hg
    rfl
  exact hc (hobj a) (hobj b) h

private theorem preservesHorizontalRepresentation_of_heq
    (G F : ImplicitDoubleFunctor D E) {R : D.HorizontalRepresentation}
    {S : E.HorizontalRepresentation}
    (hF : F.PreservesHorizontalRepresentation R S)
    (hGobj : ∀ a, G.obj a = a)
    (hGhGen : ∀ {a b} (f : @Quiver.Hom O H a b), G.hGenerator f ≍ f)
    (hFobj : ∀ a, F.obj a = a)
    (hFhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    (hGF : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      G.map α ≍ F.map α) :
    G.PreservesHorizontalRepresentation R S where
  map_unit a := eq_of_heq
    ((hGhGen (R.unit a)).trans ((hGenerator_heq_of_hMap_heq F hFobj hFhMap (R.unit a)).symm.trans
      ((heq_of_eq (hF.map_unit a)).trans ((congr_arg_heq S.unit (hFobj a)).trans
        (congr_arg_heq S.unit (hGobj a).symm)))))
  map_mul {a b c} f g := by
    apply eq_of_heq
    refine (hGhGen _).trans ((hGenerator_heq_of_hMap_heq F hFobj hFhMap _).symm.trans
      ((heq_of_eq (hF.map_mul f g)).trans ?_))
    have hc : ∀ {a' b' c' a'' b'' c'' : O}, a' = a'' → b' = b'' → c' = c'' →
        ∀ {f' : @Quiver.Hom O H a' b'} {g' : @Quiver.Hom O H b' c'}
          {f'' : @Quiver.Hom O H a'' b''} {g'' : @Quiver.Hom O H b'' c''},
          f' ≍ f'' → g' ≍ g'' → S.mul f' g' ≍ S.mul f'' g'' := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _ rfl rfl; rfl
    exact hc (hFobj a) (hFobj b) (hFobj c)
      (hGenerator_heq_of_hMap_heq F hFobj hFhMap f)
      (hGenerator_heq_of_hMap_heq F hFobj hFhMap g) |>.trans
      (hc (hGobj a).symm (hGobj b).symm (hGobj c).symm (hGhGen f).symm (hGhGen g).symm)
  map_unitIso_hom a := by
    apply eq_of_heq
    refine (hGF _).trans ((heq_of_eq (hF.map_unitIso_hom a)).trans ?_)
    refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    have hc : ∀ {a' a'' : O}, a' = a'' →
        (S.unitIso a').hom.cell ≍ (S.unitIso a'').hom.cell := by
      rintro _ _ rfl; rfl
    exact (hc (hFobj a)).trans ((hc (hGobj a).symm).trans
      (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).symm)
  map_mulIso_hom {a b c} f g := by
    apply eq_of_heq
    refine (hGF _).trans ((heq_of_eq (hF.map_mulIso_hom f g)).trans ?_)
    refine (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
    have hc : ∀ {a' b' c' a'' b'' c'' : O}, a' = a'' → b' = b'' → c' = c'' →
        ∀ {f' : @Quiver.Hom O H a' b'} {g' : @Quiver.Hom O H b' c'}
          {f'' : @Quiver.Hom O H a'' b''} {g'' : @Quiver.Hom O H b'' c''},
          f' ≍ f'' → g' ≍ g'' →
          (S.mulIso f' g').hom.cell ≍ (S.mulIso f'' g'').hom.cell := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _ _ _ rfl rfl; rfl
    exact (hc (hFobj a) (hFobj b) (hFobj c)
      (hGenerator_heq_of_hMap_heq F hFobj hFhMap f)
      (hGenerator_heq_of_hMap_heq F hFobj hFhMap g)).trans
      ((hc (hGobj a).symm (hGobj b).symm (hGobj c).symm
        (hGhGen f).symm (hGhGen g).symm).trans
        (Cell.cast_heq (D := E.toDoubleCategoryStruct) _ _ _ _ _).symm)

/-- Construct a represented double isomorphism with identity object and boundary maps from
cell equivalences that agree heterogeneously with a represented double functor whose object
and path maps agree heterogeneously with the identity. Its body is reducible so the
identity boundary maps compute in cell types. -/
@[simps! -isSimp]
abbrev ofCellEquivOfHeq {R : D.Representation} {S : E.Representation}
    (F : RepresentedImplicitDoubleFunctor R S)
    (hobj : ∀ a, F.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), F.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), F.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ F.map α) :
    RepresentedImplicitDoubleIso R S :=
  ofCellEquiv φ
    (by exact map_hId_of_heq φ F.toImplicitDoubleFunctor hobj hvMap hφ)
    (by exact map_vId_of_heq φ F.toImplicitDoubleFunctor hobj hhMap hφ)
    (by exact map_hComp_of_heq φ F.toImplicitDoubleFunctor hobj hhMap hvMap hφ)
    (by exact map_vComp_of_heq φ F.toImplicitDoubleFunctor hobj hhMap hvMap hφ)
    (by
      exact preservesHorizontalRepresentation_of_heq _ F.toImplicitDoubleFunctor F.horizontal
        (fun _ ↦ rfl) (fun _ ↦ .rfl) hobj hhMap hφ)
    (by
      exact preservesHorizontalRepresentation_of_heq
        (D := D.transpose) (E := E.transpose) _ F.toImplicitDoubleFunctor.transpose F.vertical
        (fun _ ↦ rfl) (fun _ ↦ .rfl) hobj hvMap (fun α ↦ hφ α))

attribute [simp] ofCellEquivOfHeq_hom_obj ofCellEquivOfHeq_hom_hMap ofCellEquivOfHeq_hom_vMap
  ofCellEquivOfHeq_hom_hGenerator ofCellEquivOfHeq_hom_vGenerator
  ofCellEquivOfHeq_inv_obj ofCellEquivOfHeq_inv_hMap ofCellEquivOfHeq_inv_vMap
  ofCellEquivOfHeq_inv_hGenerator ofCellEquivOfHeq_inv_vGenerator

/-- A represented double isomorphism constructed by `ofCellEquivOfHeq` from `e.hom` equals
`e` as a full represented double isomorphism. -/
theorem ofCellEquivOfHeq_eq {R : D.Representation} {S : E.Representation}
    (e : RepresentedImplicitDoubleIso R S)
    (hobj : ∀ a, e.hom.obj a = a)
    (hhMap : ∀ {a b} (p : @Quiver.Path O H a b), e.hom.hMap p ≍ p)
    (hvMap : ∀ {a b} (l : @Quiver.Path O V a b), e.hom.vMap l ≍ l)
    (hφ : ∀ {a b c d : O} {p : @Quiver.Path O H a b} {q : @Quiver.Path O H c d}
      {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b d} (α : D.Cell p q l r),
      φ α ≍ e.hom.map α) :
    ofCellEquivOfHeq φ e.hom hobj hhMap hvMap hφ = e :=
  ofCellEquiv_eq_of_heq φ _ _ _ _ _ _ hobj hhMap hvMap hφ


end RepresentedImplicitDoubleIso

end TauCeti
