/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# The 2-colimit of a filtered diagram of categories

Let `J` be a filtered category and let `F` be a pseudofunctor from `J` to `Cat`: a category `F j`
for each `j`, a functor `F a : F i ⥤ F j` for each `a : i ⟶ j`, and coherent isomorphisms
`F (a ≫ b) ≅ F a ⋙ F b` and `F (𝟙 i) ≅ 𝟭`. This file constructs the 2-colimit
`FilteredTwoColimit F`. An object is a pair `(i, X)` with `X` in `F i`. A morphism `(i, X) ⟶ (j, Y)`
is given by arrows `a : i ⟶ k` and `b : j ⟶ k` and a morphism `F a X ⟶ F b Y` in `F k`. Two such
data give the same morphism when they agree at a later stage.

This is the language of descent to a finite stage, for instance for the finite étale algebras over a
filtered colimit of rings, where base change is functorial only up to isomorphism.

## Main definitions

* `CategoryTheory.Pseudofunctor.pushHom`: the transport of a morphism `F a X ⟶ F b Y` along `c`, as
  a morphism `F (a ≫ c) X ⟶ F (b ≫ c) Y`.
* `CategoryTheory.FilteredTwoColimit`: the 2-colimit, with its category structure.
* `CategoryTheory.FilteredTwoColimit.homMk`: the morphism given by a morphism at a stage.
* `CategoryTheory.FilteredTwoColimit.ι`: the functor from a stage to the 2-colimit.
* `CategoryTheory.FilteredTwoColimit.ιCompIso`: the isomorphism `F a ⋙ ι j ≅ ι i` for `a : i ⟶ j`.

## Main results

* `CategoryTheory.FilteredTwoColimit.exists_homMk`: every morphism comes from a stage.
* `CategoryTheory.FilteredTwoColimit.homMk_eq_homMk_iff`: two morphisms given at stages are equal
  exactly when they agree at a later stage.
* `CategoryTheory.FilteredTwoColimit.ιCompIso_id_hom_app`,
  `CategoryTheory.FilteredTwoColimit.ιCompIso_comp_hom_app`: the isomorphisms `ιCompIso` are
  compatible with the coherence isomorphisms of `F`.
* `CategoryTheory.FilteredTwoColimit.faithful_ι`, `CategoryTheory.FilteredTwoColimit.full_ι`: the
  functor from a stage is faithful (full) if the transition functors out of that stage are.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe v' u' v u

namespace CategoryTheory

open Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

namespace Pseudofunctor

variable {i j k l m n : J} {X : F.obj (.mk i)} {Y : F.obj (.mk j)} {Z : F.obj (.mk m)}

/-- The transport of a morphism `φ : F a X ⟶ F b Y` along `c`, as a morphism `F ac X ⟶ F bc Y` for
`ac = a ≫ c` and `bc = b ≫ c`. This is the covariant form of
`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom`. -/
def pushHom {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (hac : a ≫ c = ac := by cat_disch)
    (hbc : b ≫ c = bc := by cat_disch) :
    (F.map ac.toLoc).toFunctor.obj X ⟶ (F.map bc.toLoc).toFunctor.obj Y :=
  (F.mapComp' a.toLoc c.toLoc ac.toLoc (by aesop)).hom.toNatTrans.app X ≫
    (F.map c.toLoc).toFunctor.map φ ≫
      (F.mapComp' b.toLoc c.toLoc bc.toLoc (by aesop)).inv.toNatTrans.app Y

/-- Transport along an identity is the identity. -/
@[simp]
lemma pushHom_id {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y) :
    pushHom φ (𝟙 k) a b (Category.comp_id a) (Category.comp_id b) = φ := by
  simp [pushHom, mapComp'_comp_id_hom_app, mapComp'_comp_id_inv_app,
    ← reassoc_of% Cat.Hom₂.comp_app, Iso.inv_hom_id]

/-- Transport in two steps is transport along the composite. -/
@[simp]
lemma pushHom_pushHom {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (d : l ⟶ n) (acd : i ⟶ n) (bcd : j ⟶ n)
    (hac : a ≫ c = ac) (hbc : b ≫ c = bc) (hacd : ac ≫ d = acd) (hbcd : bc ≫ d = bcd) :
    pushHom (pushHom φ c ac bc hac hbc) d acd bcd hacd hbcd =
      pushHom φ (c ≫ d) acd bcd (by rw [← hacd, ← hac, Category.assoc])
        (by rw [← hbcd, ← hbc, Category.assoc]) := by
  dsimp only [pushHom]
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc,
    F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app _ _ _ _ _ _ _ rfl (by aesop),
    F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc _ _ _ _ _ _ _ rfl (by aesop)]
  simp [mapComp'_inv_naturality_assoc, ← reassoc_of% Cat.Hom₂.comp_app]

/-- Transport preserves identities. -/
@[simp]
lemma pushHom_id_hom {a : i ⟶ k} (c : k ⟶ l) (ac : i ⟶ l) (hac : a ≫ c = ac) :
    pushHom (𝟙 ((F.map a.toLoc).toFunctor.obj X)) c ac ac hac hac = 𝟙 _ := by
  simp [pushHom, ← Cat.Hom₂.comp_app]

/-- Transport preserves composition. -/
@[reassoc]
lemma pushHom_comp {a : i ⟶ k} {b : j ⟶ k} {b' : m ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (ψ : (F.map b.toLoc).toFunctor.obj Y ⟶ (F.map b'.toLoc).toFunctor.obj Z)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (b'c : m ⟶ l) (hac : a ≫ c = ac) (hbc : b ≫ c = bc)
    (hb'c : b' ≫ c = b'c) :
    pushHom (φ ≫ ψ) c ac b'c hac hb'c =
      pushHom φ c ac bc hac hbc ≫ pushHom ψ c bc b'c hbc hb'c := by
  simp [pushHom, ← reassoc_of% Cat.Hom₂.comp_app]

/-- The transport of the image of a morphism `f` of `F i` is the image of `f`. -/
@[simp]
lemma pushHom_map {X' : F.obj (.mk i)} (f : X ⟶ X') {a : i ⟶ k} (c : k ⟶ l) (ac : i ⟶ l)
    (hac : a ≫ c = ac) :
    pushHom ((F.map a.toLoc).toFunctor.map f) c ac ac hac hac =
      (F.map ac.toLoc).toFunctor.map f :=
  F.mapComp'_naturality_2 a.toLoc c.toLoc ac.toLoc (by aesop) f

end Pseudofunctor

variable (F) in
/-- The 2-colimit of a pseudofunctor `F` from a filtered category `J` to `Cat`: an object is a
pair of a stage `j` and an object of `F j`. The category structure is
`CategoryTheory.FilteredTwoColimit.instCategory`. -/
structure FilteredTwoColimit where
  /-- The stage at which the object is given. -/
  stage : J
  /-- The object at that stage. -/
  obj : F.obj (.mk stage)

namespace FilteredTwoColimit

/-- A representative of a morphism of the 2-colimit: a morphism at a common later stage. -/
structure HomRep (X Y : FilteredTwoColimit F) where
  /-- The stage at which the morphism is given. -/
  k : J
  /-- The arrow from the stage of the source. -/
  a : X.stage ⟶ k
  /-- The arrow from the stage of the target. -/
  b : Y.stage ⟶ k
  /-- The morphism at the stage `k`. -/
  φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj

namespace HomRep

variable {X Y Z W : FilteredTwoColimit F}

/-- Two representatives are equivalent if their transports to a common later stage agree. -/
def Rel (r s : HomRep X Y) : Prop :=
  ∃ (l : J) (c : r.k ⟶ l) (d : s.k ⟶ l) (ac : X.stage ⟶ l) (bc : Y.stage ⟶ l)
    (hr : r.a ≫ c = ac) (hr' : r.b ≫ c = bc) (hs : s.a ≫ d = ac) (hs' : s.b ≫ d = bc),
    pushHom r.φ c ac bc hr hr' = pushHom s.φ d ac bc hs hs'

/-- The composite of two representatives at a common later stage. -/
abbrev compAt (r : HomRep X Y) (s : HomRep Y Z) {l : J} (c : r.k ⟶ l) (d : s.k ⟶ l)
    (w : r.b ≫ c = s.a ≫ d) : HomRep X Z :=
  ⟨l, r.a ≫ c, s.b ≫ d,
    pushHom r.φ c _ (r.b ≫ c) rfl rfl ≫ pushHom s.φ d (r.b ≫ c) _ w.symm rfl⟩

/-- Equivalence of representatives is reflexive. -/
lemma Rel.refl (r : HomRep X Y) : Rel r r :=
  ⟨r.k, 𝟙 _, 𝟙 _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Equivalence of representatives is symmetric. -/
lemma Rel.symm {r s : HomRep X Y} : Rel r s → Rel s r :=
  fun ⟨l, c, d, ac, bc, hr, hr', hs, hs', h⟩ ↦ ⟨l, d, c, ac, bc, hs, hs', hr, hr', h.symm⟩

variable [IsFilteredOrEmpty J]

/-- Equivalence of representatives is transitive, because `J` is filtered. -/
lemma Rel.trans {r s t : HomRep X Y} : Rel r s → Rel s t → Rel r t := by
  rintro ⟨l, c, d, ac, bc, hr, hr', hs, hs', h⟩ ⟨l', c', d', ac', bc', ks, ks', kt, kt', h'⟩
  obtain ⟨m, e, e', w⟩ := IsFiltered.span d c'
  have ha : ac ≫ e = ac' ≫ e' := by rw [← hs, ← ks, Category.assoc, w, Category.assoc]
  have hb : bc ≫ e = bc' ≫ e' := by rw [← hs', ← ks', Category.assoc, w, Category.assoc]
  have h₁ := congrArg (fun φ ↦ pushHom φ e (ac ≫ e) (bc ≫ e) rfl rfl) h
  have h₂ := congrArg (fun φ ↦ pushHom φ e' (ac ≫ e) (bc ≫ e) ha.symm hb.symm) h'
  simp only [pushHom_pushHom] at h₁ h₂
  refine ⟨m, c ≫ e, d' ≫ e', ac ≫ e, bc ≫ e, by rw [← Category.assoc, hr],
    by rw [← Category.assoc, hr'], by rw [← Category.assoc, kt, ha],
    by rw [← Category.assoc, kt', hb], ?_⟩
  rw [h₁, ← h₂]
  simp only [w]

/-- The equivalence relation on representatives of morphisms. -/
abbrev setoid (X Y : FilteredTwoColimit F) : Setoid (HomRep X Y) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

/-- The class of a composite does not depend on the representative of the first morphism, nor on
the stage of the composite. -/
lemma Rel.compAt_left {r r' : HomRep X Y} (h : Rel r r') (s : HomRep Y Z) {l l' : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (c' : r'.k ⟶ l') (d' : s.k ⟶ l')
    (w' : r'.b ≫ c' = s.a ≫ d') : Rel (r.compAt s c d w) (r'.compAt s c' d' w') := by
  obtain ⟨m, e, e', ae, be, hr, hr', hs, hs', h⟩ := h
  obtain ⟨n₁, x₁, y₁, h₁⟩ := IsFiltered.span c e
  obtain ⟨n₂, x₂, y₂, h₂⟩ := IsFiltered.span c' (e' ≫ y₁)
  let z := IsFiltered.coeqHom (d ≫ x₁ ≫ y₂) (d' ≫ x₂)
  have hz : (d ≫ x₁ ≫ y₂) ≫ z = (d' ≫ x₂) ≫ z := IsFiltered.coeq_condition _ _
  let x := x₁ ≫ y₂ ≫ z
  let x' := x₂ ≫ z
  let y := y₁ ≫ y₂ ≫ z
  have hc : c ≫ x = e ≫ y := by simp only [x, y, reassoc_of% h₁]
  have hc' : c' ≫ x' = e' ≫ y := by simp only [x', y, reassoc_of% h₂]
  have hd : d ≫ x = d' ≫ x' := by simpa only [x, x', Category.assoc] using hz
  have H := congrArg (fun φ ↦ pushHom φ y (ae ≫ y) (be ≫ y) rfl rfl) h
  simp only [pushHom_pushHom] at H
  refine ⟨_, x, x', ae ≫ y, s.b ≫ d ≫ x, by rw [Category.assoc, hc, ← hr, Category.assoc],
    by rw [Category.assoc], by rw [Category.assoc, hc', ← hs, Category.assoc],
    by rw [Category.assoc, hd], ?_⟩
  rw [pushHom_comp _ _ _ _ (be ≫ y) _ _ (by rw [Category.assoc, hc, ← hr', Category.assoc]),
    pushHom_comp _ _ _ _ (be ≫ y) _ _ (by rw [Category.assoc, hc', ← hs', Category.assoc])]
  simp only [pushHom_pushHom, hc, hc', hd, H]

/-- The class of a composite does not depend on the representative of the second morphism, nor on
the stage of the composite. -/
lemma Rel.compAt_right (r : HomRep X Y) {s s' : HomRep Y Z} (h : Rel s s') {l l' : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (c' : r.k ⟶ l') (d' : s'.k ⟶ l')
    (w' : r.b ≫ c' = s'.a ≫ d') : Rel (r.compAt s c d w) (r.compAt s' c' d' w') := by
  obtain ⟨m, e, e', ae, be, hr, hr', hs, hs', h⟩ := h
  obtain ⟨n₁, x₁, y₁, h₁⟩ := IsFiltered.span d e
  obtain ⟨n₂, x₂, y₂, h₂⟩ := IsFiltered.span d' (e' ≫ y₁)
  let z := IsFiltered.coeqHom (c ≫ x₁ ≫ y₂) (c' ≫ x₂)
  have hz : (c ≫ x₁ ≫ y₂) ≫ z = (c' ≫ x₂) ≫ z := IsFiltered.coeq_condition _ _
  let x := x₁ ≫ y₂ ≫ z
  let x' := x₂ ≫ z
  let y := y₁ ≫ y₂ ≫ z
  have hd : d ≫ x = e ≫ y := by simp only [x, y, reassoc_of% h₁]
  have hd' : d' ≫ x' = e' ≫ y := by simp only [x', y, reassoc_of% h₂]
  have hc : c ≫ x = c' ≫ x' := by simpa only [x, x', Category.assoc] using hz
  have H := congrArg (fun φ ↦ pushHom φ y (ae ≫ y) (be ≫ y) rfl rfl) h
  simp only [pushHom_pushHom] at H
  refine ⟨_, x, x', r.a ≫ c ≫ x, be ≫ y, by rw [Category.assoc],
    by rw [Category.assoc, hd, ← hr', Category.assoc], by rw [Category.assoc, hc],
    by rw [Category.assoc, hd', ← hs', Category.assoc], ?_⟩
  rw [pushHom_comp _ _ _ _ (ae ≫ y) _ _ (by rw [w, Category.assoc, hd, ← hr, Category.assoc]),
    pushHom_comp _ _ _ _ (ae ≫ y) _ _ (by rw [w', Category.assoc, hd', ← hs, Category.assoc])]
  simp only [pushHom_pushHom, hd, hd', hc, H]

/-- The composite of two representatives, at a chosen common later stage. -/
noncomputable def comp (r : HomRep X Y) (s : HomRep Y Z) : HomRep X Z :=
  r.compAt s (IsFiltered.span r.b s.a).choose_spec.choose
    (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose
    (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose_spec

/-- The chosen composite is equivalent to the composite at any common later stage. -/
lemma comp_rel_compAt (r : HomRep X Y) (s : HomRep Y Z) {l : J} (c : r.k ⟶ l) (d : s.k ⟶ l)
    (w : r.b ≫ c = s.a ≫ d) : Rel (r.comp s) (r.compAt s c d w) :=
  (Rel.refl r).compAt_left s _ _ (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose_spec _ _ w

/-- Composition respects the equivalence of representatives. -/
lemma Rel.comp {r r' : HomRep X Y} {s s' : HomRep Y Z} (hr : Rel r r') (hs : Rel s s') :
    Rel (r.comp s) (r'.comp s') :=
  (hr.compAt_left s _ _ (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose_spec
    _ _ (IsFiltered.span r'.b s.a).choose_spec.choose_spec.choose_spec).trans
  (hs.compAt_right r' _ _ (IsFiltered.span r'.b s.a).choose_spec.choose_spec.choose_spec
    _ _ (IsFiltered.span r'.b s'.a).choose_spec.choose_spec.choose_spec)

end HomRep

variable [IsFilteredOrEmpty J]

/-- The category structure on the 2-colimit. -/
noncomputable instance instCategory : Category (FilteredTwoColimit F) where
  Hom X Y := Quotient (HomRep.setoid X Y)
  id X := Quotient.mk _ ⟨X.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩
  comp := Quotient.map₂ HomRep.comp fun _ _ hr _ _ hs ↦ HomRep.Rel.comp hr hs
  id_comp := by
    rintro X Y ⟨r⟩
    refine Quotient.sound ((HomRep.comp_rel_compAt _ r r.a (𝟙 _) (by simp)).trans
      ⟨r.k, 𝟙 _, 𝟙 _, r.a, r.b, by simp, by simp, by simp, by simp, ?_⟩)
    rw [pushHom_comp _ _ _ _ r.a _ _ (by simp)]
    simp only [pushHom_pushHom, pushHom_id_hom, pushHom_id, Category.id_comp]
  comp_id := by
    rintro X Y ⟨r⟩
    refine Quotient.sound ((HomRep.comp_rel_compAt r _ (𝟙 _) r.b (by simp)).trans
      ⟨r.k, 𝟙 _, 𝟙 _, r.a, r.b, by simp, by simp, by simp, by simp, ?_⟩)
    rw [pushHom_comp _ _ _ _ r.b _ _ (by simp)]
    simp only [pushHom_pushHom, pushHom_id_hom, pushHom_id, Category.comp_id]
  assoc := by
    rintro X Y Z W ⟨r⟩ ⟨s⟩ ⟨t⟩
    obtain ⟨l, c, d, w⟩ := IsFiltered.span r.b s.a
    obtain ⟨m, e, f, w'⟩ := IsFiltered.span (s.b ≫ d) t.a
    refine Quotient.sound ((((HomRep.comp_rel_compAt r s c d w).comp (.refl t)).trans
      (HomRep.comp_rel_compAt _ t e f w')).trans (.trans ?_ (.symm
        (((HomRep.Rel.refl r).comp (HomRep.comp_rel_compAt s t (d ≫ e) f (by simpa using w'))).trans
          (HomRep.comp_rel_compAt r _ (c ≫ e) (𝟙 _) (by simp [reassoc_of% w]))))))
    refine ⟨m, 𝟙 _, 𝟙 _, r.a ≫ c ≫ e, t.b ≫ f, by simp, by simp, by simp, by simp, ?_⟩
    rw [pushHom_comp _ _ _ _ (r.b ≫ c ≫ e) _ _ (by simp),
      pushHom_comp _ _ _ _ (s.b ≫ d ≫ e) _ _ (by simp)]
    simp only [pushHom_pushHom, Category.comp_id]
    rw [pushHom_comp _ _ _ _ (r.b ≫ c ≫ e) _ _ (by simp),
      pushHom_comp _ _ _ _ (s.b ≫ d ≫ e) _ _ (by simp)]
    simp only [pushHom_pushHom, Category.comp_id, Category.assoc]

variable {X Y Z : FilteredTwoColimit F} {k l : J}

/-- The morphism of the 2-colimit given by a morphism at a stage. -/
def homMk (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) : X ⟶ Y :=
  Quotient.mk _ ⟨k, a, b, φ⟩

/-- Every morphism of the 2-colimit is given by a morphism at a stage. -/
theorem exists_homMk (f : X ⟶ Y) :
    ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj),
      homMk a b φ = f := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep f
  exact ⟨r.k, r.a, r.b, r.φ, rfl⟩

/-- Two morphisms given at stages are equal exactly when their transports to a common later stage
agree. -/
theorem homMk_eq_homMk_iff {a : X.stage ⟶ k} {b : Y.stage ⟶ k}
    {φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj}
    {a' : X.stage ⟶ l} {b' : Y.stage ⟶ l}
    {φ' : (F.map a'.toLoc).toFunctor.obj X.obj ⟶ (F.map b'.toLoc).toFunctor.obj Y.obj} :
    homMk a b φ = homMk a' b' φ' ↔
      ∃ (m : J) (c : k ⟶ m) (d : l ⟶ m) (ac : X.stage ⟶ m) (bc : Y.stage ⟶ m)
        (ha : a ≫ c = ac) (hb : b ≫ c = bc) (ha' : a' ≫ d = ac) (hb' : b' ≫ d = bc),
        pushHom φ c ac bc ha hb = pushHom φ' d ac bc ha' hb' :=
  Quotient.eq (r := HomRep.setoid X Y)

/-- A morphism given at a stage does not change under transport to a later stage. -/
@[simp]
theorem homMk_pushHom {a : X.stage ⟶ k} {b : Y.stage ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
    (c : k ⟶ l) (ac : X.stage ⟶ l) (bc : Y.stage ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    homMk ac bc (pushHom φ c ac bc ha hb) = homMk a b φ :=
  homMk_eq_homMk_iff.2 ⟨l, 𝟙 l, c, ac, bc, by simp, by simp, ha, hb, by simp⟩

/-- The identity of the 2-colimit is given by the identity at any stage. -/
@[simp]
theorem homMk_id (a : X.stage ⟶ k) : homMk a a (𝟙 _) = 𝟙 X :=
  homMk_eq_homMk_iff.2 ⟨k, 𝟙 k, a, a, a, by simp, by simp, by simp, by simp,
    (pushHom_id_hom _ _ _).trans (pushHom_id_hom _ _ _).symm⟩

/-- Morphisms given at the same stage compose at that stage. -/
@[reassoc (attr := simp)]
theorem homMk_comp_homMk (a : X.stage ⟶ k) (b : Y.stage ⟶ k) (c : Z.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
    (ψ : (F.map b.toLoc).toFunctor.obj Y.obj ⟶ (F.map c.toLoc).toFunctor.obj Z.obj) :
    homMk a b φ ≫ homMk b c ψ = homMk a c (φ ≫ ψ) := by
  refine (Quotient.sound (HomRep.comp_rel_compAt ⟨k, a, b, φ⟩ ⟨k, b, c, ψ⟩ (𝟙 k) (𝟙 k) rfl)).trans
    (Quotient.sound ⟨k, 𝟙 k, 𝟙 k, a, c, by simp, by simp, by simp, by simp, ?_⟩)
  rw [pushHom_comp _ _ _ _ b _ _ (by simp)]
  simp

/-- A morphism given by an isomorphism at a stage is an isomorphism. -/
@[expose, simps]
def isoMk (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (e : (F.map a.toLoc).toFunctor.obj X.obj ≅ (F.map b.toLoc).toFunctor.obj Y.obj) : X ≅ Y where
  hom := homMk a b e.hom
  inv := homMk b a e.inv

variable (F) in
/-- The functor from the stage `j` to the 2-colimit. It is exposed because the types of the
morphisms out of `(ι F j).obj X` mention the stage and the object of `(ι F j).obj X`. -/
@[expose, implicit_reducible, simps obj_stage obj_obj]
def ι (j : J) : F.obj (.mk j) ⥤ FilteredTwoColimit F where
  obj X := ⟨j, X⟩
  map f := homMk (𝟙 j) (𝟙 j) ((F.map (𝟙 j).toLoc).toFunctor.map f)
  map_id X := by rw [Functor.map_id]; exact homMk_id (X := ⟨j, X⟩) (𝟙 j)
  map_comp f g := by rw [Functor.map_comp, homMk_comp_homMk]

variable {i j : J}

/-- The image of a morphism of `F j` is given by its image at any later stage. -/
theorem ι_map_eq_homMk {X Y : F.obj (.mk j)} (f : X ⟶ Y) (a : j ⟶ k) :
    (ι F j).map f = homMk (X := (ι F j).obj X) (Y := (ι F j).obj Y) a a
      ((F.map a.toLoc).toFunctor.map f) := by
  rw [← pushHom_map f a a (Category.id_comp a)]
  exact (homMk_pushHom (X := ⟨j, X⟩) (Y := ⟨j, Y⟩) _ a a a _ _).symm

/-- Two morphisms of `F j` have the same image exactly when they agree at a later stage. -/
theorem ι_map_eq_ι_map_iff {X Y : F.obj (.mk j)} {f g : X ⟶ Y} :
    (ι F j).map f = (ι F j).map g ↔
      ∃ (k : J) (a : j ⟶ k),
        (F.map a.toLoc).toFunctor.map f = (F.map a.toLoc).toFunctor.map g := by
  constructor
  · intro h
    obtain ⟨k, c, d, ac, bc, hac, hbc, hac', hbc', H⟩ := homMk_eq_homMk_iff.1 h
    obtain rfl : ac = bc := hac.symm.trans hbc
    exact ⟨k, ac, by simpa only [pushHom_map] using H⟩
  · rintro ⟨k, a, h⟩
    rw [ι_map_eq_homMk f a, ι_map_eq_homMk g a, h]

/-- If the transition functors out of the stage `j` are faithful, so is the functor from `F j` to
the 2-colimit. -/
theorem faithful_ι (h : ∀ ⦃k : J⦄ (a : j ⟶ k), (F.map a.toLoc).toFunctor.Faithful) :
    (ι F j).Faithful where
  map_injective hfg := by
    obtain ⟨k, a, ha⟩ := ι_map_eq_ι_map_iff.1 hfg
    exact (h a).map_injective ha

/-- If the transition functors out of the stage `j` are full, so is the functor from `F j` to the
2-colimit. -/
theorem full_ι (h : ∀ ⦃k : J⦄ (a : j ⟶ k), (F.map a.toLoc).toFunctor.Full) :
    (ι F j).Full where
  map_surjective {X Y} f := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    obtain ⟨g, hg⟩ := (h (a ≫ IsFiltered.coeqHom a b)).map_surjective
      (pushHom φ (IsFiltered.coeqHom a b) _ _ rfl (IsFiltered.coeq_condition a b).symm)
    exact ⟨g, (ι_map_eq_homMk g (a ≫ IsFiltered.coeqHom a b)).trans
      ((congrArg _ hg).trans (homMk_pushHom φ _ _ _ _ _))⟩

/-- The functors from the stages are compatible with the transition functors. -/
noncomputable def ιCompIso (a : i ⟶ j) : (F.map a.toLoc).toFunctor ⋙ ι F j ≅ ι F i :=
  NatIso.ofComponents (fun X ↦ isoMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩)
    (𝟙 j) a ((Cat.Hom.toNatIso (F.mapComp' a.toLoc (𝟙 j).toLoc a.toLoc (by aesop))).app X).symm)
    (fun {X Y} f ↦ by
      -- The components of `NatIso.ofComponents` are `isoMk`, whose `hom` is `homMk` by definition.
      change (ι F j).map ((F.map a.toLoc).toFunctor.map f) ≫ homMk (𝟙 j) a _ =
        homMk (𝟙 j) a _ ≫ (ι F i).map f
      rw [ι_map_eq_homMk f a, ι_map_eq_homMk _ (𝟙 j), homMk_comp_homMk, homMk_comp_homMk]
      exact congrArg (homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, Y⟩) (𝟙 j) a)
        (F.mapComp'_inv_naturality a.toLoc (𝟙 j).toLoc a.toLoc (by aesop) f))

/-- The component of `ιCompIso a` at `X`, given at the stage `j`. -/
theorem ιCompIso_hom_app (a : i ⟶ j) (X : F.obj (.mk i)) :
    (ιCompIso a).hom.app X =
      homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) (𝟙 j) a
        ((F.mapComp' a.toLoc (𝟙 j).toLoc a.toLoc (by aesop)).inv.toNatTrans.app X) :=
  (rfl)

/-- The component of the inverse of `ιCompIso a` at `X`, given at the stage `j`. -/
theorem ιCompIso_inv_app (a : i ⟶ j) (X : F.obj (.mk i)) :
    (ιCompIso a).inv.app X =
      homMk (X := ⟨i, X⟩) (Y := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) a (𝟙 j)
        ((F.mapComp' a.toLoc (𝟙 j).toLoc a.toLoc (by aesop)).hom.toNatTrans.app X) :=
  (rfl)

/-- The isomorphism for an identity is given by the coherence isomorphism `F (𝟙 i) ≅ 𝟭` of `F`. -/
theorem ιCompIso_id_hom_app (X : F.obj (.mk i)) :
    (ιCompIso (𝟙 i)).hom.app X = (ι F i).map ((F.mapId (.mk i)).hom.toNatTrans.app X) := by
  rw [ιCompIso_hom_app]
  refine congrArg (homMk (X := ⟨i, (F.map (𝟙 i).toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩)
    (𝟙 i) (𝟙 i)) ?_
  exact (F.mapComp'_id_comp_inv_app (𝟙 (.mk i)) X).trans (by simp)

/-- The isomorphism for a composite `a ≫ b` is the composite of the isomorphisms for `b` and for
`a`, up to the coherence isomorphism `F (a ≫ b) ≅ F a ⋙ F b` of `F`. -/
theorem ιCompIso_comp_hom_app (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (ιCompIso ab).hom.app X =
      (ι F k).map ((F.mapComp' a.toLoc b.toLoc ab.toLoc (by aesop)).hom.toNatTrans.app X) ≫
        (ιCompIso b).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (ιCompIso a).hom.app X := by
  have h₁ := F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app a.toLoc (𝟙 j).toLoc b.toLoc a.toLoc
    b.toLoc ab.toLoc (by aesop) (by aesop) (by aesop) X
  have h₂ := F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app a.toLoc b.toLoc (𝟙 k).toLoc ab.toLoc
    b.toLoc ab.toLoc (by aesop) (by aesop) (by aesop) X
  have h₃ : (ιCompIso a).hom.app X =
      homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) b ab
        ((F.mapComp' a.toLoc b.toLoc ab.toLoc (by aesop)).inv.toNatTrans.app X) := by
    rw [ιCompIso_hom_app]
    refine (homMk_pushHom (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) _ b b ab
      (Category.id_comp b) h).symm.trans
        (congrArg (homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) b ab) ?_)
    dsimp only [pushHom]
    rw [h₁]
    simp [← reassoc_of% Cat.Hom₂.comp_app]
  rw [h₃, ιCompIso_hom_app, ιCompIso_hom_app, ι_map_eq_homMk _ (𝟙 k), homMk_comp_homMk,
    homMk_comp_homMk]
  refine congrArg (homMk (X := ⟨k, (F.map ab.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) (𝟙 k) ab) ?_
  rw [← h₂, ← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app, Iso.hom_inv_id]
  simp

end FilteredTwoColimit

end CategoryTheory
