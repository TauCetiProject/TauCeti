/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Basic
import TauCeti.CategoryTheory.NatTrans

/-!
# The category of the 2-colimit of a filtered diagram of categories

Let `J` be a filtered category and let `F` be a pseudofunctor from `J` to `Cat`: a category `F j`
for each `j`, a functor `F a : F i ⥤ F j` for each `a : i ⟶ j`, and coherent isomorphisms
`F (a ≫ b) ≅ F a ⋙ F b` and `F (𝟙 i) ≅ 𝟭`. This file constructs the category
`FilteredTwoColimit F` that models the 2-colimit, with the functors from the stages and their
comparison isomorphisms. The universal property is not proved in this file.

An object is a pair `(i, X)` with `X` in `F i`. A morphism `(i, X) ⟶ (j, Y)` is given by arrows
`a : i ⟶ k` and `b : j ⟶ k` and a morphism `F a X ⟶ F b Y` in `F k`. Two such data give the same
morphism when they agree at a later stage.

This is the language of descent to a finite stage, for instance for the finite étale algebras over a
filtered colimit of rings, where base change is functorial only up to isomorphism.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit`: the category that models the 2-colimit.
* `TauCeti.CategoryTheory.FilteredTwoColimit.homMk`: the morphism given by a morphism at a stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.liftHom`: a function on morphisms, given at the
  stages.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ι`: the functor from a stage to the 2-colimit.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompIso`: the isomorphism `F a ⋙ ι j ≅ ι i` for
  `a : i ⟶ j`.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.exists_homMk`: every morphism comes from a stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.exists_homMk_pair`: two arrows between pairs from
  common source and target stages have representatives over a common cospan.
* `TauCeti.CategoryTheory.FilteredTwoColimit.homMk_eq_homMk_iff`: two morphisms given at stages are
  equal exactly when they agree at a later stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompIso_id_hom_app`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.ιCompIso_comp_hom_app`: the isomorphisms `ιCompIso` are
  compatible with the coherence isomorphisms of `F`.
* `TauCeti.CategoryTheory.FilteredTwoColimit.faithful_ι`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.full_ι`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.essSurj_ι`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.isEquivalence_ι`: criteria for the stage functor.
* `TauCeti.CategoryTheory.FilteredTwoColimit.equivConst`: the colimit of a constant diagram.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207, 2020, Lecture 7, Remark 7.4.7.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

variable (F) in
/-- The type of objects of the category that models the 2-colimit of a pseudofunctor `F` from a
filtered category `J` to `Cat`: pairs of a stage `j` and an object of `F j`. The category structure
is `TauCeti.CategoryTheory.FilteredTwoColimit.instCategory`. -/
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
private abbrev compAt (r : HomRep X Y) (s : HomRep Y Z) {l : J} (c : r.k ⟶ l) (d : s.k ⟶ l)
    (w : r.b ≫ c = s.a ≫ d) : HomRep X Z :=
  ⟨l, r.a ≫ c, s.b ≫ d,
    pushHom r.φ c _ (r.b ≫ c) rfl rfl ≫ pushHom s.φ d (r.b ≫ c) _ w.symm rfl⟩

/-- Equivalence of representatives is reflexive. -/
lemma Rel.refl (r : HomRep X Y) : Rel r r :=
  ⟨r.k, 𝟙 _, 𝟙 _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Equal representatives are equivalent. -/
lemma Rel.of_eq {r s : HomRep X Y} (h : r = s) : Rel r s :=
  h ▸ .refl r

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

omit [IsFilteredOrEmpty J] in
/-- The composite at a stage, with free names for the arrows to the stage. -/
private lemma compAt_eq (r : HomRep X Y) (s : HomRep Y Z) {l : J} (c : r.k ⟶ l) (d : s.k ⟶ l)
    (w : r.b ≫ c = s.a ≫ d) {a : X.stage ⟶ l} (b : Y.stage ⟶ l) {z : Z.stage ⟶ l}
    (ha : r.a ≫ c = a) (hb : r.b ≫ c = b) (hz : s.b ≫ d = z) :
    r.compAt s c d w =
      ⟨l, a, z, pushHom r.φ c a b ha hb ≫ pushHom s.φ d b z (w.symm.trans hb) hz⟩ := by
  subst ha hb hz
  rfl

omit [IsFilteredOrEmpty J] in
/-- The transport of a composite is the composite of the transports. -/
private lemma pushHom_compAt (r : HomRep X Y) (s : HomRep Y Z) {l m : J} (c : r.k ⟶ l)
    (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (e : l ⟶ m) {a : X.stage ⟶ m} (b : Y.stage ⟶ m)
    {z : Z.stage ⟶ m} (ha : (r.a ≫ c) ≫ e = a) (hb : r.b ≫ c ≫ e = b) (hz : (s.b ≫ d) ≫ e = z) :
    pushHom (r.compAt s c d w).φ e a z ha hz =
      pushHom r.φ (c ≫ e) a b (by rw [← ha, Category.assoc]) hb ≫
        pushHom s.φ (d ≫ e) b z (by rw [← hb, reassoc_of% w]) (by rw [← hz, Category.assoc]) := by
  rw [pushHom_comp _ _ _ _ b _ _ (by rw [← hb, Category.assoc])]
  simp only [pushHom_pushHom]

omit [IsFilteredOrEmpty J] in
/-- The identity is a left unit for the composition at a stage. -/
private lemma id_compAt (r : HomRep X Y) (w : 𝟙 X.stage ≫ r.a = r.a ≫ 𝟙 r.k) :
    compAt ⟨X.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩ r r.a (𝟙 r.k) w = r := by
  refine (compAt_eq ⟨X.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩ r r.a (𝟙 r.k) w (a := r.a) r.a (z := r.b)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)).trans
      (congrArg (HomRep.mk r.k r.a r.b) ?_)
  rw [pushHom_id_hom, pushHom_id, Category.id_comp]

omit [IsFilteredOrEmpty J] in
/-- The identity is a right unit for the composition at a stage. -/
private lemma compAt_id (r : HomRep X Y) (w : r.b ≫ 𝟙 r.k = 𝟙 Y.stage ≫ r.b) :
    compAt r ⟨Y.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩ (𝟙 r.k) r.b w = r := by
  refine (compAt_eq r ⟨Y.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩ (𝟙 r.k) r.b w (a := r.a) r.b (z := r.b)
    (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)).trans
      (congrArg (HomRep.mk r.k r.a r.b) ?_)
  rw [pushHom_id_hom, pushHom_id, Category.comp_id]

omit [IsFilteredOrEmpty J] in
/-- The composition at a stage is associative. -/
private lemma compAt_assoc (r : HomRep X Y) (s : HomRep Y Z) (t : HomRep Z W) {l m : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (e : l ⟶ m) (f : t.k ⟶ m)
    (w₁ : (s.b ≫ d) ≫ e = t.a ≫ f) (w₂ : s.b ≫ d ≫ e = t.a ≫ f)
    (w₃ : r.b ≫ c ≫ e = (s.a ≫ d ≫ e) ≫ 𝟙 m) :
    (r.compAt s c d w).compAt t e f w₁ = r.compAt (s.compAt t (d ≫ e) f w₂) (c ≫ e) (𝟙 m) w₃ := by
  rw [compAt_eq (r.compAt s c d w) t e f w₁ (a := r.a ≫ c ≫ e) (s.b ≫ d ≫ e) (z := t.b ≫ f)
      (Category.assoc _ _ _) (Category.assoc _ _ _) rfl,
    compAt_eq r (s.compAt t (d ≫ e) f w₂) (c ≫ e) (𝟙 m) w₃ (a := r.a ≫ c ≫ e) (r.b ≫ c ≫ e)
      (z := t.b ≫ f) rfl rfl (Category.comp_id _),
    pushHom_compAt r s c d w e (r.b ≫ c ≫ e) _ rfl,
    pushHom_compAt s t (d ≫ e) f w₂ (𝟙 m) (s.b ≫ d ≫ e) _ (by simp)]
  simp only [Category.comp_id, Category.assoc]

omit [IsFilteredOrEmpty J] in
/-- A composite does not change under transport to a later stage. -/
private lemma compAt_rel_compAt_comp (r : HomRep X Y) (s : HomRep Y Z) {l m : J} (c : r.k ⟶ l)
    (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (e : l ⟶ m) :
    Rel (r.compAt s c d w) (r.compAt s (c ≫ e) (d ≫ e) (by rw [reassoc_of% w])) :=
  ⟨m, e, 𝟙 m, _, _, Category.assoc _ _ _, Category.assoc _ _ _, Category.comp_id _,
    Category.comp_id _, (pushHom_compAt r s c d w e _ _ rfl _).trans (pushHom_id _).symm⟩

/-- The class of a composite does not depend on the stage at which the representatives are
composed. -/
private lemma compAt_rel_compAt (r : HomRep X Y) (s : HomRep Y Z) {l l' : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (c' : r.k ⟶ l') (d' : s.k ⟶ l')
    (w' : r.b ≫ c' = s.a ≫ d') : Rel (r.compAt s c d w) (r.compAt s c' d' w') := by
  obtain ⟨m, x, x', hc, hd⟩ := IsFiltered.bowtie c c' d d'
  have h := compAt_rel_compAt_comp r s c d w x
  simp only [hc, hd] at h
  exact h.trans (compAt_rel_compAt_comp r s c' d' w' x').symm

/-- The class of a composite does not depend on the representative of the first morphism. -/
private lemma Rel.compAt_left {r r' : HomRep X Y} (h : Rel r r') (s : HomRep Y Z) {l l' : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (c' : r'.k ⟶ l') (d' : s.k ⟶ l')
    (w' : r'.b ≫ c' = s.a ≫ d') : Rel (r.compAt s c d w) (r'.compAt s c' d' w') := by
  obtain ⟨m, e, e', ae, be, hr, hr', hs, hs', h⟩ := h
  obtain ⟨n, x, y, hxy⟩ := IsFiltered.span be s.a
  have H := congrArg (fun φ ↦ pushHom φ x (ae ≫ x) (be ≫ x) rfl rfl) h
  simp only [pushHom_pushHom] at H
  refine (compAt_rel_compAt r s c d w (e ≫ x) y (by rw [← hxy, ← hr', Category.assoc])).trans
    (.trans ?_ (compAt_rel_compAt r' s (e' ≫ x) y (by rw [← hxy, ← hs', Category.assoc]) c' d' w'))
  rw [compAt_eq r s _ _ _ (a := ae ≫ x) (be ≫ x) (by rw [← hr, Category.assoc])
      (by rw [← hr', Category.assoc]) rfl,
    compAt_eq r' s _ _ _ (a := ae ≫ x) (be ≫ x) (by rw [← hs, Category.assoc])
      (by rw [← hs', Category.assoc]) rfl, H]
  exact .refl _

/-- The class of a composite does not depend on the representative of the second morphism. -/
private lemma Rel.compAt_right (r : HomRep X Y) {s s' : HomRep Y Z} (h : Rel s s') {l l' : J}
    (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) (c' : r.k ⟶ l') (d' : s'.k ⟶ l')
    (w' : r.b ≫ c' = s'.a ≫ d') : Rel (r.compAt s c d w) (r.compAt s' c' d' w') := by
  obtain ⟨m, e, e', ae, be, hr, hr', hs, hs', h⟩ := h
  obtain ⟨n, x, y, hxy⟩ := IsFiltered.span r.b ae
  have H := congrArg (fun φ ↦ pushHom φ y (ae ≫ y) (be ≫ y) rfl rfl) h
  simp only [pushHom_pushHom] at H
  refine (compAt_rel_compAt r s c d w x (e ≫ y) (by rw [hxy, ← hr, Category.assoc])).trans
    (.trans ?_ (compAt_rel_compAt r s' x (e' ≫ y) (by rw [hxy, ← hs, Category.assoc]) c' d' w'))
  rw [compAt_eq r s _ _ _ (ae ≫ y) (z := be ≫ y) rfl hxy (by rw [← hr', Category.assoc]),
    compAt_eq r s' _ _ _ (ae ≫ y) (z := be ≫ y) rfl hxy (by rw [← hs', Category.assoc]), H]
  exact .refl _

section Comp

variable (r : HomRep X Y) (s : HomRep Y Z)

/-- A chosen stage at which two representatives can be composed. -/
private noncomputable def compStage : J := (IsFiltered.span r.b s.a).choose

/-- The arrow from the stage of the first representative to the chosen stage. -/
private noncomputable def compLeft : r.k ⟶ compStage r s :=
  (IsFiltered.span r.b s.a).choose_spec.choose

/-- The arrow from the stage of the second representative to the chosen stage. -/
private noncomputable def compRight : s.k ⟶ compStage r s :=
  (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose

/-- The two arrows to the chosen stage agree on the stage of the middle object. -/
private lemma compLeft_w : r.b ≫ compLeft r s = s.a ≫ compRight r s :=
  (IsFiltered.span r.b s.a).choose_spec.choose_spec.choose_spec

/-- The composite of two representatives, at a chosen common later stage. -/
noncomputable def comp : HomRep X Z :=
  r.compAt s (compLeft r s) (compRight r s) (compLeft_w r s)

/-- The chosen composite is equivalent to the composite at any common later stage. -/
private lemma comp_rel_compAt {l : J} (c : r.k ⟶ l) (d : s.k ⟶ l) (w : r.b ≫ c = s.a ≫ d) :
    Rel (r.comp s) (r.compAt s c d w) :=
  compAt_rel_compAt r s _ _ (compLeft_w r s) c d w

end Comp

/-- Composition respects the equivalence of representatives. -/
lemma Rel.comp {r r' : HomRep X Y} {s s' : HomRep Y Z} (hr : Rel r r') (hs : Rel s s') :
    Rel (r.comp s) (r'.comp s') :=
  (hr.compAt_left s _ _ (compLeft_w r s) _ _ (compLeft_w r' s)).trans
    (hs.compAt_right r' _ _ (compLeft_w r' s) _ _ (compLeft_w r' s'))

end HomRep

variable [IsFilteredOrEmpty J]

/-- The category structure on the 2-colimit. -/
noncomputable instance instCategory : Category (FilteredTwoColimit F) where
  Hom X Y := Quotient (HomRep.setoid X Y)
  id X := Quotient.mk _ ⟨X.stage, 𝟙 _, 𝟙 _, 𝟙 _⟩
  comp := Quotient.map₂ HomRep.comp fun _ _ hr _ _ hs ↦ HomRep.Rel.comp hr hs
  id_comp := by
    rintro X Y ⟨r⟩
    exact Quotient.sound ((HomRep.comp_rel_compAt _ r r.a (𝟙 _) (by simp)).trans
      (.of_eq (r.id_compAt _)))
  comp_id := by
    rintro X Y ⟨r⟩
    exact Quotient.sound ((HomRep.comp_rel_compAt r _ (𝟙 _) r.b (by simp)).trans
      (.of_eq (r.compAt_id _)))
  assoc := by
    rintro X Y Z W ⟨r⟩ ⟨s⟩ ⟨t⟩
    obtain ⟨l, c, d, w⟩ := IsFiltered.span r.b s.a
    obtain ⟨m, e, f, w'⟩ := IsFiltered.span (s.b ≫ d) t.a
    have w₂ : s.b ≫ d ≫ e = t.a ≫ f := by rw [← w', Category.assoc]
    have w₃ : r.b ≫ c ≫ e = (s.a ≫ d ≫ e) ≫ 𝟙 m := by simp [reassoc_of% w]
    exact Quotient.sound ((((HomRep.comp_rel_compAt r s c d w).comp (.refl t)).trans
      (HomRep.comp_rel_compAt _ t e f w')).trans
        ((HomRep.Rel.of_eq (HomRep.compAt_assoc r s t c d w e f w' w₂ w₃)).trans
          (((HomRep.Rel.refl r).comp (HomRep.comp_rel_compAt s t (d ≫ e) f w₂)).trans
            (HomRep.comp_rel_compAt r _ (c ≫ e) (𝟙 m) w₃)).symm))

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

/-- Induction on morphisms of the 2-colimit: it is enough to consider morphisms at the stages. -/
@[elab_as_elim]
theorem hom_induction_on {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (h : ∀ ⦃k : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj),
      P (homMk a b φ)) : P f := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
  exact h a b φ

/-- A function on the morphisms `X ⟶ Y` of the 2-colimit, given by a function on the morphisms at
the stages that does not change under transport to a later stage. -/
def liftHom {α : Sort*}
    (g : ∀ ⦃k : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k),
      ((F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) → α)
    (hg : ∀ ⦃k l : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
      (c : k ⟶ l) (ac : X.stage ⟶ l) (bc : Y.stage ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc),
      g ac bc (pushHom φ c ac bc ha hb) = g a b φ) : (X ⟶ Y) → α :=
  Quotient.lift (fun r ↦ g r.a r.b r.φ) (by
    rintro r s ⟨l, c, d, ac, bc, hr, hr', hs, hs', h⟩
    rw [← hg r.a r.b r.φ c ac bc hr hr', h, hg])

/-- The value of `TauCeti.CategoryTheory.FilteredTwoColimit.liftHom` on a morphism given at a
stage. -/
@[simp]
theorem liftHom_homMk {α : Sort*}
    (g : ∀ ⦃k : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k),
      ((F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) → α)
    (hg : ∀ ⦃k l : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
      (c : k ⟶ l) (ac : X.stage ⟶ l) (bc : Y.stage ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc),
      g ac bc (pushHom φ c ac bc ha hb) = g a b φ) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    liftHom g hg (homMk a b φ) = g a b φ :=
  (rfl)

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
    (congrArg (Quotient.mk _) ?_)
  refine (HomRep.compAt_eq ⟨k, a, b, φ⟩ ⟨k, b, c, ψ⟩ (𝟙 k) (𝟙 k) rfl (a := a) b (z := c)
    (Category.comp_id a) (Category.comp_id b) (Category.comp_id c)).trans
      (congrArg (HomRep.mk k a c) ?_)
  rw [pushHom_id, pushHom_id]

/-- A morphism given by an isomorphism at a stage is an isomorphism. -/
def isoMk (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (e : (F.map a.toLoc).toFunctor.obj X.obj ≅ (F.map b.toLoc).toFunctor.obj Y.obj) : X ≅ Y where
  hom := homMk a b e.hom
  inv := homMk b a e.inv

/-- The forward morphism of `isoMk`. -/
@[simp]
theorem isoMk_hom (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (e : (F.map a.toLoc).toFunctor.obj X.obj ≅ (F.map b.toLoc).toFunctor.obj Y.obj) :
    (isoMk a b e).hom = homMk a b e.hom :=
  (rfl)

/-- The inverse morphism of `isoMk`. -/
@[simp]
theorem isoMk_inv (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (e : (F.map a.toLoc).toFunctor.obj X.obj ≅ (F.map b.toLoc).toFunctor.obj Y.obj) :
    (isoMk a b e).inv = homMk b a e.inv :=
  (rfl)

variable (F) in
/-- The functor from the stage `j` to the 2-colimit. It is exposed because the types of the
morphisms out of `(ι F j).obj X` mention the stage and the object of `(ι F j).obj X`. -/
@[expose, implicit_reducible, simps obj_stage obj_obj]
def ι (j : J) : F.obj (.mk j) ⥤ FilteredTwoColimit F where
  obj X := ⟨j, X⟩
  map f := homMk (𝟙 j) (𝟙 j) ((F.map (𝟙 j).toLoc).toFunctor.map f)
  map_id X := by rw [CategoryTheory.Functor.map_id]; exact homMk_id (X := ⟨j, X⟩) (𝟙 j)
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

/-- All equations in a finite family that hold in the colimit hold at one later stage. -/
theorem exists_forall_map_eq_of_ι_map_eq {I : Type*} [Finite I] {k : J}
    (X Y : I → F.obj (.mk k)) (φ ψ : ∀ i, X i ⟶ Y i)
    (h : ∀ i, (ι F k).map (φ i) = (ι F k).map (ψ i)) :
    ∃ (l : J) (c : k ⟶ l), ∀ i,
      (F.map c.toLoc).toFunctor.map (φ i) = (F.map c.toLoc).toFunctor.map (ψ i) := by
  choose m a ha using fun i ↦ ι_map_eq_ι_map_iff.mp (h i)
  obtain ⟨l, c, d, hd⟩ := IsFiltered.wideSpan a
  refine ⟨l, c, fun i ↦ ?_⟩
  rw [← pushHom_map (φ i) (d i) c (hd i), ← pushHom_map (ψ i) (d i) c (hd i), ha i]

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
    (𝟙 j) a (F.compIso a (𝟙 j) a (Category.comp_id a) X).symm)
    (fun {X Y} f ↦ by
      -- The components of `NatIso.ofComponents` are `isoMk`, whose `hom` is `homMk` by definition.
      change (ι F j).map ((F.map a.toLoc).toFunctor.map f) ≫ homMk (𝟙 j) a _ =
        homMk (𝟙 j) a _ ≫ (ι F i).map f
      rw [ι_map_eq_homMk f a, ι_map_eq_homMk _ (𝟙 j), homMk_comp_homMk, homMk_comp_homMk]
      exact congrArg (homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, Y⟩) (𝟙 j) a)
        (F.compIso_inv_naturality a (𝟙 j) a (Category.comp_id a) f))

/-- If the transition functors out of `j` are essentially surjective, so is the stage functor. -/
theorem essSurj_ι (j : J)
    (h : ∀ ⦃k : J⦄ (a : j ⟶ k), (F.map a.toLoc).toFunctor.EssSurj) :
    (ι F j).EssSurj := ⟨fun X ↦ by
  obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs X.stage j
  obtain ⟨Y, ⟨e⟩⟩ := (h b).mem_essImage ((F.map a.toLoc).toFunctor.obj X.obj)
  exact ⟨Y, ⟨((ιCompIso b).app Y).symm ≪≫ (ι F k).mapIso e ≪≫ (ιCompIso a).app X.obj⟩⟩⟩

/-- The stage functor is an equivalence if all outgoing transition functors are equivalences. -/
theorem isEquivalence_ι (j : J)
    (h : ∀ ⦃k : J⦄ (a : j ⟶ k), (F.map a.toLoc).toFunctor.IsEquivalence) :
    (ι F j).IsEquivalence where
  faithful := faithful_ι fun _ a ↦ (h a).faithful
  full := full_ι fun _ a ↦ (h a).full
  essSurj := essSurj_ι j fun _ a ↦ (h a).essSurj

/-- The 2-colimit of the constant diagram with value `C` is equivalent to `C`. -/
@[expose]
noncomputable def equivConst (J : Type u) [Category.{v} J] [IsFiltered J] (C : Cat.{v', u'}) :
    FilteredTwoColimit ((Functor.const J).obj C).toPseudofunctor' ≌ C :=
  have := isEquivalence_ι (F := ((Functor.const J).obj C).toPseudofunctor')
    (IsFiltered.nonempty (C := J)).some fun _ _ ↦
      -- The constant pseudofunctor sends each arrow to the identity functor on `C`.
      inferInstanceAs (𝟭 C).IsEquivalence
  (ι ((Functor.const J).obj C).toPseudofunctor'
    (IsFiltered.nonempty (C := J)).some).asEquivalence.symm

/-- Every stage inclusion of the constant diagram realizes the inverse equivalence. -/
@[expose, simps! hom_app inv_app]
noncomputable def ιIsoEquivConstInverse {I : Type u} [Category.{v} I] [IsFiltered I]
    (j : I) (C : Cat.{v', u'}) :
    ι ((Functor.const I).obj C).toPseudofunctor' j ≅ (equivConst I C).inverse := by
  let j₀ := (IsFiltered.nonempty (C := I)).some
  let a := IsFiltered.leftToMax j j₀
  let b := IsFiltered.rightToMax j j₀
  -- In the constant diagram, both transitions to the common stage are identity functors.
  exact (ιCompIso (F := ((Functor.const I).obj C).toPseudofunctor') a).symm ≪≫
    ιCompIso (F := ((Functor.const I).obj C).toPseudofunctor') b

/-- The component of `ιCompIso a` at `X`, given at the stage `j`. -/
theorem ιCompIso_hom_app (a : i ⟶ j) (X : F.obj (.mk i)) :
    (ιCompIso a).hom.app X =
      homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) (𝟙 j) a
        (F.compIso a (𝟙 j) a (Category.comp_id a) X).inv :=
  (rfl)

/-- The component of the inverse of `ιCompIso a` at `X`, given at the stage `j`. -/
theorem ιCompIso_inv_app (a : i ⟶ j) (X : F.obj (.mk i)) :
    (ιCompIso a).inv.app X =
      homMk (X := ⟨i, X⟩) (Y := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) a (𝟙 j)
        (F.compIso a (𝟙 j) a (Category.comp_id a) X).hom :=
  (rfl)

/-- The component of `ιCompIso a` at `X`, given at any stage `k` after `j`. -/
theorem ιCompIso_hom_app_eq_homMk (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (ιCompIso a).hom.app X =
      homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) b ab
        (F.compIso a b ab h X).inv := by
  rw [ιCompIso_hom_app]
  refine (homMk_pushHom (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) _ b b ab
    (Category.id_comp b) h).symm.trans
      (congrArg (homMk (X := ⟨j, (F.map a.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) b ab) ?_)
  rw [pushHom_eq, F.map_compIso_inv_comp_compIso_inv a (𝟙 j) b a b ab (Category.comp_id a)
    (Category.id_comp b) h, Iso.hom_inv_id_assoc]

/-- The isomorphism for an identity is given by the coherence isomorphism `F (𝟙 i) ≅ 𝟭` of `F`. -/
theorem ιCompIso_id_hom_app (X : F.obj (.mk i)) :
    (ιCompIso (𝟙 i)).hom.app X = (ι F i).map (F.idIso X).hom := by
  rw [ιCompIso_hom_app, compIso_id_comp_inv, ι_map_eq_homMk _ (𝟙 i)]

/-- The isomorphism for a composite `a ≫ b` is the composite of the isomorphisms for `b` and for
`a`, up to the coherence isomorphism `F (a ≫ b) ≅ F a ⋙ F b` of `F`. -/
theorem ιCompIso_comp_hom_app (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (ιCompIso ab).hom.app X =
      (ι F k).map (F.compIso a b ab h X).hom ≫
        (ιCompIso b).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (ιCompIso a).hom.app X := by
  rw [ιCompIso_hom_app_eq_homMk a b ab h, ιCompIso_hom_app, ιCompIso_hom_app,
    ι_map_eq_homMk _ (𝟙 k), homMk_comp_homMk, homMk_comp_homMk]
  refine congrArg (homMk (X := ⟨k, (F.map ab.toLoc).toFunctor.obj X⟩) (Y := ⟨i, X⟩) (𝟙 k) ab) ?_
  rw [← F.map_compIso_inv_comp_compIso_inv a b (𝟙 k) ab b ab h (Category.comp_id b)
    (Category.comp_id ab), ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Two arrows with sources from one stage and targets from another admit representatives
over a single cospan, even when their endpoints differ. -/
theorem exists_homMk_pair {X X' : F.obj (.mk i)} {Y Y' : F.obj (.mk j)}
    (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y') :
    ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
      (ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y'),
      homMk a b φ = f ∧ homMk a b ψ = g := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
  obtain ⟨l, a', b', ψ, rfl⟩ := exists_homMk g
  obtain ⟨m, c, d, ha, hb⟩ := IsFiltered.bowtie a a' b b'
  exact ⟨m, a ≫ c, b ≫ c, pushHom φ c _ _ rfl rfl, pushHom ψ d _ _ ha.symm hb.symm,
    homMk_pushHom φ c _ _ rfl rfl, homMk_pushHom ψ d _ _ ha.symm hb.symm⟩

/-- Two parallel morphisms are represented by parallel morphisms at a common stage. -/
theorem exists_homMk₂ (f g : X ⟶ Y) :
    ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj),
      homMk a b φ = f ∧ homMk a b ψ = g :=
  exists_homMk_pair (F := F) (X := X.obj) (X' := X.obj) (Y := Y.obj) (Y' := Y.obj) f g

/-- A morphism maps to a monomorphism if every transition out of its stage maps it
to a monomorphism. -/
theorem mono_ι_map {U V : F.obj (.mk j)} (f : U ⟶ V)
    (h : ∀ {k : J} (a : j ⟶ k), Mono ((F.map a.toLoc).toFunctor.map f)) :
    Mono ((ι F j).map f) := by
  constructor
  intro Z u v huv
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
  rw [ι_map_eq_homMk f b, homMk_comp_homMk, homMk_comp_homMk] at huv
  obtain ⟨l, c, d, ac, bc, ha, hb, ha', hb', he⟩ := homMk_eq_homMk_iff.mp huv
  have := h bc
  rw [pushHom_comp φ _ c ac bc bc ha hb hb,
    pushHom_comp ψ _ d ac bc bc ha' hb' hb',
    pushHom_map, pushHom_map, cancel_mono] at he
  exact homMk_eq_homMk_iff.mpr ⟨l, c, d, ac, bc, ha, hb, ha', hb', he⟩

/-- Monomorphisms remain monic if the transitions out of the given stage preserve them. -/
instance preservesMonomorphisms_ι (j : J)
    [∀ {k : J} (a : j ⟶ k), (F.map a.toLoc).toFunctor.PreservesMonomorphisms] :
    (ι F j).PreservesMonomorphisms where
  preserves f _ := mono_ι_map f fun _ ↦ inferInstance

/-- A morphism maps to an epimorphism if every transition out of its stage maps it
to an epimorphism. -/
theorem epi_ι_map {U V : F.obj (.mk j)} (f : U ⟶ V)
    (h : ∀ {k : J} (a : j ⟶ k), Epi ((F.map a.toLoc).toFunctor.map f)) :
    Epi ((ι F j).map f) := by
  constructor
  intro Z u v huv
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
  rw [ι_map_eq_homMk f a, homMk_comp_homMk, homMk_comp_homMk] at huv
  obtain ⟨l, c, d, ac, bc, ha, hb, ha', hb', he⟩ := homMk_eq_homMk_iff.mp huv
  have := h ac
  rw [pushHom_comp _ φ c ac ac bc ha ha hb,
    pushHom_comp _ ψ d ac ac bc ha' ha' hb',
    pushHom_map, pushHom_map, cancel_epi] at he
  exact homMk_eq_homMk_iff.mpr ⟨l, c, d, ac, bc, ha, hb, ha', hb', he⟩

/-- Epimorphisms remain epic if the transitions out of the given stage preserve them. -/
instance preservesEpimorphisms_ι (j : J)
    [∀ {k : J} (a : j ⟶ k), (F.map a.toLoc).toFunctor.PreservesEpimorphisms] :
    (ι F j).PreservesEpimorphisms where
  preserves f _ := epi_ι_map f fun _ ↦ inferInstance

/-- Two composable morphisms of the 2-colimit are given by composable morphisms at one stage. -/
theorem exists_homMk_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ (k : J) (a : X.stage ⟶ k) (b : Y.stage ⟶ k) (c : Z.stage ⟶ k)
      (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
      (ψ : (F.map b.toLoc).toFunctor.obj Y.obj ⟶ (F.map c.toLoc).toFunctor.obj Z.obj),
      homMk a b φ = f ∧ homMk b c ψ = g := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
  obtain ⟨l, b', c, ψ, rfl⟩ := exists_homMk g
  obtain ⟨m, d, e, h⟩ := IsFiltered.span b b'
  exact ⟨m, a ≫ d, b ≫ d, c ≫ e, pushHom φ d _ _ rfl rfl, pushHom ψ e _ _ h.symm rfl,
    homMk_pushHom φ d _ _ rfl rfl, homMk_pushHom ψ e _ _ h.symm rfl⟩

/-- A morphism given by `φ` at a stage is the image of `φ`, composed with the isomorphisms between
the objects and their images at that stage. -/
theorem homMk_eq_ιCompIso_comp (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    homMk a b φ =
      (ιCompIso a).inv.app X.obj ≫ (ι F k).map φ ≫ (ιCompIso b).hom.app Y.obj := by
  rw [ιCompIso_hom_app, ιCompIso_inv_app, ι_map_eq_homMk φ (𝟙 k), homMk_comp_homMk,
    homMk_comp_homMk]
  exact congrArg (homMk a b) ((pushHom_id φ).symm.trans (pushHom_eq φ _ _ _ _ _))

variable {D : Type*} [Category D]

/-- Two natural transformations from a functor on the 2-colimit are equal if they agree on the
images of the stages. -/
theorem natTrans_ext {H K : FilteredTwoColimit F ⥤ D} {α β : H ⟶ K}
    (h : ∀ (j : J) (X : F.obj (.mk j)), α.app ((ι F j).obj X) = β.app ((ι F j).obj X)) : α = β :=
  NatTrans.ext (funext fun X ↦ h X.stage X.obj)

section

variable {A B : FilteredTwoColimit F ⥤ D}
    (e : ∀ X, A.obj X ≅ B.obj X)
    (stage : ∀ (i : J) {X Y : F.obj (.mk i)} (f : X ⟶ Y),
      A.map ((ι F i).map f) ≫ (e _).hom = (e _).hom ≫ B.map ((ι F i).map f))
    (comparison : ∀ {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)),
      A.map ((ιCompIso a).hom.app X) ≫ (e _).hom =
        (e _).hom ≫ B.map ((ιCompIso a).hom.app X))

/-- To compare functors out of a filtered 2-colimit, give isomorphisms on objects
natural for stage morphisms and for the comparisons with later stages. -/
noncomputable def isoOfStages : A ≅ B :=
  NatIso.ofComponents e (by
    rintro ⟨i, X⟩ ⟨j, Y⟩ f
    let σ (k : J) : ι F k ⋙ A ⟶ ι F k ⋙ B :=
      { app V := (e _).hom
        naturality _ _ g := stage k g }
    refine stageNaturalOfCommonPresentations (ι F) (fun _ _ a ↦ (F.map a.toLoc).toFunctor)
      (fun _ _ a ↦ ιCompIso a) σ ?_ ?_ (i := i) (j := j) X Y f
    · intro k l a V
      exact (A.mapIso ((ιCompIso a).app V)).eq_inv_comp.mpr (comparison a V)
    · intro k l V W g
      obtain ⟨m, a, b, φ, rfl⟩ := exists_homMk g
      refine ⟨m, a, b, φ, ?_⟩
      exact ((ιCompIso a).app V).inv_comp_eq.mp (homMk_eq_ιCompIso_comp a b φ).symm)

/-- The forward component is the given stage isomorphism's forward map. -/
@[simp] theorem isoOfStages_hom_app (X : FilteredTwoColimit F) :
    (isoOfStages e stage comparison).hom.app X = (e X).hom := (rfl)

/-- The inverse component is the inverse of the stage isomorphism. -/
@[simp] theorem isoOfStages_inv_app (X : FilteredTwoColimit F) :
    (isoOfStages e stage comparison).inv.app X = (e X).inv := (rfl)

end

end FilteredTwoColimit

end TauCeti.CategoryTheory
