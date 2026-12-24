/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Stack
import Mathlib.Tactic.Abel

/-!
# Objects of the stack `h¹/h⁰` as cocycles

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups whose quotient
groupoids form a prestack. An object of the stack `h¹/h⁰(K)` over `U` is a descent datum along a
covering family `(X i ⟶ U)`: sections `x i` of `E¹` over the members of the family and, over every
`T` with local sections `a : T ⟶ X i` and `b : T ⟶ X j` lying over the same `T ⟶ U`, a section
`r a b` of `E⁰` over `T` with `d (r a b) + x i|_T = x j|_T`. These sections are compatible with
restriction and satisfy `r a a = 0` and `r a b + r b b' = r a b'`. A morphism of such objects is
likewise a compatible family of sections of `E⁰`.

This file describes the objects and morphisms of
`Stackification.Obj J (Pseudofunctor.quotientGroupoid K) U`, which are those of the fibre of
`Pseudofunctor.quotientGroupoidStack K J` over `U`, in these terms, so that they can be constructed
and compared by equations between sections of `E⁰` and `E¹`.

## Main declarations

* `TauCeti.Stack.quotientGroupoidStack.sec`, `TauCeti.Stack.quotientGroupoidStack.transition`: the
  sections of `E¹` and of `E⁰` given by an object of `h¹/h⁰(K)`.
* `TauCeti.Stack.quotientGroupoidStack.ofCocycle`: the object of `h¹/h⁰(K)` with given sections.
* `TauCeti.Stack.quotientGroupoidStack.localLabel`: the sections of `E⁰` given by a morphism, which
  determine it (`TauCeti.Stack.quotientGroupoidStack.hom_ext`).
* `TauCeti.Stack.quotientGroupoidStack.homOfLabel`: the morphism with given sections of `E⁰`.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat
open Pseudofunctor.quotientGroupoid (objEquiv label homMk isoMk apply_label_add label_comp_of_left
  label_comp_of_right)

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U V : C}

section Obj

/-- The section of `E¹` over the member `A.X i` of the covering family of an object `A` of
`h¹/h⁰(K)`. -/
def sec (A : Obj.{v} J (quotientGroupoid K) U) (i : A.ι) : (K.obj (op (A.X i))).right :=
  (objEquiv _).symm (A.D.obj i)

/-- The section of `E⁰` given by the descent datum of an object `A` of `h¹/h⁰(K)` at local sections
`a` and `b` of its covering family over the same morphism to `U`. Its differential is the
difference of the restrictions of `sec A` along `b` and `a` (`d_transition_add`). -/
def transition (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄ ⦃i j : A.ι⦄ (a : T ⟶ A.X i)
    (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) : (K.obj (op T)).left :=
  label (X := .mk (op T)) (A.D.hom (a ≫ A.f i) a b rfl h.symm)

variable (A : Obj.{v} J (quotientGroupoid K) U)

/-- The descent isomorphisms of `A` are labelled by its transition sections. -/
@[simp]
lemma label_D_hom ⦃T : C⦄ ⦃i j : A.ι⦄ (q : T ⟶ U) (a : T ⟶ A.X i) (b : T ⟶ A.X j)
    (ha : a ≫ A.f i = q) (hb : b ≫ A.f j = q) :
    label (X := .mk (op T)) (A.D.hom q a b ha hb) = transition A a b (ha.trans hb.symm) := by
  subst ha
  rfl

variable ⦃T : C⦄ ⦃i j k : A.ι⦄

/-- The differential of a transition section is the difference of the sections of `E¹`. -/
lemma d_transition_add (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) :
    (K.obj (op T)).hom.hom (transition A a b h) + (K.map a.op).right.hom (sec A i) =
      (K.map b.op).right.hom (sec A j) := by
  have := apply_label_add (X := .mk (op T)) (A.D.hom (a ≫ A.f i) a b rfl h.symm)
  rwa [quotientGroupoid.objEquiv_symm_map_obj, quotientGroupoid.objEquiv_symm_map_obj] at this

/-- Precomposing two local sections over the same morphism to `U` with a morphism `g` gives local
sections over the same morphism to `U`. -/
lemma comp_comp_eq_of_eq {T' T Y Z : C} (g : T' ⟶ T) {a : T ⟶ Y} {b : T ⟶ Z} {f : Y ⟶ U}
    {f' : Z ⟶ U} (h : a ≫ f = b ≫ f') : (g ≫ a) ≫ f = (g ≫ b) ≫ f' := by
  rw [Category.assoc, h, Category.assoc]

/-- Transition sections are compatible with restriction. -/
@[simp]
lemma map_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) ⦃T' : C⦄
    (g : T' ⟶ T) :
    (K.map g.op).left.hom (transition A a b h) =
      transition A (g ≫ a) (g ≫ b) (comp_comp_eq_of_eq g h) := by
  rw [transition, ← quotientGroupoid.label_pullHom _ g (g ≫ a) (g ≫ b) rfl rfl,
    A.D.pullHom_hom g _ (g ≫ a ≫ A.f i) rfl _ _ rfl h.symm _ _ rfl rfl, label_D_hom]

/-- The transition section between a local section and itself is zero. -/
@[simp]
lemma transition_self (a : T ⟶ A.X i) (h : a ≫ A.f i = a ≫ A.f i) : transition A a a h = 0 := by
  rw [transition, A.D.hom_self _ _ rfl, quotientGroupoid.label_id]

/-- Transition sections satisfy the cocycle identity. -/
@[simp]
lemma transition_add_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (b' : T ⟶ A.X k)
    (h : a ≫ A.f i = b ≫ A.f j) (h' : b ≫ A.f j = b' ≫ A.f k) :
    transition A a b h + transition A b b' h' = transition A a b' (h.trans h') := by
  have := congrArg (label (X := .mk (op T)))
    (A.D.hom_comp (a ≫ A.f i) a b b' rfl h.symm (h.trans h').symm)
  simpa only [quotientGroupoid.label_comp, label_D_hom] using this

/-- Exchanging the local sections negates a transition section. -/
@[simp]
lemma neg_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) :
    -transition A a b h = transition A b a h.symm :=
  neg_eq_of_add_eq_zero_right (by rw [transition_add_transition, transition_self])

/-- Over a fixed `T`, the transition sections of `A` are the differences `s b - s a` of a family of
sections `s` of `E⁰` indexed by the local sections of `A`. -/
lemma exists_transition_eq_sub (T : C) :
    ∃ s : ∀ ⦃i : A.ι⦄, (T ⟶ A.X i) → (K.obj (op T)).left, ∀ ⦃i j : A.ι⦄ (a : T ⟶ A.X i)
      (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j), transition A a b h = s b - s a := by
  -- Choose a local section `c q` over each `q : T ⟶ U` which has one, and compare with it.
  have key (q : T ⟶ U) : ∃ s : ∀ ⦃i : A.ι⦄, (T ⟶ A.X i) → (K.obj (op T)).left,
      ∀ ⦃i j : A.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j),
        a ≫ A.f i = q → transition A a b h = s b - s a := by
    classical
    by_cases hq : ∃ (k : A.ι) (c : T ⟶ A.X k), c ≫ A.f k = q
    · obtain ⟨k, c, hc⟩ := hq
      refine ⟨fun i a ↦ if ha : c ≫ A.f k = a ≫ A.f i then transition A c a ha else 0,
        fun i j a b h ha ↦ ?_⟩
      beta_reduce
      rw [dite_eq_left (hc.trans ha.symm), dite_eq_left ((hc.trans ha.symm).trans h),
        eq_sub_iff_add_eq', transition_add_transition]
    · exact ⟨fun _ _ ↦ 0, fun i _ a _ _ ha ↦ (hq ⟨i, a, ha⟩).elim⟩
  choose s hs using key
  exact ⟨fun i a ↦ s (a ≫ A.f i) a, fun i j a b h ↦ by
    beta_reduce
    rw [hs _ a b h rfl, h]⟩

end Obj

section OfCocycle

variable {ι : Type v} {X : ι → C} (f : ∀ i, X i ⟶ U) (hf : Sieve.ofArrows X f ∈ J U)
  (x : ∀ i, (K.obj (op (X i))).right)
  (r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j), a ≫ f i = b ≫ f j →
    (K.obj (op T)).left)
  (d_r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ f i = b ≫ f j),
    (K.obj (op T)).hom.hom (r a b h) + (K.map a.op).right.hom (x i) =
      (K.map b.op).right.hom (x j))
  (map_r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ f i = b ≫ f j) ⦃T' : C⦄
    (g : T' ⟶ T), (K.map g.op).left.hom (r a b h) =
      r (g ≫ a) (g ≫ b) (comp_comp_eq_of_eq g h))
  (r_self : ∀ ⦃T : C⦄ ⦃i : ι⦄ (a : T ⟶ X i), r a a rfl = 0)
  (r_add : ∀ ⦃T : C⦄ ⦃i j k : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (b' : T ⟶ X k)
    (h : a ≫ f i = b ≫ f j) (h' : b ≫ f j = b' ≫ f k),
    r a b h + r b b' h' = r a b' (h.trans h'))

/-- The descent datum for `quotientGroupoid K` along a family `f` given by sections `x i` of `E¹`
over its members and sections `r a b` of `E⁰`, which are compatible with restriction, relate the
restrictions of the `x i` and satisfy the cocycle identity. -/
def descentDataOfCocycle : (quotientGroupoid K).DescentData f where
  obj i := objEquiv _ (x i)
  hom T q i j a b ha hb := homMk (X := .mk (op T)) (r a b (ha.trans hb.symm)) (by
    rw [quotientGroupoid.objEquiv_symm_map_obj, quotientGroupoid.objEquiv_symm_map_obj,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact d_r _ _ _)
  pullHom_hom T' T g q q' hq i j a b ha hb ga gb hga hgb := by
    subst hga hgb
    apply quotientGroupoid.hom_ext
    rw [quotientGroupoid.label_pullHom, quotientGroupoid.label_homMk, quotientGroupoid.label_homMk]
    exact map_r a b _ g
  hom_self T q i a ha := by
    apply quotientGroupoid.hom_ext
    rw [quotientGroupoid.label_homMk, quotientGroupoid.label_id]
    exact r_self a
  hom_comp T q i j k a b b' ha hb hb' := by
    apply quotientGroupoid.hom_ext
    simp only [quotientGroupoid.label_comp, quotientGroupoid.label_homMk]
    exact r_add a b b' _ _

/-- The object of `h¹/h⁰(K)` over `U` given by a covering family `f`, sections `x i` of `E¹` over
its members and sections `r a b` of `E⁰` satisfying the cocycle identities. -/
abbrev ofCocycle : Obj.{v} J (quotientGroupoid K) U :=
  ⟨ι, X, f, hf, descentDataOfCocycle f x r d_r map_r r_self r_add⟩

/-- The sections of `ofCocycle` are the given ones. -/
@[simp]
lemma sec_ofCocycle (i : ι) : sec (ofCocycle f hf x r d_r map_r r_self r_add) i = x i :=
  (objEquiv _).symm_apply_apply _

/-- The transition sections of `ofCocycle` are the given ones. -/
@[simp]
lemma transition_ofCocycle ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j)
    (h : a ≫ f i = b ≫ f j) :
    transition (ofCocycle f hf x r d_r map_r r_self r_add) a b h = r a b h :=
  quotientGroupoid.label_homMk _ _

end OfCocycle

/-- The section of the object of `h¹/h⁰(K)` given by a section `x` of `E¹` over `U`, on the covering
family consisting of the identity of `U`, is `x`. -/
lemma sec_toObjFunctor_obj [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
    (x : (K.obj (op U)).right) (i : PUnit) :
    sec ((Obj.toObjFunctor.{v} J (quotientGroupoid K) U).obj (objEquiv (.mk (op U)) x)) i = x :=
  (quotientGroupoid.objEquiv_symm_map_obj _ _).trans (by simp)

/-- The transition sections of the object of `h¹/h⁰(K)` given by a section of `E¹` over `U` are
zero. -/
lemma transition_toObjFunctor_obj [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
    (x : (K.obj (op U)).right) ⦃T : C⦄ ⦃i j : PUnit⦄ (a b : T ⟶ U) (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    transition ((Obj.toObjFunctor.{v} J (quotientGroupoid K) U).obj (objEquiv (.mk (op U)) x))
      (i := i) (j := j) a b h = 0 := by
  obtain rfl : a = b := by simpa using h
  exact transition_self
    ((Obj.toObjFunctor.{v} J (quotientGroupoid K) U).obj (objEquiv (.mk (op U)) x)) a h

section Hom

variable [HasPullbacks C] [(quotientGroupoid K).IsPrestack J]
  {A B D : Obj.{v} J (quotientGroupoid K) U}

/-- The section of `E⁰` over `T` given by a morphism `φ : A ⟶ B` of `h¹/h⁰(K)` at local sections `a`
of `A` and `b` of `B` over the same morphism to `U`. -/
def localLabel (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j) : (K.obj (op T)).left :=
  label (X := .mk (op T)) (Obj.Hom.app φ a b h)

variable (φ : A ⟶ B) (ψ : B ⟶ D) ⦃T : C⦄ ⦃i i' : A.ι⦄ ⦃j j' : B.ι⦄ ⦃k : D.ι⦄

/-- The local evaluations of a morphism are labelled by `localLabel`. -/
@[simp]
lemma label_app (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    label (X := .mk (op T)) (Obj.Hom.app φ a b h) = localLabel φ a b h :=
  (rfl)

/-- The differential of a label of `φ : A ⟶ B` is the difference of the sections of `B` and `A`. -/
lemma d_localLabel_add (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    (K.obj (op T)).hom.hom (localLabel φ a b h) + (K.map a.op).right.hom (sec A i) =
      (K.map b.op).right.hom (sec B j) := by
  have := apply_label_add (X := .mk (op T)) (Obj.Hom.app φ a b h)
  rwa [quotientGroupoid.objEquiv_symm_map_obj, quotientGroupoid.objEquiv_symm_map_obj] at this

/-- The labels of a morphism are compatible with restriction. -/
@[simp]
lemma map_localLabel (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) ⦃T' : C⦄
    (g : T' ⟶ T) :
    (K.map g.op).left.hom (localLabel φ a b h) =
      localLabel φ (g ≫ a) (g ≫ b) (comp_comp_eq_of_eq g h) := by
  rw [localLabel, ← quotientGroupoid.label_pullHom _ g (g ≫ a) (g ≫ b) rfl rfl,
    Obj.Hom.pullHom_app, label_app]

/-- Adding a transition section of the source changes the local section of the source. -/
@[simp]
lemma transition_add_localLabel (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (b : T ⟶ B.X j)
    (h : a ≫ A.f i = a' ≫ A.f i') (h' : a' ≫ A.f i' = b ≫ B.f j) :
    transition A a a' h + localLabel φ a' b h' = localLabel φ a b (h.trans h') := by
  have := congrArg (label (X := .mk (op T)))
    (Obj.Hom.descentData_hom_comp_app φ (a ≫ A.f i) a a' b rfl h.symm h')
  simpa only [quotientGroupoid.label_comp, label_D_hom, label_app] using this

/-- Adding a transition section of the target changes the local section of the target. -/
@[simp]
lemma localLabel_add_transition (a : T ⟶ A.X i) (b : T ⟶ B.X j) (b' : T ⟶ B.X j')
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = b' ≫ B.f j') :
    localLabel φ a b h + transition B b b' h' = localLabel φ a b' (h.trans h') := by
  have := congrArg (label (X := .mk (op T)))
    (Obj.Hom.app_comp_descentData_hom φ (b ≫ B.f j) a b b' h rfl h'.symm)
  simpa only [quotientGroupoid.label_comp, label_D_hom, label_app] using this

/-- The labels of the identity are the transition sections. -/
@[simp]
lemma localLabel_id (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (h : a ≫ A.f i = a' ≫ A.f i') :
    localLabel (𝟙 A) a a' h = transition A a a' h :=
  congrArg (label (X := .mk (op T))) (Obj.id_app A a a' h)

/-- The label of a composite is the sum of labels through any local section `b` of the intermediate
object. -/
lemma localLabel_comp (a : T ⟶ A.X i) (b : T ⟶ B.X j) (d : T ⟶ D.X k)
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k) :
    localLabel (φ ≫ ψ) a d (h.trans h') = localLabel φ a b h + localLabel ψ b d h' :=
  (congrArg (label (X := .mk (op T))) (Obj.comp_app φ ψ a b d (h.trans h') h h')).trans
    (quotientGroupoid.label_comp _ _)

/-- The labels of the inverse of a morphism are the negatives of its labels. -/
@[simp]
lemma localLabel_inv [IsIso φ] (b : T ⟶ B.X j) (a : T ⟶ A.X i) (h : b ≫ B.f j = a ≫ A.f i) :
    localLabel (inv φ) b a h = -localLabel φ a b h.symm :=
  eq_neg_of_add_eq_zero_right (by
    rw [← localLabel_comp φ (inv φ) a b a h.symm h, IsIso.hom_inv_id, localLabel_id,
      transition_self])

variable {φ} in
/-- Morphisms of `h¹/h⁰(K)` are determined by their labels. -/
lemma hom_ext {φ' : A ⟶ B}
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (h : a ≫ A.f i = b ≫ B.f j), localLabel φ a b h = localLabel φ' a b h) : φ = φ' :=
  Obj.hom_ext fun _ _ _ a b h ↦ quotientGroupoid.hom_ext (H a b h)

variable {φ ψ} in
/-- A morphism of `h¹/h⁰(K)` is a composite if its labels are sums of labels. -/
lemma eq_comp_of_localLabel {χ : A ⟶ D}
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ ⦃k : D.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (d : T ⟶ D.X k) (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k),
      localLabel χ a d (h.trans h') = localLabel φ a b h + localLabel ψ b d h') : χ = φ ≫ ψ :=
  Obj.Hom.ext_of_sieve _ B.mem fun T i k a d w hq ↦ by
    obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hq
    refine quotientGroupoid.hom_ext (X := .mk (op T)) ?_
    exact (H a b d hb (hb.symm.trans w)).trans
      (localLabel_comp φ ψ a b d hb (hb.symm.trans w)).symm

/-- Over a fixed `T`, the labels of a morphism `φ : A ⟶ B` and the transition sections of `A` and
`B` are simultaneously differences of families of sections of `E⁰` indexed by the local sections of
`A` and of `B`. -/
lemma exists_localLabel_eq_sub (T : C) :
    ∃ (s : ∀ ⦃i : A.ι⦄, (T ⟶ A.X i) → (K.obj (op T)).left)
      (t : ∀ ⦃j : B.ι⦄, (T ⟶ B.X j) → (K.obj (op T)).left),
      (∀ ⦃i i' : A.ι⦄ (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (h : a ≫ A.f i = a' ≫ A.f i'),
        transition A a a' h = s a' - s a) ∧
      (∀ ⦃j j' : B.ι⦄ (b : T ⟶ B.X j) (b' : T ⟶ B.X j') (h : b ≫ B.f j = b' ≫ B.f j'),
        transition B b b' h = t b' - t b) ∧
      ∀ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j),
        localLabel φ a b h = t b - s a := by
  classical
  obtain ⟨s, hs⟩ := exists_transition_eq_sub A T
  obtain ⟨t, ht⟩ := exists_transition_eq_sub B T
  -- The labels of `φ` differ from `t b - s a` by a section `u q` depending only on `q : T ⟶ U`.
  have key (q : T ⟶ U) : ∃ u : (K.obj (op T)).left, ∀ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i)
      (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j), b ≫ B.f j = q →
        localLabel φ a b h = t b + u - s a := by
    by_cases hq : ∃ (i : A.ι) (j : B.ι) (a : T ⟶ A.X i) (b : T ⟶ B.X j),
        a ≫ A.f i = b ≫ B.f j ∧ b ≫ B.f j = q
    · obtain ⟨i₀, j₀, a₀, b₀, h₀, hq⟩ := hq
      refine ⟨localLabel φ a₀ b₀ h₀ + s a₀ - t b₀, fun i j a b h hb ↦ ?_⟩
      have ha : a ≫ A.f i = a₀ ≫ A.f i₀ := h.trans (hb.trans (hq.symm.trans h₀.symm))
      rw [← transition_add_localLabel φ a a₀ b ha (ha.symm.trans h),
        ← localLabel_add_transition φ a₀ b₀ b h₀ (hq.trans hb.symm), hs, ht]
      abel
    · exact ⟨0, fun i j a b h hb ↦ (hq ⟨i, j, a, b, h, hb⟩).elim⟩
  choose u hu using key
  refine ⟨s, fun j b ↦ t b + u (b ≫ B.f j), hs, fun j j' b b' h ↦ ?_, fun i j a b h ↦
    hu _ a b h rfl⟩
  beta_reduce
  rw [ht, h, add_sub_add_right_eq_sub]

variable {φ} in
/-- Two morphisms `A ⟶ B` of `h¹/h⁰(K)` are equal if their labels agree at those local sections of
`A` whose base lies in a given covering sieve `R`. Taking for `R` an intersection of the sieves
generated by the covering families of some objects, it suffices to compare the labels where these
objects also have local sections. -/
lemma hom_ext_of_sieve {φ' : A ⟶ B} {R : Sieve U} (hR : R ∈ J U)
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (h : a ≫ A.f i = b ≫ B.f j), R (a ≫ A.f i) → localLabel φ a b h = localLabel φ' a b h) :
    φ = φ' :=
  Obj.Hom.ext_of_sieve _ hR fun T _ _ a b h hR ↦
    quotientGroupoid.hom_ext (X := .mk (op T)) (H a b h hR)

section HomOfLabel

variable
  (r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j),
    a ≫ A.f i = b ≫ B.f j → (K.obj (op T)).left)
  (d_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j), (K.obj (op T)).hom.hom (r a b h) +
      (K.map a.op).right.hom (sec A i) = (K.map b.op).right.hom (sec B j))
  (map_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j) ⦃T' : C⦄ (g : T' ⟶ T), (K.map g.op).left.hom (r a b h) =
      r (g ≫ a) (g ≫ b) (comp_comp_eq_of_eq g h))
  (comm : ∀ ⦃T : C⦄ ⦃i i' : A.ι⦄ ⦃j j' : B.ι⦄ (a : T ⟶ A.X i) (a' : T ⟶ A.X i')
    (b : T ⟶ B.X j) (b' : T ⟶ B.X j') (h : a ≫ A.f i = b ≫ B.f j)
    (h' : a' ≫ A.f i' = b' ≫ B.f j') (ha : a ≫ A.f i = a' ≫ A.f i')
    (hb : b ≫ B.f j = b' ≫ B.f j'),
    transition A a a' ha + r a' b' h' = r a b h + transition B b b' hb)

/-- The morphism `A ⟶ B` of `h¹/h⁰(K)` with given labels `r a b`, which relate the sections of `A`
and `B` and are compatible with restriction and with the transition sections. -/
def homOfLabel : A ⟶ B :=
  Obj.Hom.ofApp (fun T _ _ a b h ↦ homMk (X := .mk (op T)) (r a b h) (by
      rw [quotientGroupoid.objEquiv_symm_map_obj, quotientGroupoid.objEquiv_symm_map_obj]
      exact d_r a b h))
    (fun T i j a b h T' g ga gb hga hgb ↦ by
      subst hga hgb
      apply quotientGroupoid.hom_ext
      rw [quotientGroupoid.label_pullHom, quotientGroupoid.label_homMk,
        quotientGroupoid.label_homMk]
      exact map_r a b h g)
    (fun T i i' j j' a a' b b' h h' ha ↦ by
      apply quotientGroupoid.hom_ext
      simp only [quotientGroupoid.label_comp, quotientGroupoid.label_homMk, label_D_hom]
      exact comm a a' b b' h h' ha (h.symm.trans (ha.trans h')))

/-- The labels of `homOfLabel r` are given by `r`. -/
@[simp]
lemma localLabel_homOfLabel (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    localLabel (homOfLabel r d_r map_r comm) a b h = r a b h :=
  (congrArg (label (X := .mk (op T))) (Obj.Hom.app_ofApp _ _ _ a b h)).trans
    (quotientGroupoid.label_homMk _ _)

end HomOfLabel

section GlobalSections

variable {i : A.ι} {j : B.ι} (a : U ⟶ A.X i) (b : U ⟶ B.X j)
  (ha : a ≫ A.f i = 𝟙 U) (hb : b ≫ B.f j = 𝟙 U) (c : (K.obj (op U)).left)
  (hc : (K.obj (op U)).hom.hom c + (K.map a.op).right.hom (sec A i) =
    (K.map b.op).right.hom (sec B j))

/-- Let `a` and `b` be sections over `U` of members of the covering families of `A` and `B`. A
section `c` of `E⁰` over `U` whose differential is the difference of the sections of `E¹` given by
`b` and `a` defines a morphism `A ⟶ B`: transport to `a`, add `c`, and transport back from `b`. -/
def homOfGlobalSections : A ⟶ B :=
  homOfLabel (fun T i' j' a' b' h ↦
      transition A a' ((a' ≫ A.f i') ≫ a) (by rw [Category.assoc, ha, Category.comp_id]) +
        (K.map (a' ≫ A.f i').op).left.hom c +
        transition B ((a' ≫ A.f i') ≫ b) b' (by rw [Category.assoc, hb, Category.comp_id, h]))
    (fun T i' j' a' b' h ↦ by
      have h₁ := d_transition_add A a' ((a' ≫ A.f i') ≫ a)
        (by rw [Category.assoc, ha, Category.comp_id])
      have h₂ := d_transition_add B ((a' ≫ A.f i') ≫ b) b'
        (by rw [Category.assoc, hb, Category.comp_id, h])
      have h₃ := congrArg (K.map (a' ≫ A.f i').op).right.hom hc
      rw [map_add, TwoTermComplex.map_right_apply_hom,
        TwoTermComplex.map_right_map_right, TwoTermComplex.map_right_map_right, ← op_comp,
        ← op_comp] at h₃
      rw [← h₂, ← h₃, ← h₁, map_add, map_add]
      abel)
    (fun T i' j' a' b' h T' g ↦ by
      simp only [map_add, map_transition, TwoTermComplex.map_left_map_left, ← op_comp,
        Category.assoc])
    (fun T i₁ i₂ j₁ j₂ a₁ a₂ b₁ b₂ h₁ h₂ h₃ h₄ ↦ by
      simp only [← h₃]
      rw [add_assoc _ _ (transition B b₁ b₂ h₄), transition_add_transition, ← add_assoc,
        ← add_assoc, transition_add_transition])

/-- The label of `homOfGlobalSections` at the given sections `a` and `b` is `c`. -/
@[simp]
lemma localLabel_homOfGlobalSections (h : a ≫ A.f i = b ≫ B.f j) :
    localLabel (homOfGlobalSections a b ha hb c hc) a b h = c := by
  refine (localLabel_homOfLabel _ _ _ _ a b h).trans ?_
  simp [ha]

end GlobalSections

end Hom

section Pullback

variable [HasPullbacks C]

/-- The sections of the pullback of an object of `h¹/h⁰(K)` are the restrictions of its
sections. -/
@[simp]
lemma sec_pullObj (q : V ⟶ U) (A : Obj.{v} J (quotientGroupoid K) U) (i : A.ι) :
    sec (Obj.pullObj q A) i = (K.map (pullback.fst (A.f i) q).op).right.hom (sec A i) :=
  quotientGroupoid.objEquiv_symm_map_obj _ _

private lemma label_pullObjIso_hom (q : V ⟶ U) (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄
    ⦃i : A.ι⦄ (b : T ⟶ pullback (A.f i) q) (c : T ⟶ A.X i) (h : b ≫ pullback.fst _ _ = c) :
    label (X := .mk (op T)) (Obj.pullObjIso q A b c h).hom = 0 := by
  rw [Obj.pullObjIso_hom]
  exact quotientGroupoid.label_mapComp'_inv_app _ _ _ _ _

private lemma label_pullObjIso_inv (q : V ⟶ U) (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄
    ⦃i : A.ι⦄ (b : T ⟶ pullback (A.f i) q) (c : T ⟶ A.X i) (h : b ≫ pullback.fst _ _ = c) :
    label (X := .mk (op T)) (Obj.pullObjIso q A b c h).inv = 0 := by
  rw [Obj.pullObjIso_inv]
  exact quotientGroupoid.label_mapComp'_hom_app _ _ _ _ _

/-- The transition sections of the pullback of an object of `h¹/h⁰(K)` are its transition
sections. -/
@[simp]
lemma transition_pullObj (q : V ⟶ U) (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄
    ⦃i j : A.ι⦄ (a : T ⟶ pullback (A.f i) q) (b : T ⟶ pullback (A.f j) q)
    (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    transition (Obj.pullObj q A) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% h]) := by
  refine (congrArg (label (X := .mk (op T)))
    (Obj.pullObj_D_hom q A _ a b rfl h.symm _ _ rfl rfl)).trans ?_
  refine (label_comp_of_left (X := .mk (op T)) _ (label_pullObjIso_hom _ _ _ _ _)).trans ?_
  exact (label_comp_of_right (X := .mk (op T)) _ (label_pullObjIso_inv _ _ _ _ _)).trans
    (label_D_hom _ _ _ _ _ _)

variable [(quotientGroupoid K).IsPrestack J]

/-- The labels of the pullback of a morphism of `h¹/h⁰(K)` are its labels. -/
@[simp]
lemma localLabel_pullFunctor_map (q : V ⟶ U) {A B : Obj.{v} J (quotientGroupoid K) U}
    (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ pullback (A.f i) q)
    (b : T ⟶ pullback (B.f j) q) (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    localLabel (A := Obj.pullObj q A) (B := Obj.pullObj q B)
      ((Obj.pullFunctor J _ q).map φ) a b h =
      localLabel φ (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% h]) := by
  refine (congrArg (label (X := .mk (op T)))
    (Obj.app_pullFunctor_map q φ a b h _ _ rfl rfl)).trans ?_
  refine (label_comp_of_left (X := .mk (op T)) _ (label_pullObjIso_hom _ _ _ _ _)).trans ?_
  exact label_comp_of_right (X := .mk (op T)) _ (label_pullObjIso_inv _ _ _ _ _)

/-- The labels of the identity comparison of pullback functors are transition sections. -/
@[simp]
lemma localLabel_pullFunctorId_hom_app (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄
    ⦃i j : A.ι⦄ (a : T ⟶ pullback (A.f i) (𝟙 U)) (b : T ⟶ A.X j)
    (h : a ≫ pullback.snd _ _ = b ≫ A.f j) :
    localLabel (A := Obj.pullObj (𝟙 U) A) (B := A)
      ((Obj.pullFunctorId J _ U).hom.app A) a b h =
      transition A (a ≫ pullback.fst _ _) b (by
        rw [← h, Category.assoc, pullback.condition, Category.comp_id]) := by
  refine (congrArg (label (X := .mk (op T)))
    (Obj.app_pullFunctorId_hom_app U A a b h _ rfl)).trans ?_
  exact (label_comp_of_left (X := .mk (op T)) _ (label_pullObjIso_hom _ _ _ _ _)).trans
    (label_D_hom _ _ _ _ _ _)

/-- The labels of the composition comparison of pullback functors are transition sections. -/
@[simp]
lemma localLabel_pullFunctorComp_hom_app {W : C} (q : V ⟶ U) (r : W ⟶ V) (rq : W ⟶ U)
    (hq : r ≫ q = rq) (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄ ⦃i j : A.ι⦄
    (a : T ⟶ pullback (A.f i) rq) (b : T ⟶ pullback (pullback.snd (A.f j) q) r)
    (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    localLabel (A := Obj.pullObj rq A) (B := Obj.pullObj r (Obj.pullObj q A))
      ((Obj.pullFunctorComp J _ q r rq hq).hom.app A) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _ ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, pullback.condition_assoc, ← hq,
          reassoc_of% h]) := by
  refine (congrArg (label (X := .mk (op T)))
    (Obj.app_pullFunctorComp_hom_app q r rq hq A a b h _ _ _ rfl rfl rfl)).trans ?_
  refine (label_comp_of_left (X := .mk (op T)) _ (label_pullObjIso_hom _ _ _ _ _)).trans ?_
  refine (label_comp_of_right (X := .mk (op T)) _
    ((label_comp_of_left (X := .mk (op T)) _ (label_pullObjIso_inv _ _ _ _ _)).trans
      (label_pullObjIso_inv _ _ _ _ _))).trans ((label_D_hom _ _ _ _ _ _).trans ?_)
  simp only [Category.assoc]

end Pullback

section Map

variable [HasPullbacks C] {K' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} (φ : K ⟶ K')

omit [HasPullbacks C] in
/-- The sections of the image of an object of `h¹/h⁰(K)` under a morphism `φ` of complexes are the
images of its sections under `φ¹`. -/
@[simp]
lemma sec_mapObj (A : Obj.{v} J (quotientGroupoid K) U) (i : A.ι) :
    sec (Obj.mapObj (quotientGroupoidMap φ) A) i = (φ.app _).right.hom (sec A i) :=
  objEquiv_symm_quotientGroupoidMap_app_obj φ _ _

omit [HasPullbacks C] in
/-- The transition sections of the image of an object of `h¹/h⁰(K)` under a morphism `φ` of
complexes are the images of its transition sections under `φ⁰`. -/
@[simp]
lemma transition_mapObj (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄ ⦃i j : A.ι⦄
    (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) :
    transition (Obj.mapObj (quotientGroupoidMap φ) A) a b h =
      (φ.app _).left.hom (transition A a b h) :=
  label_quotientGroupoidMap_mapPullHom φ _

variable [(quotientGroupoid K).IsPrestack J] [(quotientGroupoid K').IsPrestack J]

/-- The labels of the image of a morphism of `h¹/h⁰(K)` under a morphism `φ` of complexes are the
images of its labels under `φ⁰`. -/
@[simp]
lemma localLabel_mapFunctor_map {A B : Obj.{v} J (quotientGroupoid K) U} (ψ : A ⟶ B) ⦃T : C⦄
    ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    localLabel (A := Obj.mapObj (quotientGroupoidMap φ) A)
      (B := Obj.mapObj (quotientGroupoidMap φ) B)
      ((Obj.mapFunctor J (quotientGroupoidMap φ) U).map ψ) a b h =
      (φ.app _).left.hom (localLabel ψ a b h) :=
  (congrArg (label (X := .mk (op T))) (Obj.app_mapFunctor_map _ ψ a b h)).trans
    (label_quotientGroupoidMap_mapPullHom φ _)

/-- The labels of the isomorphism comparing pullback with the functor induced by a morphism `φ` of
complexes are the images of transition sections under `φ⁰`. -/
@[simp]
lemma localLabel_stackificationMapNatIso_hom_app (q : V ⟶ U)
    (A : Obj.{v} J (quotientGroupoid K) U) ⦃T : C⦄ ⦃i j : A.ι⦄ (a : T ⟶ pullback (A.f i) q)
    (b : T ⟶ pullback (A.f j) q) (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    localLabel (A := Obj.mapObj (quotientGroupoidMap φ) (Obj.pullObj q A))
      (B := Obj.pullObj q (Obj.mapObj (quotientGroupoidMap φ) A))
      ((stackificationMapNatIso J (quotientGroupoidMap φ) q).hom.app A) a b h =
      (φ.app _).left.hom (transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% h])) := by
  rw [localLabel, stackificationMapNatIso_hom_app]
  refine (congrArg (label (X := .mk (op T)))
    (Obj.PullbackData.app_transport ((Obj.pullbackData q A).map (quotientGroupoidMap φ))
      (Obj.pullbackData q (Obj.mapObj (quotientGroupoidMap φ) A)) (𝟙 _) a b h _ _ rfl rfl)).trans ?_
  rw [Obj.PullbackData.transportApp_def]
  refine (label_comp_of_left (X := .mk (op T)) _
    ((label_quotientGroupoidMap_mapPullHom φ _).trans ?_)).trans ?_
  · exact (congrArg _ (label_pullObjIso_hom q A a _ rfl)).trans (map_zero _)
  · refine (label_comp_of_right (X := .mk (op T)) _
      (label_pullObjIso_inv q (Obj.mapObj (quotientGroupoidMap φ) A) b _ rfl)).trans ?_
    exact (localLabel_id (A := Obj.mapObj (quotientGroupoidMap φ) A) _ _ _).trans
      (transition_mapObj φ A _ _ _)

end Map

end TauCeti.Stack.quotientGroupoidStack

end
