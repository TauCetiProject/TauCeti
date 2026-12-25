/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Descent along a pair of monomorphisms

An isomorphism on the overlap of two subobjects gives descent data. The self-comparisons
are identities, and the comparison in the other direction is the inverse isomorphism.
An isomorphism `D ≅ ofPair H M N e` amounts to isomorphisms of the two components of `D` with `M`
and `N` that carry the transition of `D` to `e` (`exists_iso_of_iso_ofPair`).
The lemma `comm_of_isPullback_of_pair` shows that component morphisms which commute on the
overlap commute with all transitions.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Limits

open WalkingPair

variable {C : Type u} [Category.{v} C] {S U V : C}

/-- The family of arrows on a walking pair, with components `f` and `g`. -/
@[expose]
def pairArrows (f : U ⟶ S) (g : V ⟶ S) : ∀ j, pairFunction U V j ⟶ S :=
  fun j ↦ WalkingPair.casesOn j f g

/-- The left arrow of the pair is its first map. -/
@[simp] lemma pairArrows_left (f : U ⟶ S) (g : V ⟶ S) : pairArrows f g left = f := rfl

/-- The right arrow of the pair is its second map. -/
@[simp] lemma pairArrows_right (f : U ⟶ S) (g : V ⟶ S) : pairArrows f g right = g := rfl

end CategoryTheory.Limits

namespace CategoryTheory.Pseudofunctor.DescentData

open LocallyDiscreteOpToCat WalkingPair DescentData'

variable {C : Type u} [Category.{v} C] {S U V W : C}

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {f : U ⟶ S} {g : V ⟶ S} [Mono f] [Mono g]
  {a : W ⟶ U} {b : W ⟶ V} (H : IsPullback a b f g)
  (M : F.obj (.mk (op U))) (N : F.obj (.mk (op V)))

private abbrev pairValue : ∀ j, F.obj (.mk (op (pairFunction U V j))) :=
  fun j ↦ WalkingPair.casesOn
    (motive := fun j ↦ F.obj (.mk (op (pairFunction U V j)))) j M N

private noncomputable abbrev pairSquares :
    ∀ i j, ChosenPullback (pairArrows f g i) (pairArrows f g j)
  | left, left => (IsPullback.of_horiz_isIso_mono (fst := 𝟙 U) (g := f) ⟨rfl⟩).chosenPullback
  | left, right => H.chosenPullback
  | right, left => H.flip.chosenPullback
  | right, right => (IsPullback.of_horiz_isIso_mono (fst := 𝟙 V) (g := g) ⟨rfl⟩).chosenPullback

private noncomputable abbrev pairTriples (i j k : WalkingPair) :
    ChosenPullback₃ (pairSquares H i j) (pairSquares H j k) (pairSquares H i k) := by
  letI : Mono a := H.mono_fst_of_mono
  letI : Mono b := H.mono_snd_of_mono
  exact match i, j, k with
  | left, left, left =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_fst (f := 𝟙 U)).chosenPullback
      (𝟙 U) (𝟙 U) (Category.id_comp _) (Category.id_comp _)
      (𝟙 U) (Category.id_comp _) (Category.id_comp _)
  | left, left, right =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_snd (f := a)).chosenPullback
      a b (Category.comp_id _) (Category.id_comp _) (𝟙 W) (Category.id_comp _) (Category.id_comp _)
  | left, right, left =>
    ChosenPullback₃.ofProjections
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 W) (g := b) ⟨rfl⟩).chosenPullback
      a a (Category.id_comp _) (Category.id_comp _) a (Category.comp_id _) (Category.comp_id _)
  | left, right, right =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_fst (f := b)).chosenPullback
      a b (Category.id_comp _) (Category.comp_id _) (𝟙 W) (Category.id_comp _) (Category.id_comp _)
  | right, left, left =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_fst (f := a)).chosenPullback
      b a (Category.id_comp _) (Category.comp_id _) (𝟙 W) (Category.id_comp _) (Category.id_comp _)
  | right, left, right =>
    ChosenPullback₃.ofProjections
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 W) (g := a) ⟨rfl⟩).chosenPullback
      b b (Category.id_comp _) (Category.id_comp _) b (Category.comp_id _) (Category.comp_id _)
  | right, right, left =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_snd (f := b)).chosenPullback
      b a (Category.comp_id _) (Category.id_comp _) (𝟙 W) (Category.id_comp _) (Category.id_comp _)
  | right, right, right =>
    ChosenPullback₃.ofProjections (IsPullback.of_id_fst (f := 𝟙 V)).chosenPullback
      (𝟙 V) (𝟙 V) (Category.id_comp _) (Category.id_comp _)
      (𝟙 V) (Category.id_comp _) (Category.id_comp _)

variable (e : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)

private noncomputable abbrev pairTransition (i j : WalkingPair) :
    (F.map (pairSquares H i j).p₁.op.toLoc).toFunctor.obj (pairValue M N i) ⟶
      (F.map (pairSquares H i j).p₂.op.toLoc).toFunctor.obj (pairValue M N j) := by
  cases i <;> cases j
  · exact 𝟙 _
  · exact e.hom
  · exact e.inv
  · exact 𝟙 _

/- The middle map also determines the intermediate object of the composite. Quantifying
over it with its defining equality allows substitution in both maps at once. -/
private lemma pullHom_pair_id_left {M : F.obj (.mk (op U))} {N : F.obj (.mk (op V))}
    (x : (F.map a.op.toLoc).toFunctor.obj M ⟶ (F.map b.op.toLoc).toFunctor.obj N)
    (c : W ⟶ U) (h : a ≫ 𝟙 U = c) :
    pullHom (𝟙 ((F.map (𝟙 U).op.toLoc).toFunctor.obj M)) a a c (Category.comp_id a) h ≫
        pullHom x (𝟙 W) c b ((Category.id_comp a).trans ((Category.comp_id a).symm.trans h))
          (Category.id_comp b) =
      pullHom x (𝟙 W) a b (Category.id_comp a) (Category.id_comp b) := by
  have hc : c = a := h.symm.trans (Category.comp_id a)
  subst hc
  simp only [pullHom_id, Pseudofunctor.pullHom_id_self, Category.id_comp]

private lemma pullHom_pair_id_right {M : F.obj (.mk (op U))} {N : F.obj (.mk (op V))}
    (x : (F.map a.op.toLoc).toFunctor.obj M ⟶ (F.map b.op.toLoc).toFunctor.obj N)
    (c : W ⟶ V) (h : 𝟙 W ≫ b = c) :
    pullHom x (𝟙 W) a c (Category.id_comp a) h ≫
        pullHom (𝟙 ((F.map (𝟙 V).op.toLoc).toFunctor.obj N)) b c b
          ((Category.comp_id b).trans ((Category.id_comp b).symm.trans h)) (Category.comp_id b) =
      pullHom x (𝟙 W) a b (Category.id_comp a) (Category.id_comp b) := by
  have hc : c = b := h.symm.trans (Category.id_comp b)
  subst hc
  simp only [pullHom_id, Pseudofunctor.pullHom_id_self, Category.comp_id]

private lemma pullHom_pair_cancel {M : F.obj (.mk (op U))} {N : F.obj (.mk (op V))}
    (x : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)
    (c : W ⟶ V) (h : 𝟙 W ≫ b = c) :
    pullHom x.hom (𝟙 W) a c (Category.id_comp _) h ≫
      pullHom x.inv (𝟙 W) c a h (Category.id_comp _) =
    pullHom (𝟙 ((F.map (𝟙 U).op.toLoc).toFunctor.obj M)) a a a
      (Category.comp_id _) (Category.comp_id _) := by
  have hc : c = b := h.symm.trans (Category.id_comp b)
  subst hc
  simp only [Pseudofunctor.pullHom_id_self, Iso.hom_inv_id, pullHom_id]

private noncomputable abbrev pairData : F.DescentData' (pairSquares H) (pairTriples H) where
  obj := pairValue M N
  hom := pairTransition H M N e
  pullHom'_hom_self i := by
    cases i
    · exact pullHom'_p₁_p₂ (pairTransition H M N e) left left
    · exact pullHom'_p₁_p₂ (pairTransition H M N e) right right
  pullHom'_hom_comp i j k := by
    cases i <;> cases j <;> cases k <;>
      rw [pullHom'₁₂_eq_pullHom_of_chosenPullback₃ (pairTriples H),
        pullHom'₂₃_eq_pullHom_of_chosenPullback₃ (pairTriples H),
        pullHom'₁₃_eq_pullHom_of_chosenPullback₃ (pairTriples H)] <;>
      dsimp only [pairTransition, pairValue, WalkingPair.casesOn, pairTriples,
        ChosenPullback₃.p₁₂, ChosenPullback₃.p₂₃, ChosenPullback₃.p₁₃,
        ChosenPullback₃.ofProjections, IsPullback.chosenPullback]
    · exact pullHom_pair_id_left (F := F) (M := M) (N := M) (a := 𝟙 U) (b := 𝟙 U) (𝟙 _) _ rfl
    · exact pullHom_pair_id_left e.hom _ rfl
    · exact pullHom_pair_cancel e _ rfl
    · exact pullHom_pair_id_right e.hom _ rfl
    · exact pullHom_pair_id_right e.inv _ rfl
    · exact pullHom_pair_cancel e.symm _ rfl
    · exact pullHom_pair_id_left e.inv _ rfl
    · exact pullHom_pair_id_left (F := F) (M := N) (N := N) (a := 𝟙 V) (b := 𝟙 V) (𝟙 _) _ rfl

/-- An isomorphism of restrictions to the intersection of two subobjects gives descent data. -/
noncomputable def ofPair :
    F.DescentData (pairArrows f g) :=
  (pairData H M N e).descentData

/-- The first object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_left : (ofPair H M N e).obj left = M := by rfl

/-- The second object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_right : (ofPair H M N e).obj right = N := by rfl

/-- The transition from the left chart to the right chart is the given overlap morphism. -/
@[simp]
theorem ofPair_hom_left_right (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).hom q (i₁ := left) (i₂ := right) a b ha hb =
      eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) ≫
        e.hom ≫ eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofPair_obj_right H M N e).symm) := by
  rw [(ofPair H M N e).hom_congr q (a ≫ f) (i₁ := left) (i₂ := right) a b ha hb ha.symm]
  -- Both object equalities are reflexive inside the definition of `ofPair`.
  have hl : eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) =
      𝟙 ((F.map a.op.toLoc).toFunctor.obj M) := by rfl
  have hr : eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e).symm) =
      𝟙 ((F.map b.op.toLoc).toFunctor.obj N) := by rfl
  rw [hl, hr]
  -- Apply the chosen-overlap equation at the two fixed chart indices.
  refine (DescentData'.descentData_hom (pairData H M N e) W (a ≫ f) left right
    a b rfl H.w.symm).trans ?_
  exact (pullHom'_p₁_p₂ (pairTransition H M N e) left right).trans
    ((congrArg (𝟙 _ ≫ ·) (Category.comp_id e.hom)).trans (Category.id_comp e.hom)).symm

/-- The bundled transition from the left chart to the right chart is the given overlap
isomorphism. -/
@[simp]
theorem ofPair_iso_left_right (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).iso q (i₁ := left) (i₂ := right) a b ha hb =
      eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) ≪≫
        e ≪≫ eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj
          (ofPair_obj_right H M N e).symm) := by
  exact Iso.ext (ofPair_hom_left_right H M N e q ha hb)

/-- The transition from the right chart to the left chart is the inverse overlap morphism. -/
@[simp]
theorem ofPair_hom_right_left (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).hom q (i₁ := right) (i₂ := left) b a hb ha =
      eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e)) ≫
        e.inv ≫ eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj
          (ofPair_obj_left H M N e).symm) := by
  rw [← (ofPair H M N e).iso_inv q (i₁ := left) (i₂ := right) a b ha hb,
    ofPair_iso_left_right]
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
  -- The two equality transports differ only in their proof terms.
  rfl

/-- The bundled transition from the right chart to the left chart is the inverse overlap
isomorphism. -/
@[simp]
theorem ofPair_iso_right_left (q : W ⟶ S) (ha : a ≫ f = q) (hb : b ≫ g = q) :
    (ofPair H M N e).iso q (i₁ := right) (i₂ := left) b a hb ha =
      eqToIso (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e)) ≪≫
        e.symm ≪≫ eqToIso (congrArg (F.map a.op.toLoc).toFunctor.obj
          (ofPair_obj_left H M N e).symm) := by
  exact Iso.ext (ofPair_hom_right_left H M N e q ha hb)

/-- Transport of a square along equalities of the targets of `s` and `t`. -/
private lemma map_trans_eqToIso_comm {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (G : A ⥤ E) (K : B ⥤ E) {x m m' : A} {y n n' : B} (hm : m' = m) (hn : n' = n)
    (s : x ≅ m') (t : y ≅ n') (e : G.obj m ≅ K.obj n) (c : G.obj x ⟶ K.obj y)
    (h : G.map s.hom ≫ eqToHom (congrArg G.obj hm) ≫ e.hom ≫ eqToHom (congrArg K.obj hn.symm) =
      c ≫ K.map t.hom) :
    G.map (s ≪≫ eqToIso hm).hom ≫ e.hom = c ≫ K.map (t ≪≫ eqToIso hn).hom := by
  subst hm hn
  simpa using h

/-- An isomorphism from descent data `D` to the data of a pair identifies the components of `D` with
the two given objects, compatibly with the transition of `D` and the overlap isomorphism `e`. -/
theorem exists_iso_of_iso_ofPair {D : F.DescentData (pairArrows f g)} (φ : D ≅ ofPair H M N e) :
    ∃ (s : D.obj left ≅ M) (t : D.obj right ≅ N),
      (F.map a.op.toLoc).toFunctor.map s.hom ≫ e.hom =
        D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
          (F.map b.op.toLoc).toFunctor.map t.hom := by
  have hl := ofPair_obj_left H M N e
  have hr := ofPair_obj_right H M N e
  refine ⟨isoApp φ left ≪≫ eqToIso hl, isoApp φ right ≪≫ eqToIso hr, ?_⟩
  exact map_trans_eqToIso_comm _ _ hl hr _ _ _ _
    ((congrArg (_ ≫ ·) (ofPair_hom_left_right H M N e (a ≫ f) rfl H.w.symm)).symm.trans
      (isoApp_hom_comm φ (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm))

/-- Local morphisms on two subobjects commute with all descent transitions if they
commute on the chosen intersection. -/
theorem comm_of_isPullback_of_pair
    {D E : F.DescentData (pairArrows f g)}
    (s : ∀ j, D.obj j ⟶ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left) ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right)) :
    ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : WalkingPair⦄
      (c : Y ⟶ pairFunction U V i) (d : Y ⟶ pairFunction U V j)
      (hc : c ≫ pairArrows f g i = q) (hd : d ≫ pairArrows f g j = q),
      (F.map c.op.toLoc).toFunctor.map (s i) ≫ E.hom q c d hc hd =
        D.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (s j) := by
  let hom : D ⟶ E := homMkOfIsPullback s
      (fun i j ↦ (pairSquares H i j).isPullback) (by
    intro i j
    cases i <;> cases j
    · -- The self-overlap projections are identities; the transition's type depends on both.
      change (F.map (𝟙 U).op.toLoc).toFunctor.map (s left) ≫
          E.hom (𝟙 U ≫ f) (i₁ := left) (i₂ := left) (𝟙 U) (𝟙 U) rfl rfl =
        D.hom (𝟙 U ≫ f) (i₁ := left) (i₂ := left) (𝟙 U) (𝟙 U) rfl rfl ≫
          (F.map (𝟙 U).op.toLoc).toFunctor.map (s left)
      rw [E.hom_self (𝟙 U ≫ f) (i := left) (𝟙 U) rfl,
        D.hom_self (𝟙 U ≫ f) (i := left) (𝟙 U) rfl]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact hs
    · -- The flipped pullback exchanges the projections in the transition's type.
      change (F.map b.op.toLoc).toFunctor.map (s right) ≫
          E.hom (b ≫ g) (i₁ := right) (i₂ := left) b a rfl H.w =
        D.hom (b ≫ g) (i₁ := right) (i₂ := left) b a rfl H.w ≫
          (F.map a.op.toLoc).toFunctor.map (s left)
      -- Identify the base map of the reverse overlap with that of the forward overlap.
      rw [E.hom_congr (b ≫ g) (a ≫ f) (i₁ := right) (i₂ := left) b a rfl H.w H.w.symm,
        D.hom_congr (b ≫ g) (a ≫ f) (i₁ := right) (i₂ := left) b a rfl H.w H.w.symm]
      have sq : CommSq ((F.map a.op.toLoc).toFunctor.map (s left))
          (D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).hom
          (E.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm).hom
          ((F.map b.op.toLoc).toFunctor.map (s right)) := ⟨hs⟩
      rw [← E.iso_inv (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm,
        ← D.iso_inv (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm]
      exact sq.vert_inv.w
    · -- As on the left chart, both dependent projections are identities.
      change (F.map (𝟙 V).op.toLoc).toFunctor.map (s right) ≫
          E.hom (𝟙 V ≫ g) (i₁ := right) (i₂ := right) (𝟙 V) (𝟙 V) rfl rfl =
        D.hom (𝟙 V ≫ g) (i₁ := right) (i₂ := right) (𝟙 V) (𝟙 V) rfl rfl ≫
          (F.map (𝟙 V).op.toLoc).toFunctor.map (s right)
      rw [E.hom_self (𝟙 V ≫ g) (i := right) (𝟙 V) rfl,
        D.hom_self (𝟙 V ≫ g) (i := right) (𝟙 V) rfl]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  intro Y q i j c d hc hd
  simpa only [hom, homMkOfIsPullback_hom] using hom.comm q c d hc hd

end CategoryTheory.Pseudofunctor.DescentData
