/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic

/-!
# Relatively representable diagonals with a property

Let `F : C ⥤ D` be full and faithful and `P` a property of morphisms of `C`. A morphism
`f : X ⟶ Y` of `D` satisfies `(P.relative F).diagonal` if its diagonal `X ⟶ X ×_Y X` is relatively
representable and its base changes to objects of `C` satisfy `P`. For `F` the Yoneda embedding of
schemes and `P` the closed immersions, the quasi-compact morphisms or the immersions, these are the
separated, quasi-separated and locally separated morphisms of algebraic spaces. This file gives the
tests for this property that do not mention the diagonal of `f`.

* It may be tested after base change to the objects of `C`
  (`CategoryTheory.MorphismProperty.relative_diagonal_iff_forall_pullback_snd`), and after a
  further base change along morphisms along which `P` descends
  (`CategoryTheory.MorphismProperty.relative_diagonal_of_descendsAlong`). For `f` relatively
  representable, it says that the base changes `f'` of `f` to objects of `C` satisfy `P.diagonal`
  (`CategoryTheory.MorphismProperty.relative_diagonal_iff_relative`).
* It implies that `U ×_X V ⟶ U ×_Y V` satisfies `P` for all charts `F.obj U ⟶ X` and `F.obj V ⟶ X`
  (`CategoryTheory.MorphismProperty.property_of_relative_diagonal`).
* For a chart `a : F.obj U ⟶ X` satisfying `Q.relative F`, where `P` descends along `Q`, it says
  that `U ×_X U ⟶ U ×_Y U` satisfies `P`
  (`CategoryTheory.MorphismProperty.relative_diagonal_iff_of_isPullback`).

Both rest on two cartesian squares over the diagonal of `f`: the base change of `f` along `g`
induces the base change of diagonals (`CategoryTheory.IsPullback.diagonal`), and for `a : U ⟶ X` and
`b : V ⟶ X` the morphism `U ×_X V ⟶ U ×_Y V` is a base change of the diagonal of `f`
(`CategoryTheory.IsPullback.diagonal_lift`).
-/

public section

namespace CategoryTheory

open Limits

namespace MorphismProperty

/-- Let `P` be stable under base change. If the diagonal of `f ≫ g` satisfies `P`, then so does the
diagonal of `f`: it is the base change along the monomorphism `X ×_Y X ⟶ X ×_Z X`. -/
instance diagonal_hasOfPostcompProperty {C : Type*} [Category* C] [HasPullbacks C]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange] : P.diagonal.HasOfPostcompProperty ⊤ where
  of_postcomp {X _ _} f g _ h :=
    P.of_isPullback (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (g := pullback.mapDesc f f g)
      ⟨by ext <;> simp⟩) h

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
  [F.Full] [F.Faithful] {P Q : MorphismProperty C} {X Y : D} {f : X ⟶ Y}

/-- Let `P` be stable under base change. If the base change of `f` along `l : F.obj b ⟶ Y` is
`F.map k` with `P k`, then the base change of `f` along any morphism `l' : F.obj b' ⟶ Y` that
factors through `l` satisfies `P`. -/
theorem of_isPullback_map [P.IsStableUnderBaseChange] {b b' c c' : C} {l : F.obj b ⟶ Y} {k : c ⟶ b}
    {x : F.obj c ⟶ X} (sq : IsPullback x (F.map k) f l) {l' : F.obj b' ⟶ Y} {k' : c' ⟶ b'}
    {y : F.obj c' ⟶ X} (sq' : IsPullback y (F.map k') f l') {s : b' ⟶ b} (hs : F.map s ≫ l = l')
    (hk : P k) : P k' := by
  subst hs
  obtain ⟨m, hm⟩ := F.map_surjective (sq.lift y (F.map (k' ≫ s)) (by simp [sq'.w]))
  have h : IsPullback (F.map m) (F.map k') (F.map k) (F.map s) :=
    .of_right (by simpa [hm] using sq') (by simp [hm]) sq
  exact P.of_isPullback (h.of_map_of_faithful F) hk

variable [HasPullbacks D]

omit [F.Full] [F.Faithful] in
/-- Let `f' : E ⟶ F.obj a` be the base change of `f : X ⟶ Y` along the morphism `F.obj a ⟶ Y`
underlying `g : F.obj a ⟶ X ×_Y X`. If `f'` satisfies `(P.relative F).diagonal`, then the base
change of the diagonal of `f` along `g` satisfies `P`. -/
private theorem exists_isPullback_diagonal {E : D} {a : C} {g : F.obj a ⟶ pullback f f}
    {fst : E ⟶ X} {snd : E ⟶ F.obj a} (sq : IsPullback fst snd f (g ≫ pullback.fst f f ≫ f))
    (h : (P.relative F).diagonal snd) :
    ∃ (b : C) (fst' : F.obj b ⟶ X) (snd' : b ⟶ a) (_ : IsPullback fst' (F.map snd')
      (pullback.diagonal f) g), P snd' := by
  -- `g` factors through `E ×_{F.obj a} E`, whose diagonal is the base change of that of `f`.
  let l : F.obj a ⟶ pullback snd snd :=
    pullback.lift (sq.lift (g ≫ pullback.fst f f) (𝟙 _) (by simp))
      (sq.lift (g ≫ pullback.snd f f) (𝟙 _) (by simp [pullback.condition])) (by simp)
  have hl : l ≫ pullback.map snd snd f f fst fst _ sq.w.symm sq.w.symm = g := by
    ext <;> simp [l, pullback.map]
  have h : P.relative F (pullback.diagonal snd) := h
  have := (h.rep.isPullback l).paste_horiz sq.diagonal
  rw [hl] at this
  exact ⟨_, _, _, this, h.property_snd l⟩

/-- A morphism satisfies `(P.relative F).diagonal` exactly when its base changes to the objects of
`C` do. -/
theorem relative_diagonal_iff_forall_pullback_snd [P.RespectsIso] :
    (P.relative F).diagonal f ↔
      ∀ ⦃a : C⦄ (g : F.obj a ⟶ Y), (P.relative F).diagonal (pullback.snd f g) :=
  have := relative_isStableUnderBaseChange (F := F) P
  ⟨fun h _ g ↦ pullback_snd f g h, fun h ↦ relative.of_exists fun _ g ↦
    exists_isPullback_diagonal (.of_hasPullback f _) (h (g ≫ pullback.fst f f ≫ f))⟩

/-- Let `P` descend along `Q`, and let the diagonal of `f : X ⟶ Y` be relatively representable. If
for every `g : F.obj a ⟶ Y` there is `p : a' ⟶ a` satisfying `Q` such that the base change of `f`
along `F.map p ≫ g` satisfies `(P.relative F).diagonal`, then so does `f`. -/
theorem relative_diagonal_of_descendsAlong [P.RespectsIso] [P.DescendsAlong Q]
    (hf : F.relativelyRepresentable (pullback.diagonal f))
    (h : ∀ ⦃a : C⦄ (g : F.obj a ⟶ Y), ∃ (a' : C) (p : a' ⟶ a),
      Q p ∧ (P.relative F).diagonal (pullback.snd f (F.map p ≫ g))) :
    (P.relative F).diagonal f := by
  refine relative_of_descendsAlong (Q := Q) hf fun a g ↦ ?_
  obtain ⟨a', p, hp, hP⟩ := h (g ≫ pullback.fst f f ≫ f)
  obtain ⟨b, _, s, sq, hs⟩ := exists_isPullback_diagonal (g := F.map p ≫ g)
    (by simpa using IsPullback.of_hasPullback f (F.map p ≫ g ≫ pullback.fst f f ≫ f)) hP
  -- `s` and the chosen base change agree up to an isomorphism.
  let e := F.preimageIso (sq.isoIsPullback _ _ (hf.isPullback (F.map p ≫ g)))
  have he : e.hom ≫ hf.snd (F.map p ≫ g) = s := F.map_injective (by simp [e])
  exact ⟨a', p, hp, (P.cancel_left_of_respectsIso e.hom _).1 (he ▸ hs)⟩

/-- Let `P` descend along `Q`, let the diagonal of `f : X ⟶ Y` be relatively representable, and let
`b : F.obj V ⟶ Y` satisfy `Q.relative F`. Then `f` satisfies `(P.relative F).diagonal` exactly when
its base change along `b` does. -/
theorem relative_diagonal_iff_pullback_snd [P.RespectsIso] [P.DescendsAlong Q]
    (hf : F.relativelyRepresentable (pullback.diagonal f)) {V : C} {b : F.obj V ⟶ Y}
    (hb : Q.relative F b) :
    (P.relative F).diagonal f ↔ (P.relative F).diagonal (pullback.snd f b) := by
  have := relative_isStableUnderBaseChange (F := F) P
  refine ⟨fun h ↦ pullback_snd f b h, fun h ↦ relative_diagonal_of_descendsAlong (Q := Q) hf
    fun a g ↦ ⟨_, hb.rep.snd g, hb.property_snd g, ?_⟩⟩
  -- The base change of `f` along `F.obj (V ×_Y a) ⟶ V ⟶ Y` is a base change of that along `b`.
  refine of_isPullback (IsPullback.of_right (h₁₁ := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ hb.rep.fst g) (by rw [pullback.condition, Category.assoc, hb.rep.w g]))
    ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f b)) h
  rw [pullback.lift_fst, hb.rep.w g]
  exact IsPullback.of_hasPullback f _

omit [F.Full] [F.Faithful] in
/-- Let `f : X ⟶ Y` satisfy `(P.relative F).diagonal`, and let `R` and `S` be the fibre products
`U ×_X V` and `U ×_Y V` for `a : F.obj U ⟶ X` and `b : F.obj V ⟶ X`. Then the morphism `k : R ⟶ S`
over `U` and `V` satisfies `P`. -/
theorem property_of_relative_diagonal (hf : (P.relative F).diagonal f) {U V R S : C}
    {a : F.obj U ⟶ X} {b : F.obj V ⟶ X} {p : R ⟶ U} {q : R ⟶ V} {p' : S ⟶ U} {q' : S ⟶ V}
    {k : R ⟶ S} (h : IsPullback (F.map p) (F.map q) a b)
    (h' : IsPullback (F.map p') (F.map q') (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p) (hq : k ≫ q' = q) :
    P k :=
  relative.property hf _ _ k
    (h.diagonal_lift h' (k := F.map k) (by simp [← hp]) (by simp [← hq]))

/-- **The diagonal on charts.** Let `P` be stable under base change and descend along `Q`, let the
diagonal of `f : X ⟶ Y` be relatively representable, and let `a : F.obj U ⟶ X` satisfy
`Q.relative F`. If `R` and `S` are the fibre products `U ×_X U` and `U ×_Y U`, then `f` satisfies
`(P.relative F).diagonal` exactly when the morphism `k : R ⟶ S` over `U` satisfies `P`. -/
theorem relative_diagonal_iff_of_isPullback [P.IsStableUnderBaseChange] [P.DescendsAlong Q]
    [Q.IsStableUnderComposition] (hf : F.relativelyRepresentable (pullback.diagonal f)) {U R S : C}
    {a : F.obj U ⟶ X} (ha : Q.relative F a) {p q : R ⟶ U} {p' q' : S ⟶ U} {k : R ⟶ S}
    (h : IsPullback (F.map p) (F.map q) a a)
    (h' : IsPullback (F.map p') (F.map q') (a ≫ f) (a ≫ f)) (hp : k ≫ p' = p) (hq : k ≫ q' = q) :
    (P.relative F).diagonal f ↔ P k := by
  refine ⟨fun hP ↦ property_of_relative_diagonal hP h h' hp hq, fun hk ↦
    relative_of_descendsAlong (Q := Q) hf fun T g ↦ ?_⟩
  have sq := h.diagonal_lift h' (k := F.map k) (by simp [← hp]) (by simp [← hq])
  -- After base change to `a` in both components, `g` factors through `S`.
  let p₁ := ha.rep.snd (g ≫ pullback.fst f f)
  let p₂ := ha.rep.snd (F.map p₁ ≫ g ≫ pullback.snd f f)
  have h₁ : (F.map p₂ ≫ ha.rep.fst (g ≫ pullback.fst f f)) ≫ a =
      (F.map (p₂ ≫ p₁) ≫ g) ≫ pullback.fst f f := by
    simp [ha.rep.w, p₁]
  have h₂ : ha.rep.fst (F.map p₁ ≫ g ≫ pullback.snd f f) ≫ a =
      (F.map (p₂ ≫ p₁) ≫ g) ≫ pullback.snd f f := by
    simp [ha.rep.w, p₂]
  obtain ⟨s, hs⟩ := F.map_surjective (h'.lift
    (F.map p₂ ≫ ha.rep.fst (g ≫ pullback.fst f f)) (ha.rep.fst (F.map p₁ ≫ g ≫ pullback.snd f f))
    (by rw [← Category.assoc _ a, h₁, ← Category.assoc _ a, h₂, Category.assoc, Category.assoc,
      pullback.condition, Category.assoc, Category.assoc]))
  have hg : F.map (p₂ ≫ p₁) ≫ g =
      F.map s ≫ pullback.lift (F.map p' ≫ a) (F.map q' ≫ a) (by simpa using h'.w) := by
    ext
    · rw [Category.assoc (F.map s), pullback.lift_fst, hs, h'.lift_fst_assoc, h₁]
    · rw [Category.assoc (F.map s), pullback.lift_snd, hs, h'.lift_snd_assoc, h₂]
  refine ⟨_, p₂ ≫ p₁, comp_mem _ _ _ (ha.property_snd _) (ha.property_snd _), ?_⟩
  exact of_isPullback_map sq (hf.isPullback _) hg.symm hk

/-- For `F` preserving pullbacks and `P` stable under base change, `F.map f` satisfies
`(P.relative F).diagonal` exactly when `f` satisfies `P.diagonal`. -/
theorem relative_diagonal_map_iff [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
    [P.IsStableUnderBaseChange] {a b : C} {f : a ⟶ b} :
    (P.relative F).diagonal (F.map f) ↔ P.diagonal f := by
  have h : pullback.diagonal (F.map f) =
      F.map (pullback.diagonal f) ≫ (PreservesPullback.iso F f f).hom := by
    ext <;> simp [← Functor.map_comp]
  rw [diagonal_iff, h, (P.relative F).cancel_right_of_respectsIso, relative_map_iff, diagonal_iff]

/-- For `F` preserving pullbacks, `P` stable under base change and `f` relatively representable, the
diagonal of `f` is representable by morphisms with `P` exactly when `f` is representable by
morphisms with `P.diagonal`. -/
theorem relative_diagonal_iff_relative [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
    [P.IsStableUnderBaseChange] (hf : F.relativelyRepresentable f) :
    (P.relative F).diagonal f ↔ P.diagonal.relative F f := by
  have := relative_isStableUnderBaseChange (F := F) P
  refine ⟨fun h ↦ relative_of_snd hf fun _ g ↦
    relative_diagonal_map_iff.1 (of_isPullback (hf.isPullback g) h), fun h ↦
    relative.of_exists fun _ g ↦ exists_isPullback_diagonal (hf.isPullback _)
      (relative_diagonal_map_iff.2 (h.property_snd (g ≫ pullback.fst f f ≫ f)))⟩

end MorphismProperty

end CategoryTheory
