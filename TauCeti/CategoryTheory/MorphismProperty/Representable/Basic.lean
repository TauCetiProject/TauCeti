/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.EquivalenceRelation

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Relatively representable morphisms: descent, monomorphisms, diagonals and fibers

Let `F : C ⥤ D` be a functor and let `f : X ⟶ Y` in `D` be relatively representable with respect
to `F`. Mathlib's `MorphismProperty.relative_of_snd` shows that, for `F` full and faithful, `f`
satisfies `P.relative F` once every base change `hf.snd g` along `g : F.obj a ⟶ Y` satisfies `P`.
This file weakens the hypothesis when `P` descends along `Q`: it suffices that each such base
change satisfies `P` after a further base change along a morphism satisfying `Q`. It also shows
that a relatively representable monomorphism is relatively a monomorphism, computes the base
changes of a relatively representable diagonal `X ⟶ X ⨯ X`, deduces that the relative diagonals
`X ⟶ X ×_Y X` are then relatively representable, and shows that the kernel pair
`U ×_Y U` of a relatively representable `f : F.obj U ⟶ Y` is an internal equivalence relation on
`U`, the diagonal when `f` is a monomorphism. Finally, relative representability is unchanged
when the target is replaced through an equivalence `e : D ≌ D'` and `F` by a functor `F'` with
`F ⋙ e.functor ≅ F'`.

For a representable morphism `f : Z ⟶ B` of presheaves it also provides the fiber `T ×_B Z` over a
point of `B(T)`, as an object of `C`, with its universal property in terms of points.

## Main results

* `CategoryTheory.MorphismProperty.relative_of_descendsAlong`: if `P` descends along `Q`, and for
  every `g : F.obj a ⟶ Y` there is `p : a' ⟶ a` satisfying `Q` such that the base change of `f`
  along `F.map p ≫ g` satisfies `P`, then `f` satisfies `P.relative F`.
* `CategoryTheory.MorphismProperty.of_isPullback_map`: if the base change of `f` along `l` is
  `F.map k` with `P k`, then the base changes of `f` along the morphisms factoring through `l`
  satisfy `P`.
* `CategoryTheory.MorphismProperty.relative.exists_map_comp_eq`: two morphisms `F.obj T ⟶ X` lift
  along `a : F.obj U ⟶ X` satisfying `Q.relative F` after base change along a morphism satisfying
  `Q`.
* `CategoryTheory.MorphismProperty.relative_monomorphisms_of_mono`: if `F` reflects monomorphisms,
  a relatively representable monomorphism satisfies `(monomorphisms C).relative F`.
* `CategoryTheory.MorphismProperty.mono_of_relative_of_isSeparating`: conversely, if `F` is full and
  faithful with separating image and every morphism satisfying `P` is a monomorphism, then so is a
  morphism representable by morphisms satisfying `P`.
* `CategoryTheory.MorphismProperty.presheaf.mono_of_le`: a morphism of presheaves representable by
  morphisms satisfying `P` is a monomorphism if every morphism satisfying `P` is;
  `CategoryTheory.MorphismProperty.mono_of_relative_uliftYoneda` is the version for presheaves with
  values in a larger universe.
* `CategoryTheory.Functor.relativelyRepresentable.isSplitEpi_snd`: the base changes of a relatively
  representable split epimorphism are split epimorphisms.
* `CategoryTheory.Functor.relativelyRepresentable.isPullback_diag_snd`: for `a : F.obj U ⟶ X`
  relatively representable, `b : F.obj V ⟶ X`, and `G : F.obj T ⟶ X ⨯ X` with components
  `F.map u ≫ a` and `F.map v ≫ b`, the base change of the diagonal of `X` along `G` is the base
  change of `(fst, snd) : U ×_X V ⟶ U ⨯ V` along `(u, v) : T ⟶ U ⨯ V`.
* `CategoryTheory.Functor.relativelyRepresentable.pullback_diagonal`: if the diagonal of `X` is
  relatively representable, so is the relative diagonal `X ⟶ X ×_Y X` of every `g : X ⟶ Y`.
* `CategoryTheory.Functor.relativelyRepresentable.ofPairHom_iff`: for `f : F.obj U ⟶ Y`
  relatively representable, the kernel pair `U ×_Y U` relates `u` to `v` exactly when
  `F.map u ≫ f = F.map v ≫ f`.
* `CategoryTheory.Functor.relativelyRepresentable.isEquivalenceRelation`: the kernel pair
  `U ×_Y U` of a relatively representable `f : F.obj U ⟶ Y` is an internal equivalence relation.
* `CategoryTheory.Functor.relativelyRepresentable.fst'_self_eq_snd_of_mono` and
  `CategoryTheory.Functor.relativelyRepresentable.isIso_snd_self_of_mono`: for a monomorphism `f`,
  the kernel pair `U ×_Y U` is the diagonal: its projections agree and are isomorphisms.
* `CategoryTheory.Functor.relativelyRepresentable_equivalence_map_iff` and
  `CategoryTheory.MorphismProperty.relative_equivalence_map_iff`: transport along an equivalence
  of target categories.
* `CategoryTheory.Functor.relativelyRepresentable.exists_isPullback_of_natTrans_const`: for a system
  of relatively representable morphisms to `Y`, the base changes along `F.obj a ⟶ Y` form a system
  in the source category of `F`.
* `CategoryTheory.Limits.IsColimit.exists_hom_app_eq_of_isPullback`: if the base changes of a system
  `D j ⟶ Y` along `Hom(T, -) ⟶ Y` are the `Hom(B j, -)`, a point of a cone over `D` whose image in
  `Y` lifts to `Hom(T, -)` comes from a map out of the colimit of the `B j`.
* `CategoryTheory.Functor.relativelyRepresentable.yoneda_iff_isRepresentable`: when `C` has
  pullbacks, a morphism of presheaves into `yoneda.obj A` is relatively representable iff its source
  is representable; `isTerminal_from_iff_isRepresentable` is the case of a terminal target.
* `CategoryTheory.Functor.relativelyRepresentable.isRepresentable_of_isPullback`: a base change of
  a relatively representable morphism along a morphism from a representable presheaf has
  representable source.
* `CategoryTheory.Functor.relativelyRepresentable.of_isRepresentable`: when `C` has pullbacks,
  every morphism between representable presheaves is relatively representable. Hence a pullback
  of representable presheaves over a representable presheaf is representable.
* `CategoryTheory.Functor.relativelyRepresentable.fiber`,
  `CategoryTheory.Functor.relativelyRepresentable.fiberLift` and
  `CategoryTheory.Functor.relativelyRepresentable.fiber_hom_ext`: the fiber of a representable
  morphism `f : Z ⟶ B` of presheaves over a point of `B`, the morphism into it determined by a
  point of `Z`, and extensionality for such morphisms.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

namespace MorphismProperty

section

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
  {P Q : MorphismProperty C} {X Y : D} {f : X ⟶ Y}

/-- Let `F` be full and faithful, `f` relatively representable with respect to `F`, and let `P`
descend along `Q`. If for every `g : F.obj a ⟶ Y` there is a morphism `p : a' ⟶ a` satisfying `Q`
such that the base change of `f` along `F.map p ≫ g` satisfies `P`, then `f` satisfies
`P.relative F`. -/
theorem relative_of_descendsAlong [P.RespectsIso] [P.DescendsAlong Q]
    (hf : F.relativelyRepresentable f)
    (h : ∀ ⦃a : C⦄ (g : F.obj a ⟶ Y), ∃ (a' : C) (p : a' ⟶ a), Q p ∧ P (hf.snd (F.map p ≫ g))) :
    P.relative F f := by
  refine relative_of_snd hf fun a g ↦ ?_
  obtain ⟨a', p, hp, hP⟩ := h g
  let k := hf.lift (hf.fst (F.map p ≫ g)) (hf.snd (F.map p ≫ g) ≫ p)
    (by simpa using hf.w (F.map p ≫ g))
  have sq : IsPullback (F.map k) (F.map (hf.snd (F.map p ≫ g))) (F.map (hf.snd g)) (F.map p) :=
    IsPullback.of_right (by simpa [k] using hf.isPullback (F.map p ≫ g))
      (by simp [k, ← Functor.map_comp]) (hf.isPullback g)
  exact of_isPullback_of_descendsAlong (sq.of_map_of_faithful F).flip hp hP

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

end

/-- Let `a : F.obj U ⟶ X` satisfy `Q.relative F`, for `Q` stable under composition. Every two
morphisms `x, y : F.obj T ⟶ X` lift along `a` after base change along one morphism `p : T' ⟶ T`
satisfying `Q`. -/
theorem relative.exists_map_comp_eq {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
    [F.Full] {Q : MorphismProperty C} [Q.IsStableUnderComposition] {X : D} {U T : C}
    {a : F.obj U ⟶ X} (ha : Q.relative F a) (x y : F.obj T ⟶ X) :
    ∃ (T' : C) (p : T' ⟶ T) (u v : T' ⟶ U),
      Q p ∧ F.map p ≫ x = F.map u ≫ a ∧ F.map p ≫ y = F.map v ≫ a := by
  -- Base change to `a` along `x`, and then along `y`.
  let p₁ := ha.rep.snd x
  let p₂ := ha.rep.snd (F.map p₁ ≫ y)
  exact ⟨_, p₂ ≫ p₁, p₂ ≫ ha.rep.fst' x, ha.rep.fst' (F.map p₁ ≫ y),
    comp_mem _ _ _ (ha.property_snd _) (ha.property_snd _), by simp [ha.rep.w, p₁],
    by simp [ha.rep.w, p₂]⟩

/-- If `F` reflects monomorphisms, a relatively representable monomorphism `f` satisfies
`(monomorphisms C).relative F`. -/
theorem relative_monomorphisms_of_mono {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} [F.ReflectsMonomorphisms] {X Y : D} {f : X ⟶ Y} [Mono f]
    (hf : F.relativelyRepresentable f) : (monomorphisms C).relative F f :=
  ⟨hf, fun _ _ _ _ _ h ↦ have := h.mono_snd_of_mono; F.mono_of_mono_map ‹_›⟩

/-- A morphism of presheaves representable by morphisms satisfying `P` is a monomorphism if every
morphism satisfying `P` is. Mathlib's `presheaf_mono_of_le` is the case of a representable
source. -/
theorem presheaf.mono_of_le {C : Type u₁} [Category.{v₁} C] {P : MorphismProperty C}
    {F G : Cᵒᵖ ⥤ Type v₁} {f : F ⟶ G} (hf : P.presheaf f) (hP : P ≤ monomorphisms C) : Mono f :=
  presheaf_monomorphisms_le_monomorphisms _ (relative_monotone hP _ hf)

/-- Let `F` be full and faithful such that morphisms out of an object `X` are determined by their
composites with all morphisms `F.obj c ⟶ X`. If `f` is relatively representable by morphisms
satisfying `P`, and every morphism satisfying `P` is a monomorphism, then `f` is a monomorphism. -/
theorem mono_of_relative_of_isSeparating {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} [F.Full] [F.Faithful] (hF : (ObjectProperty.ofObj F.obj).IsSeparating)
    {P : MorphismProperty C} (hP : P ≤ monomorphisms C) {X Y : D} {f : X ⟶ Y}
    (hf : P.relative F f) : Mono f := by
  -- Two morphisms `a, b : F.obj c ⟶ X` with `a ≫ f = b ≫ f` give two sections of the projection to
  -- `c` from the object representing the pullback of `f` along `a ≫ f`.
  have key {c : C} {a b : F.obj c ⟶ X} (h : a ≫ f = b ≫ f) : a = b := by
    have : Mono (hf.rep.snd (a ≫ f)) := hP _ (hf.property_snd _)
    have ha : a ≫ f = F.map (𝟙 c) ≫ a ≫ f := by simp
    have hb : b ≫ f = F.map (𝟙 c) ≫ a ≫ f := by simp [h]
    have hab : hf.rep.lift a (𝟙 c) ha = hf.rep.lift b (𝟙 c) hb := by
      rw [← cancel_mono (hf.rep.snd (a ≫ f)), hf.rep.lift_snd, hf.rep.lift_snd]
    rw [← hf.rep.lift_fst _ _ ha, hab, hf.rep.lift_fst]
  refine ⟨fun a b h ↦ hF a b ?_⟩
  rintro _ ⟨c⟩ x
  exact key (by rw [Category.assoc, h, Category.assoc])

/-- A morphism of presheaves which is relatively representable by monomorphisms is a monomorphism.
This is the version of `MorphismProperty.presheaf_monomorphisms_le_monomorphisms` for presheaves
with values in a larger universe. -/
theorem mono_of_relative_uliftYoneda {C : Type u₁} [Category.{v₁} C] {P : MorphismProperty C}
    {F G : Cᵒᵖ ⥤ Type (max v₂ v₁)} {f : G ⟶ F} (hP : P ≤ monomorphisms C)
    (hf : P.relative uliftYoneda.{v₂} f) : Mono f :=
  mono_of_relative_of_isSeparating
    (fun _ _ _ _ h ↦ hom_ext_uliftYoneda fun c x ↦ h _ (ObjectProperty.ofObj_apply _ c) x) hP hf

end MorphismProperty

namespace Functor.relativelyRepresentable

/-- If a relatively representable morphism `f` has a section, then so do its base changes
`hf.snd g`. -/
theorem isSplitEpi_snd {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} [F.Full]
    [F.Faithful] {X Y : D} {f : X ⟶ Y} [IsSplitEpi f] (hf : F.relativelyRepresentable f) {T : C}
    (g : F.obj T ⟶ Y) : IsSplitEpi (hf.snd g) :=
  .mk' ⟨hf.lift (g ≫ section_ f) (𝟙 T) (by simp), hf.lift_snd _ _ _⟩

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
  {X : D} [HasBinaryProduct X X] (hX : F.relativelyRepresentable (Limits.diag X))
  {U V T : C} {a : F.obj U ⟶ X} {b : F.obj V ⟶ X} {G : F.obj T ⟶ X ⨯ X} {u : T ⟶ U} {v : T ⟶ V}

include hX in
/-- If `G : F.obj T ⟶ X ⨯ X` has components `F.map u ≫ a` and `F.map v ≫ b`, then the composites
of the base change of the diagonal of `X` along `G` with `F.map u ≫ a` and `F.map v ≫ b` agree. -/
theorem map_diag_snd_comp_eq (hu : G ≫ prod.fst = F.map u ≫ a)
    (hv : G ≫ prod.snd = F.map v ≫ b) :
    F.map (hX.snd G ≫ u) ≫ a = F.map (hX.snd G ≫ v) ≫ b := by
  have e₁ := hX.w G =≫ prod.fst
  have e₂ := hX.w G =≫ prod.snd
  simp only [Category.assoc, Limits.diag, prod.lift_fst, prod.lift_snd, Category.comp_id, hu,
    hv] at e₁ e₂
  simpa using e₁.symm.trans e₂

include hX in
/-- If the diagonal `X ⟶ X ⨯ X` is relatively representable, so is the relative diagonal
`X ⟶ X ×_Y X` of every morphism `g : X ⟶ Y`: it is the base change of the diagonal of `X` along
the monomorphism `X ×_Y X ⟶ X ⨯ X`. Adapted from David Roe's
[Tau Ceti PR #48078](https://github.com/TauCetiProject/TauCeti/pull/48078). -/
theorem pullback_diagonal {Y : D} (g : X ⟶ Y) [HasPullback g g] :
    F.relativelyRepresentable (pullback.diagonal g) :=
  MorphismProperty.of_isPullback (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X)
    (g := prod.lift (pullback.fst g g) (pullback.snd g g)) ⟨by ext <;> simp⟩) hX

/-- Let `a : F.obj U ⟶ X` be relatively representable, `b : F.obj V ⟶ X`, and let
`G : F.obj T ⟶ X ⨯ X` have components `F.map u ≫ a` and `F.map v ≫ b`. Then the base change of the
diagonal of `X` along `G` is the base change of `(fst, snd) : U ×_X V ⟶ U ⨯ V` along
`(u, v) : T ⟶ U ⨯ V`. -/
theorem isPullback_diag_snd [F.Full] [F.Faithful] [HasBinaryProduct U V]
    (ha : F.relativelyRepresentable a) (hu : G ≫ prod.fst = F.map u ≫ a)
    (hv : G ≫ prod.snd = F.map v ≫ b) :
    IsPullback (ha.lift' (hX.snd G ≫ u) (hX.snd G ≫ v) (hX.map_diag_snd_comp_eq hu hv))
      (hX.snd G) (prod.lift (ha.fst' b) (ha.snd b)) (prod.lift u v) := by
  have he (c : PullbackCone (prod.lift (ha.fst' b) (ha.snd b)) (prod.lift u v)) :
      c.fst ≫ ha.fst' b = c.snd ≫ u ∧ c.fst ≫ ha.snd b = c.snd ≫ v :=
    ⟨by simpa using c.condition =≫ prod.fst, by simpa using c.condition =≫ prod.snd⟩
  have ht₁ : hX.fst G = F.map (hX.snd G) ≫ F.map u ≫ a := by
    simpa [hu] using hX.w G =≫ prod.fst
  refine ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ hX.lift (F.map (c.snd ≫ u) ≫ a) c.snd ?_) (fun c ↦ ?_) (fun c ↦ ?_)
    (fun c m _ hm₂ ↦ ?_)⟩⟩
  · have : F.map (c.snd ≫ u) ≫ a = F.map (c.snd ≫ v) ≫ b := by
      simp only [← (he c).1, ← (he c).2, Functor.map_comp, Category.assoc, (ha.isPullback' b).w]
    apply prod.hom_ext
    · simp [hu]
    · simpa [hv] using this
  · apply ha.hom_ext'
    · simp [(he c).1]
    · simp [(he c).2]
  · exact hX.lift_snd _ _ _
  · apply hX.hom_ext
    · rw [hX.lift_fst, ht₁]
      simp only [← Functor.map_comp_assoc, reassoc_of% hm₂]
    · simp [hm₂]

end Functor.relativelyRepresentable

namespace Functor.relativelyRepresentable

/-- Let `π : G ⟶ Y` be a system of relatively representable morphisms to `Y`, and
`q : F.obj a ⟶ Y`. The base changes of the `π.app k` along `q` form a system `B` in the source
category `C` of `F`, over `a`. -/
theorem exists_isPullback_of_natTrans_const {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F : C ⥤ D} [F.Full] [F.Faithful] {K : Type*} [Category* K] {G : K ⥤ D} {Y : D}
    (π : G ⟶ (Functor.const K).obj Y) (hπ : ∀ k, F.relativelyRepresentable (π.app k)) {a : C}
    (q : F.obj a ⟶ Y) :
    ∃ (B : K ⥤ C) (r : B ⟶ (Functor.const K).obj a) (s : B ⋙ F ⟶ G),
      ∀ k, IsPullback (F.map (r.app k)) (s.app k) q (π.app k) := by
  have w {k l : K} (f : k ⟶ l) :
      ((hπ k).fst q ≫ G.map f) ≫ π.app l = F.map ((hπ k).snd q) ≫ q := by
    rw [Category.assoc, π.naturality, Functor.const_obj_map]
    exact (congrArg _ (Category.comp_id _)).trans ((hπ k).w q)
  let B : K ⥤ C :=
    { obj k := (hπ k).pullback q
      map {k l} f := (hπ l).lift ((hπ k).fst q ≫ G.map f) ((hπ k).snd q) (w f)
      map_id k := (hπ k).hom_ext (by simp) (by simp)
      map_comp f g := (hπ _).hom_ext (by simp) (by simp) }
  exact ⟨B, { app k := (hπ k).snd q, naturality _ l f := by simp [B] },
    { app k := (hπ k).fst q, naturality _ l f := by simp [B] }, fun k ↦ ((hπ k).isPullback q).flip⟩

end Functor.relativelyRepresentable

section UliftCoyoneda

universe w v u

/-- Let `π : D ⟶ Y` be a system of maps to `Y` whose base changes along `q : Hom(T, -) ⟶ Y` are the
`Hom(B j, -)`, for a system `B` with colimit `k`. If `d` is a point of the vertex of a cone over `D`
and its image in `Y` lifts to a point `x` of `Hom(T, -)`, then the images of `d` in the `D j` come
from one map out of `k.pt`. The base changes have this form by
`CategoryTheory.Functor.relativelyRepresentable.exists_isPullback_of_natTrans_const`. -/
theorem Limits.IsColimit.exists_hom_app_eq_of_isPullback {C : Type u} [Category.{v} C]
    {J : Type*} [Category* J] {B : J ⥤ C} {k : Cocone B} (hk : IsColimit k)
    {Y : C ⥤ Type (max w v)} {D : Jᵒᵖ ⥤ C ⥤ Type (max w v)} {π : D ⟶ (Functor.const _).obj Y}
    {T : C} {q : uliftCoyoneda.{w}.obj (.op T) ⟶ Y}
    {ρ : (Functor.const J).obj T ⟶ B} {s : B.op ⋙ uliftCoyoneda.{w} ⟶ D}
    (hs : ∀ j, IsPullback (uliftCoyoneda.{w}.map (ρ.app j.unop).op) (s.app j) q (π.app j))
    (c : Cone D) {A : C} (x : ULift.{w} (T ⟶ A)) (d : c.pt.obj A)
    (h : ∀ j, q.app A x = (π.app j).app A ((c.π.app j).app A d)) :
    ∃ φ : k.pt ⟶ A, ∀ j : J, (s.app (.op j)).app A (ULift.up (k.ι.app j ≫ φ)) =
      (c.π.app (.op j)).app A d := by
  -- the statements on maps of functors are used at the points of their values at `A`; there, by
  -- definition, `uliftCoyoneda.map f.op` is precomposition with `f`
  have hs' (j : Jᵒᵖ) := (hs j).map ((evaluation _ _).obj A)
  choose g hg₁ hg₂ using fun j : Jᵒᵖ ↦ Types.exists_of_isPullback (hs' j) x _ (h j)
  have hρ (j : J) : ρ.app j ≫ (g (.op j)).down = x.down := congrArg ULift.down (hg₁ (.op j))
  have hs₂ {i j : J} (f : i ⟶ j) (y : B.obj j ⟶ A) :
      (s.app (.op i)).app A (ULift.up (B.map f ≫ y)) =
        (D.map f.op).app A ((s.app (.op j)).app A (ULift.up y)) :=
    congr($(s.naturality f.op).app A (ULift.up y))
  have hc {i j : J} (f : i ⟶ j) :
      (D.map f.op).app A ((c.π.app (.op j)).app A d) = (c.π.app (.op i)).app A d :=
    ConcreteCategory.congr_hom (congr_app (c.w f.op) A) d
  have hg {i j : J} (f : i ⟶ j) : B.map f ≫ (g (.op j)).down = (g (.op i)).down := by
    have hρf : ρ.app i ≫ B.map f = ρ.app j := (ρ.naturality f).symm.trans (Category.id_comp _)
    refine congrArg ULift.down (Types.ext_of_isPullback (hs' (.op i))
      (x₁ := ULift.up (B.map f ≫ (g (.op j)).down)) (y₁ := g (.op i)) (congrArg ULift.up ?_) ?_)
    · -- on `Hom(B i, -)`, `uliftCoyoneda.map (ρ.app i).op` is precomposition with `ρ.app i`
      change ρ.app i ≫ B.map f ≫ (g (.op j)).down = ρ.app i ≫ (g (.op i)).down
      rw [reassoc_of% hρf, hρ, hρ]
    · exact (hs₂ f _).trans ((congrArg _ (hg₂ (.op j))).trans ((hc f).trans (hg₂ (.op i)).symm))
  let k' : Cocone B :=
    { pt := A
      ι := { app j := (g (.op j)).down, naturality i j f := by simp [hg f] } }
  refine ⟨hk.desc k', fun j ↦ ?_⟩
  rw [hk.fac]
  exact hg₂ (.op j)

end UliftCoyoneda

namespace Functor.relativelyRepresentable

open TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
  {U : C} {Y : D} {f : F.obj U ⟶ Y} (hf : F.relativelyRepresentable f)

include hf in
/-- Two morphisms `u, v : T ⟶ U` are related by the kernel pair `U ×_Y U` of a relatively
representable `f : F.obj U ⟶ Y` exactly when `F.map u ≫ f = F.map v ≫ f`. -/
theorem ofPairHom_iff {T : C} {u v : T ⟶ U} :
    Rel.ofPairHom (hf.fst' f) (hf.snd f) T u v ↔ F.map u ≫ f = F.map v ≫ f := by
  rw [Rel.ofPairHom_iff]
  refine ⟨?_, fun h ↦ ⟨_, hf.lift'_fst u v h, hf.lift'_snd u v h⟩⟩
  rintro ⟨r, rfl, rfl⟩
  simp only [Functor.map_comp, Category.assoc, (hf.isPullback' f).w]

/-- The kernel pair `U ×_Y U` of a relatively representable `f : F.obj U ⟶ Y`, with its two
projections to `U`, is an internal equivalence relation on `U`. -/
theorem isEquivalenceRelation [HasPullback (hf.snd f) (hf.fst' f)] :
    IsEquivalenceRelation (hf.fst' f) (hf.snd f) := by
  refine isEquivalenceRelation_iff.mpr ⟨⟨fun _ _ _ h₁ h₂ ↦ hf.hom_ext' h₁ h₂⟩, fun T ↦ ?_⟩
  refine ⟨fun u ↦ hf.ofPairHom_iff.mpr rfl, fun h ↦ hf.ofPairHom_iff.mpr ?_,
    fun h h' ↦ hf.ofPairHom_iff.mpr ?_⟩
  · exact (hf.ofPairHom_iff.mp h).symm
  · exact (hf.ofPairHom_iff.mp h).trans (hf.ofPairHom_iff.mp h')

/-- For a relatively representable monomorphism `f : F.obj U ⟶ Y`, the two projections of the
kernel pair `U ×_Y U` to `U` agree. -/
theorem fst'_self_eq_snd_of_mono [Mono f] : hf.fst' f = hf.snd f :=
  F.map_injective ((cancel_mono f).1 (hf.isPullback' f).w)

/-- For a relatively representable monomorphism `f : F.obj U ⟶ Y`, the second projection of the
kernel pair `U ×_Y U` to `U` is an isomorphism. Together with `fst'_self_eq_snd_of_mono`, the
kernel pair is the diagonal relation on `U`. -/
theorem isIso_snd_self_of_mono [Mono f] : IsIso (hf.snd f) :=
  have := (hf.isPullback' f).flip.isIso_fst_of_mono
  isIso_of_fully_faithful F _

end Functor.relativelyRepresentable

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {D' : Type u₃} [Category.{v₃} D'] {F : C ⥤ D} {F' : C ⥤ D'} {e : D ≌ D'}
  (i : F ⋙ e.functor ≅ F')

include i

/-- Relative representability is invariant under replacing the target category through an
equivalence `e : D ≌ D'`, the functor `F` by `F'` with `F ⋙ e.functor ≅ F'`. -/
theorem Functor.relativelyRepresentable_equivalence_map_iff {X Y : D} (f : X ⟶ Y) :
    F'.relativelyRepresentable (e.functor.map f) ↔ F.relativelyRepresentable f := by
  constructor
  · intro h a g
    obtain ⟨b, snd, fst', hb⟩ := h (i.inv.app a ≫ e.functor.map g)
    refine ⟨b, snd, e.functor.preimage (i.hom.app b ≫ fst'), ?_⟩
    rw [← isPullback_equivalence_map_iff i]
    simpa using hb
  · intro h a g'
    obtain ⟨b, snd, fst, hb⟩ := h (e.functor.preimage (i.hom.app a ≫ g'))
    refine ⟨b, snd, i.inv.app b ≫ e.functor.map fst, ?_⟩
    simpa using (isPullback_equivalence_map_iff i).2 hb

/-- The morphism property `P.relative` is invariant under replacing the target category through
an equivalence `e : D ≌ D'`, the functor `F` by `F'` with `F ⋙ e.functor ≅ F'`. -/
theorem MorphismProperty.relative_equivalence_map_iff (P : MorphismProperty C) {X Y : D}
    (f : X ⟶ Y) : P.relative F' (e.functor.map f) ↔ P.relative F f := by
  refine and_congr (Functor.relativelyRepresentable_equivalence_map_iff i f) ⟨?_, ?_⟩
  · intro h a b g fst snd hb
    exact h (i.inv.app a ≫ e.functor.map g) _ snd ((isPullback_equivalence_map_iff i).2 hb)
  · intro h a b g' fst' snd hb
    refine h (e.functor.preimage (i.hom.app a ≫ g')) (e.functor.preimage (i.hom.app b ≫ fst'))
      snd ?_
    rw [← isPullback_equivalence_map_iff i]
    simpa using hb

end Equivalence

namespace Functor.relativelyRepresentable

open Limits

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]

/-- A morphism of presheaves into a representable presheaf `yoneda.obj A` is relatively
representable iff its source is representable. -/
lemma yoneda_iff_isRepresentable {G : Cᵒᵖ ⥤ Type v₁} {A : C} (α : G ⟶ yoneda.obj A) :
    yoneda.relativelyRepresentable α ↔ G.IsRepresentable := by
  refine ⟨fun hα ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨B, snd, fst, h⟩ := hα (𝟙 (yoneda.obj A))
    have := h.isIso_fst_of_isIso
    exact .mk' (asIso fst)
  · let e := G.reprW
    have hα : α = e.inv ≫ yoneda.map (yoneda.preimage (e.hom ≫ α)) := by simp
    rw [hα]
    exact (yoneda.relativelyRepresentable).comp_mem _ _
      (Functor.relativelyRepresentable.of_isIso yoneda e.inv)
      (Functor.relativelyRepresentable.map yoneda _)

/-- When `C` has a terminal object, the morphism from a presheaf `G` to a terminal presheaf is
relatively representable iff `G` is representable. -/
lemma isTerminal_from_iff_isRepresentable {t : C} (ht : IsTerminal t) {T : Cᵒᵖ ⥤ Type v₁}
    (hT : IsTerminal T) (G : Cᵒᵖ ⥤ Type v₁) :
    yoneda.relativelyRepresentable (hT.from G) ↔ G.IsRepresentable := by
  let ht' := IsTerminal.isTerminalObj yoneda t ht
  rw [← yoneda_iff_isRepresentable (ht'.from G),
    ← ht'.hom_ext (hT.from G ≫ (hT.uniqueUpToIso ht').hom) (ht'.from G)]
  exact ((yoneda.relativelyRepresentable).cancel_right_of_respectsIso (hT.from G) _).symm

/-- When `C` has pullbacks, every morphism between representable presheaves is relatively
representable. -/
lemma of_isRepresentable {F G : Cᵒᵖ ⥤ Type v₁} (α : F ⟶ G) [F.IsRepresentable]
    [G.IsRepresentable] : yoneda.relativelyRepresentable α :=
  ((yoneda.relativelyRepresentable).cancel_right_of_respectsIso α G.reprW.inv).1 <|
    (yoneda_iff_isRepresentable _).2 inferInstance

omit [HasPullbacks C] in
/-- A base change of a relatively representable morphism of presheaves along a morphism from a
representable presheaf has representable source. -/
lemma isRepresentable_of_isPullback {P F G H : Cᵒᵖ ⥤ Type v₁} {fst : P ⟶ F} {snd : P ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (h : IsPullback fst snd f g) (hf : yoneda.relativelyRepresentable f)
    [G.IsRepresentable] : P.IsRepresentable := by
  obtain ⟨b, snd', fst', h'⟩ := hf (G.reprW.hom ≫ g)
  have h₂ : IsPullback fst (snd ≫ G.reprW.inv) f (G.reprW.hom ≫ g) :=
    h.of_iso (Iso.refl _) (Iso.refl _) G.reprW.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  exact .mk' (h'.isoIsPullback _ _ h₂)

end Functor.relativelyRepresentable

namespace Functor.relativelyRepresentable

universe v u

open Opposite

variable {C : Type u} [Category.{v} C] {Z B : Cᵒᵖ ⥤ Type v} {f : Z ⟶ B}
  (hf : yoneda.relativelyRepresentable f)

section Fiber

variable {T : C} (a : B.obj (op T))

/-- The fiber `T ×_B Z` of a representable morphism `f : Z ⟶ B` over a point `a` of `B(T)`. -/
noncomputable abbrev fiber : C := hf.pullback (yonedaEquiv.symm a)

/-- The projection `T ×_B Z ⟶ T` of the fiber over a point of `B(T)`. -/
noncomputable abbrev fiberSnd : hf.fiber a ⟶ T := hf.snd (yonedaEquiv.symm a)

/-- The projection `T ×_B Z ⟶ Z` of the fiber over a point of `B(T)`, as a point of `Z`. -/
noncomputable def fiberFst : Z.obj (op (hf.fiber a)) := yonedaEquiv (hf.fst (yonedaEquiv.symm a))

/-- The Yoneda morphism of `fiberFst` is Mathlib's first projection. -/
@[simp]
theorem yonedaEquiv_symm_fiberFst :
    yonedaEquiv.symm (hf.fiberFst a) = hf.fst (yonedaEquiv.symm a) :=
  yonedaEquiv.symm_apply_apply _

/-- The two projections of the fiber over `a` agree in `B`. -/
@[simp]
theorem app_fiberFst : f.app _ (hf.fiberFst a) = B.map (hf.fiberSnd a).op a := by
  rw [fiberFst, ← yonedaEquiv_comp, hf.w, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

variable {a} {S S' : C}

/-- The morphism `S ⟶ T ×_B Z` determined by `g : S ⟶ T` and a point `z` of `Z(S)` with the same
image in `B(S)`. -/
noncomputable def fiberLift (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op a) :
    S ⟶ hf.fiber a :=
  hf.lift (yonedaEquiv.symm z) g (by
    rw [yonedaEquiv_symm_naturality_right, h, yonedaEquiv_symm_naturality_left])

variable (g : S ⟶ T) (z : Z.obj (op S)) (h : f.app _ z = B.map g.op a)

@[reassoc (attr := simp)]
theorem fiberLift_snd : hf.fiberLift g z h ≫ hf.fiberSnd a = g :=
  hf.lift_snd _ _ _

/-- The lift composed with Mathlib's first projection is the Yoneda morphism of the point. -/
@[reassoc (attr := simp)]
theorem yoneda_map_fiberLift_fst :
    yoneda.map (hf.fiberLift g z h) ≫ hf.fst (yonedaEquiv.symm a) = yonedaEquiv.symm z :=
  hf.lift_fst _ _ _

@[simp]
theorem map_fiberLift_fiberFst : Z.map (hf.fiberLift g z h).op (hf.fiberFst a) = z := by
  rw [fiberFst, yonedaEquiv_naturality, fiberLift, hf.lift_fst, Equiv.apply_symm_apply]

/-- Morphisms into the fiber are determined by their two components. -/
theorem fiber_hom_ext {k l : S ⟶ hf.fiber a} (h₁ : k ≫ hf.fiberSnd a = l ≫ hf.fiberSnd a)
    (h₂ : Z.map k.op (hf.fiberFst a) = Z.map l.op (hf.fiberFst a)) : k = l := by
  refine hf.hom_ext (yonedaEquiv.injective ?_) h₁
  simpa only [fiberFst, yonedaEquiv_naturality] using h₂

/-- Every morphism into the fiber is the lift of its components. -/
@[simp]
theorem fiberLift_eta (k : S ⟶ hf.fiber a) :
    hf.fiberLift (k ≫ hf.fiberSnd a) (Z.map k.op (hf.fiberFst a))
      (by simp [NatTrans.naturality_apply]) = k :=
  hf.fiber_hom_ext (by simp) (by simp)

/-- The two projections of the fiber lift to the identity. -/
@[simp]
theorem fiberLift_fiberSnd_fiberFst :
    hf.fiberLift (hf.fiberSnd a) (hf.fiberFst a) (hf.app_fiberFst a) = 𝟙 _ :=
  hf.fiber_hom_ext (by simp) (by simp)

@[reassoc]
theorem comp_fiberLift (k : S' ⟶ S) :
    k ≫ hf.fiberLift g z h = hf.fiberLift (k ≫ g) (Z.map k.op z)
      (by simp [NatTrans.naturality_apply, h]) :=
  hf.fiber_hom_ext (by simp) (by simp)

end Fiber

end Functor.relativelyRepresentable

end CategoryTheory
