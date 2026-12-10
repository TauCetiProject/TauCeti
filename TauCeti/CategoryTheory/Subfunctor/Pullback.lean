/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Pullbacks and kernel pairs of Type-valued functors

For Type-valued functors, a commuting square with monomorphisms on two parallel sides is a
pullback when one side's range is the inverse image of the other's. This criterion reduces
pullback squares of inclusions to equalities of subfunctors. This file also defines the explicit
kernel pair functor `CategoryTheory.NatTrans.kernelPair` of a natural transformation between
Type-valued functors.
-/

public section

universe w v u

namespace CategoryTheory

open Limits

/-- A commuting square with monomorphisms on its two parallel sides is a pullback if one
monomorphism's range is the inverse image of the other's. -/
lemma NatTrans.isPullback_of_preimage_range {J : Type u} [Category.{v} J]
    {A B C D : J ⥤ Type w}
    (t : A ⟶ B) (i : A ⟶ C) (i' : B ⟶ D) (m : C ⟶ D) [Mono i] [Mono i']
    (hw : t ≫ i' = i ≫ m)
    (hr : (Subfunctor.range i').preimage m = Subfunctor.range i) : IsPullback t i i' m := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app hw n, ?_, ?_⟩
  · intro x y h
    exact ((mono_iff_injective (i.app n)).1 inferInstance) h.2
  · intro y x h
    have hx : m.app n x ∈ (Subfunctor.range i').obj n := ⟨y, h⟩
    have hx' : x ∈ (Subfunctor.range i).obj n := by rwa [← hr]
    obtain ⟨z, hz⟩ := hx'
    refine ⟨z, ?_, hz⟩
    apply (mono_iff_injective (i'.app n)).1 inferInstance
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw n) z).trans
      ((congrArg (m.app n) hz).trans h.symm)

/-- The kernel pair functor `E ×_Y E` of a natural transformation `u : E ⟶ Y` between
set-valued functors. -/
@[expose]
def NatTrans.kernelPair {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y) :
    J ⥤ Type w where
  obj c := Types.PullbackObj (u.app c) (u.app c)
  map f := TypeCat.ofHom fun p ↦ ⟨(E.map f p.val.fst, E.map f p.val.snd), by
    have h₁ := NatTrans.naturality_apply u f p.val.fst
    have h₂ := NatTrans.naturality_apply u f p.val.snd
    rw [h₁, h₂, p.property]⟩

/-- The objects of the kernel pair `u.kernelPair` are the explicit type pullbacks
`Types.PullbackObj (u.app c) (u.app c)`.

Not `@[simp]`: rewriting with it would change the implicit object arguments of
`u.kernelPair.map f`, so `kernelPair_map_apply` below could no longer fire. -/
lemma NatTrans.kernelPair_obj {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y)
    (c : J) :
    u.kernelPair.obj c = Types.PullbackObj (u.app c) (u.app c) :=
  rfl

/-- The action of `u.kernelPair` on morphisms applies `E.map` componentwise. -/
@[simp]
lemma NatTrans.kernelPair_map_apply {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y)
    {c d : J} (f : c ⟶ d) (p : u.kernelPair.obj c) :
    (u.kernelPair.map f p).val = (E.map f p.val.fst, E.map f p.val.snd) :=
  rfl

/-- The first projection `u.kernelPair ⟶ E` of the kernel pair of `u : E ⟶ Y`. -/
def NatTrans.kernelPairFst {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y) :
    u.kernelPair ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ p.val.fst

/-- The second projection `u.kernelPair ⟶ E` of the kernel pair of `u : E ⟶ Y`. -/
def NatTrans.kernelPairSnd {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y) :
    u.kernelPair ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ p.val.snd

/-- Evaluating `u.kernelPairFst` at `c` extracts the first component of the pair. -/
@[simp]
lemma NatTrans.kernelPairFst_app_apply {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w}
    (u : E ⟶ Y) (c : J) (p : u.kernelPair.obj c) :
    u.kernelPairFst.app c p = p.val.fst :=
  (rfl)

/-- Evaluating `u.kernelPairSnd` at `c` extracts the second component of the pair. -/
@[simp]
lemma NatTrans.kernelPairSnd_app_apply {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w}
    (u : E ⟶ Y) (c : J) (p : u.kernelPair.obj c) :
    u.kernelPairSnd.app c p = p.val.snd :=
  (rfl)

/-- The kernel pair projections satisfy `u.kernelPairFst ≫ u = u.kernelPairSnd ≫ u`. -/
@[reassoc]
lemma NatTrans.kernelPairFst_comp {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y) :
    u.kernelPairFst ≫ u = u.kernelPairSnd ≫ u := by
  ext c p
  exact p.property

/-- The kernel pair square formed by `u.kernelPairFst` and `u.kernelPairSnd` is a pullback. -/
lemma NatTrans.isPullback_kernelPair {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w}
    (u : E ⟶ Y) :
    IsPullback u.kernelPairFst u.kernelPairSnd u u := by
  refine IsPullback.of_forall_isPullback_app fun c ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app u.kernelPairFst_comp c, fun x y h ↦ ?_,
    fun x y h ↦ ⟨⟨(x, y), h⟩, rfl, rfl⟩⟩
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- The subfunctor of the kernel pair `u.kernelPair` consisting of pairs `(a, b)` with the same
image under `u` that have the same class modulo `u⁻¹ U` (either `a = b`, or both lie in `u⁻¹ U`). -/
def Subfunctor.sameClassLocus {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y)
    (U : Subfunctor Y) : Subfunctor u.kernelPair :=
  Subfunctor.equalizer ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairFst)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairSnd) ⊔ U.preimage (u.kernelPairFst ≫ u)

/-- Membership in `Subfunctor.sameClassLocus u U`. -/
@[simp]
theorem Subfunctor.mem_sameClassLocus_iff {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w}
    (u : E ⟶ Y) (U : Subfunctor Y) {c : J} (p : u.kernelPair.obj c) :
    p ∈ (Subfunctor.sameClassLocus u U).obj c ↔
      p.val.fst = p.val.snd ∨ (u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c) := by
  have heq : p ∈ (Subfunctor.equalizer ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairFst)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairSnd)).obj c ↔ p.val.fst = p.val.snd :=
    Subfunctor.mem_equalizer_iff ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairFst)
      ((⊤ : Subfunctor u.kernelPair).ι ≫ u.kernelPairSnd) ⟨p, trivial⟩
  have hpre : p ∈ (U.preimage (u.kernelPairFst ≫ u)).obj c ↔
      u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.comp_app,
      ConcreteCategory.comp_apply, NatTrans.kernelPairFst_app_apply]
    exact ⟨fun h ↦ ⟨h, p.property ▸ h⟩, And.left⟩
  simpa only [Subfunctor.sameClassLocus, Subfunctor.max_obj, Set.mem_union] using
    or_congr heq hpre

end CategoryTheory
