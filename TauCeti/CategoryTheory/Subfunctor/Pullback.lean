/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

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
`u.kernelPair.map f`, so the `kernelPair_map_*` simp lemmas below could no longer fire. -/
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

/-- The first component of `u.kernelPair.map f p` is `E.map f p.val.fst`. -/
@[simp]
lemma NatTrans.kernelPair_map_fst {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y)
    {c d : J} (f : c ⟶ d) (p : u.kernelPair.obj c) :
    (u.kernelPair.map f p).val.fst = E.map f p.val.fst :=
  rfl

/-- The second component of `u.kernelPair.map f p` is `E.map f p.val.snd`. -/
@[simp]
lemma NatTrans.kernelPair_map_snd {J : Type u} [Category.{v} J] {E Y : J ⥤ Type w} (u : E ⟶ Y)
    {c d : J} (f : c ⟶ d) (p : u.kernelPair.obj c) :
    (u.kernelPair.map f p).val.snd = E.map f p.val.snd :=
  rfl

end CategoryTheory
