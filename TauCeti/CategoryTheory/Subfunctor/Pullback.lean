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
# Pullbacks and fibre pairs of Type-valued functors

For Type-valued functors, a commuting square with monomorphisms on two parallel sides is a
pullback when one side's range is the inverse image of the other's. This criterion reduces
pullback squares of inclusions to equalities of subfunctors. This file also defines the explicit
fibre pair functor `CategoryTheory.fiberPairFunctor` of a natural transformation between
Type-valued functors, its projections `fiberPairFst` and `fiberPairSnd`, and the same-class locus
`CategoryTheory.Subfunctor.sameClassLocus`.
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

section FiberPair

variable {C : Type u} [Category.{v} C] {V V' : C ⥤ Type w}

/-- The fibre product `V' ×_V V'` of `p : V' ⟶ V` with itself, as a functor `C ⥤ Type w`. -/
@[expose, simps]
def fiberPairFunctor (p : V' ⟶ V) : C ⥤ Type w where
  obj c := Types.PullbackObj (p.app c) (p.app c)
  map g := TypeCat.ofHom fun x ↦ ⟨(V'.map g x.val.fst, V'.map g x.val.snd), by
    rw [NatTrans.naturality_apply p g x.val.fst, NatTrans.naturality_apply p g x.val.snd,
      x.property]⟩

/-- The first projection `V' ×_V V' ⟶ V'`. -/
@[expose]
def fiberPairFst (p : V' ⟶ V) : fiberPairFunctor p ⟶ V' where
  app _ := TypeCat.ofHom fun x ↦ x.val.fst

@[simp]
theorem fiberPairFst_app (p : V' ⟶ V) (c : C) (x : (fiberPairFunctor p).obj c) :
    (fiberPairFst p).app c x = x.val.fst :=
  (rfl)

/-- The second projection `V' ×_V V' ⟶ V'`. -/
@[expose]
def fiberPairSnd (p : V' ⟶ V) : fiberPairFunctor p ⟶ V' where
  app _ := TypeCat.ofHom fun x ↦ x.val.snd

@[simp]
theorem fiberPairSnd_app (p : V' ⟶ V) (c : C) (x : (fiberPairFunctor p).obj c) :
    (fiberPairSnd p).app c x = x.val.snd :=
  (rfl)

/-- The two projections from `V' ×_V V'` equalize `p`. -/
@[reassoc]
theorem fiberPairFst_comp (p : V' ⟶ V) : fiberPairFst p ≫ p = fiberPairSnd p ≫ p :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.property)

/-- The fibre pair square formed by `fiberPairFst p` and `fiberPairSnd p` is a pullback. -/
lemma isPullback_fiberPair (p : V' ⟶ V) :
    IsPullback (fiberPairFst p) (fiberPairSnd p) p p := by
  refine IsPullback.of_forall_isPullback_app fun c ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (fiberPairFst_comp p) c, fun x y h ↦ ?_,
    fun x y h ↦ ⟨⟨(x, y), h⟩, rfl, rfl⟩⟩
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- The subfunctor of `fiberPairFunctor u` consisting of pairs `(a, b)` with the same image under
`u` that have the same class modulo `u⁻¹ U` (either `a = b`, or both lie in `u⁻¹ U`). -/
def Subfunctor.sameClassLocus {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y) :
    Subfunctor (fiberPairFunctor u) :=
  Subfunctor.equalizer ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairFst u)
      ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairSnd u) ⊔
    U.preimage (fiberPairFst u ≫ u)

/-- Membership in `Subfunctor.sameClassLocus u U`. -/
@[simp]
theorem Subfunctor.mem_sameClassLocus_iff {E Y : C ⥤ Type w} (u : E ⟶ Y) (U : Subfunctor Y)
    {c : C} (p : (fiberPairFunctor u).obj c) :
    p ∈ (Subfunctor.sameClassLocus u U).obj c ↔
      p.val.fst = p.val.snd ∨ (u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c) := by
  have heq : p ∈ (Subfunctor.equalizer ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairFst u)
      ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairSnd u)).obj c ↔ p.val.fst = p.val.snd :=
    Subfunctor.mem_equalizer_iff ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairFst u)
      ((⊤ : Subfunctor (fiberPairFunctor u)).ι ≫ fiberPairSnd u) ⟨p, trivial⟩
  have hpre : p ∈ (U.preimage (fiberPairFst u ≫ u)).obj c ↔
      u.app c p.val.fst ∈ U.obj c ∧ u.app c p.val.snd ∈ U.obj c := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.comp_app,
      ConcreteCategory.comp_apply, fiberPairFst_app]
    exact ⟨fun h ↦ ⟨h, p.property ▸ h⟩, And.left⟩
  simpa only [Subfunctor.sameClassLocus, Subfunctor.max_obj, Set.mem_union] using
    or_congr heq hpre

end FiberPair

end CategoryTheory
