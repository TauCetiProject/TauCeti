/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Pullbacks from ranges of monomorphisms

For Type-valued functors, a commuting square with monomorphisms on two parallel sides is a
pullback when one side's range is the inverse image of the other's. This criterion reduces
pullback squares of inclusions to equalities of subfunctors. We also record the range identity
`Subfunctor.range_homOfLe` for `U' ≤ U` and the canonical isomorphism
`(U.preimage u).toFunctor ≅ (Subfunctor.range u ⊓ U).toFunctor` induced by a monomorphism
`u : V' ⟶ V`.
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


/-- For `U' ≤ U`, the range of `Subfunctor.homOfLe h` is the preimage of `U'` under `U.ι`. -/
lemma Subfunctor.range_homOfLe {C : Type u} [Category.{v} C] {V : C ⥤ Type w}
    {U' U : Subfunctor V} (h : U' ≤ U) :
    Subfunctor.range (Subfunctor.homOfLe h) = U'.preimage U.ι := by
  apply le_antisymm
  · rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp, Subfunctor.homOfLe_ι,
      Subfunctor.range_ι]
  · rintro c ⟨x, hx⟩ hx'
    exact ⟨⟨x, hx'⟩, Subtype.ext rfl⟩

/-- For a monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`, the restriction of
`Subfunctor.toRange u : V' ≅ (range u).toFunctor` identifies `(U.preimage u).toFunctor` with
`(range u ⊓ U).toFunctor`. -/
noncomputable def Subfunctor.preimageIsoRangeInf {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (U.preimage u).toFunctor ≅ (Subfunctor.range u ⊓ U).toFunctor :=
  Subfunctor.isoOfRangeEq ((U.preimage u).ι ≫ u) <| le_antisymm
    (le_inf (Subfunctor.range_comp_le _ _)
      (by rw [Subfunctor.range_comp, Subfunctor.range_ι, Subfunctor.image_le_iff]))
    fun _ _ ⟨⟨x, hx⟩, hU⟩ ↦ ⟨⟨x, by simpa [hx] using hU⟩, hx⟩

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_ι {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫ (Subfunctor.range u ⊓ U).ι =
      (U.preimage u).ι ≫ u :=
  Subfunctor.isoOfRangeEq_hom_ι _ _

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_comp_left {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫
        Subfunctor.homOfLe (inf_le_left : Subfunctor.range u ⊓ U ≤ Subfunctor.range u) =
      (U.preimage u).ι ≫ Subfunctor.toRange u :=
  (cancel_mono (Subfunctor.range u).ι).mp <| by simp

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_comp_right {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫
        Subfunctor.homOfLe (inf_le_right : Subfunctor.range u ⊓ U ≤ U) =
      U.fromPreimage u :=
  (cancel_mono U.ι).mp <| by simp [Subfunctor.fromPreimage_ι]

end CategoryTheory
