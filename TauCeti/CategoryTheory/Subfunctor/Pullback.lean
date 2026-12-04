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
# Pullbacks from ranges of monomorphisms

For Type-valued functors, a commuting square with monomorphisms on two parallel sides is a
pullback when one side's range is the inverse image of the other's. This criterion reduces
pullback squares of inclusions to equalities of subfunctors. We also record the canonical
isomorphism `(U.preimage u).toFunctor ≅ (Subfunctor.range u ⊓ U).toFunctor` induced by a
monomorphism `u : V' ⟶ V`.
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


/-- For a monomorphism `u : V' ⟶ V` and a subfunctor `U : Subfunctor V`, the restriction of
`Subfunctor.toRange u : V' ≅ (range u).toFunctor` identifies `(U.preimage u).toFunctor` with
`(range u ⊓ U).toFunctor`. -/
noncomputable def Subfunctor.preimageIsoRangeInf {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (U.preimage u).toFunctor ≅ (Subfunctor.range u ⊓ U).toFunctor :=
  haveI : IsIso (Subfunctor.toRange u) := inferInstance
  have hinv_u : inv (Subfunctor.toRange u) ≫ u = (Subfunctor.range u).ι :=
    (IsIso.inv_comp_eq (Subfunctor.toRange u)).mpr (Subfunctor.toRange_ι u).symm
  have hhom : Subfunctor.range ((U.preimage u).ι ≫ u) ≤ Subfunctor.range u ⊓ U := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨⟨x.val, rfl⟩, x.property⟩
  have hinv : Subfunctor.range (Subfunctor.homOfLe (inf_le_left : Subfunctor.range u ⊓ U ≤
      Subfunctor.range u) ≫ inv (Subfunctor.toRange u)) ≤ U.preimage u := by
    rintro c _ ⟨y, rfl⟩
    rw [Subfunctor.preimage_obj, Set.mem_preimage]
    have hcomp : (Subfunctor.homOfLe (inf_le_left : Subfunctor.range u ⊓ U ≤ Subfunctor.range u) ≫
        inv (Subfunctor.toRange u)) ≫ u = (Subfunctor.range u ⊓ U).ι := by
      rw [Category.assoc, hinv_u, Subfunctor.homOfLe_ι]
    have happ : u.app c ((Subfunctor.homOfLe (inf_le_left : Subfunctor.range u ⊓ U ≤
        Subfunctor.range u) ≫ inv (Subfunctor.toRange u)).app c y) = y.val := by
      simpa [Subfunctor.ι_app] using congrArg (fun f ↦ f.app c y) hcomp
    rw [happ]
    exact y.property.2
  { hom := Subfunctor.lift ((U.preimage u).ι ≫ u) hhom
    inv := Subfunctor.lift (Subfunctor.homOfLe inf_le_left ≫ inv (Subfunctor.toRange u)) hinv
    hom_inv_id := (cancel_mono (U.preimage u).ι).mp <| (cancel_mono u).mp <| by
      rw [Category.assoc, Category.assoc, Subfunctor.lift_ι_assoc _ hinv, Category.assoc, hinv_u,
        Subfunctor.homOfLe_ι, Subfunctor.lift_ι _ hhom, Category.id_comp]
    inv_hom_id := (cancel_mono (Subfunctor.range u ⊓ U).ι).mp <| by
      rw [Category.assoc, Subfunctor.lift_ι _ hhom, ← Category.assoc,
        Subfunctor.lift_ι _ hinv, Category.assoc, hinv_u, Subfunctor.homOfLe_ι,
        Category.id_comp] }

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_ι {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫ (Subfunctor.range u ⊓ U).ι =
      (U.preimage u).ι ≫ u := by
  dsimp [Subfunctor.preimageIsoRangeInf]
  exact Subfunctor.lift_ι _ _

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_comp_left {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫
        Subfunctor.homOfLe (inf_le_left : Subfunctor.range u ⊓ U ≤ Subfunctor.range u) =
      (U.preimage u).ι ≫ Subfunctor.toRange u :=
  (cancel_mono (Subfunctor.range u).ι).mp <| by
    rw [Category.assoc, Subfunctor.homOfLe_ι, Category.assoc, Subfunctor.toRange_ι,
      Subfunctor.preimageIsoRangeInf_hom_ι]

@[reassoc (attr := simp)]
lemma Subfunctor.preimageIsoRangeInf_hom_comp_right {C : Type u} [Category.{v} C]
    {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V) :
    (Subfunctor.preimageIsoRangeInf u U).hom ≫
        Subfunctor.homOfLe (inf_le_right : Subfunctor.range u ⊓ U ≤ U) =
      U.fromPreimage u :=
  (cancel_mono U.ι).mp <| by
    rw [Category.assoc, Subfunctor.homOfLe_ι, Subfunctor.fromPreimage_ι,
      Subfunctor.preimageIsoRangeInf_hom_ι]

end CategoryTheory
