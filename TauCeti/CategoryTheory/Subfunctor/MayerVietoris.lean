/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Lattice

/-!
# Mayer–Vietoris short exact sequence for subfunctors

For subfunctors `U, V : Subfunctor Y` of a set-valued functor `Y : C ⥤ Type w`, the pointwise
pushout square `U ⊓ V → U, V → U ⊔ V` is preserved by `AddCommGrpCat.free`, giving the
Mayer–Vietoris short exact sequence `0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0`.
Consequently, any closed class `P : ObjectProperty (C ⥤ AddCommGrpCat.{w})` containing `ℤ[U]`
for every `U` in a family closed under binary intersections also contains `ℤ[⨆ i, U i]` for
every finite family `U` of members.

## Main results

* `CategoryTheory.Subfunctor.mayerVietorisShortComplex`: the Mayer–Vietoris short complex
  `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]`, with projection lemmas
  `mayerVietorisShortComplex_X₁`, `mayerVietorisShortComplex_X₂`,
  `mayerVietorisShortComplex_X₃`, `mayerVietorisShortComplex_f_fst`,
  `mayerVietorisShortComplex_f_snd`, `mayerVietorisShortComplex_inl_g`, and
  `mayerVietorisShortComplex_inr_g`.
* `CategoryTheory.Subfunctor.shortExact_mayerVietorisShortComplex`: the Mayer–Vietoris short complex
  is short exact.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_sup`: a closed class containing
  `ℤ[U ⊓ V]`, `ℤ[U]`, and `ℤ[V]` contains `ℤ[U ⊔ V]`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_finset_sup`: a closed class containing
  `ℤ[U]` for all `U` in an intersection-closed family `S` contains `ℤ[s.sup id]` for every
  finite `s ⊆ S`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_iSup`: indexed finite-family version
  for `[Finite ι]`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
(`New.Variety.mayer_vietoris_shortExact` and `New.Variety.IsClosedClass.freeAb_iSup`).
Built on Mathlib's `CommSq.shortComplex` for the Mayer–Vietoris complex and
`IsPushout.exact_shortComplex` for exactness.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {Y : C ⥤ Type w}

/-- The Mayer–Vietoris short complex `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]` for two subfunctors
`U, V` of `Y`, defined via `CommSq.shortComplex`. -/
noncomputable def Subfunctor.mayerVietorisShortComplex (U V : Subfunctor Y) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  (CommSq.mk
    (f := Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free)
    (g := Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free)
    (h := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free)
    (i := Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free)
    (by
      rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp]
      refine congrArg (Functor.whiskerRight · AddCommGrpCat.free) ?_
      rw [← cancel_mono (U ⊔ V).ι, Category.assoc, Category.assoc]
      simp only [Subfunctor.homOfLe_ι])).shortComplex

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_X₁ (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).X₁ = (U ⊓ V).toFunctor ⋙ AddCommGrpCat.free := by
  rfl

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_X₂ (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).X₂ =
      ((U.toFunctor ⋙ AddCommGrpCat.free) ⊞ (V.toFunctor ⋙ AddCommGrpCat.free)) := by
  rfl

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_X₃ (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).X₃ = (U ⊔ V).toFunctor ⋙ AddCommGrpCat.free := by
  rfl

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_f_fst (U V : Subfunctor Y) :
    eqToHom (U.mayerVietorisShortComplex_X₁ V).symm ≫ (U.mayerVietorisShortComplex V).f ≫
        eqToHom (U.mayerVietorisShortComplex_X₂ V) ≫ biprod.fst =
      Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free := by
  unfold mayerVietorisShortComplex
  simp

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_f_snd (U V : Subfunctor Y) :
    eqToHom (U.mayerVietorisShortComplex_X₁ V).symm ≫ (U.mayerVietorisShortComplex V).f ≫
        eqToHom (U.mayerVietorisShortComplex_X₂ V) ≫ biprod.snd =
      -Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free := by
  unfold mayerVietorisShortComplex
  simp

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_inl_g (U V : Subfunctor Y) :
    biprod.inl ≫ eqToHom (U.mayerVietorisShortComplex_X₂ V).symm ≫
        (U.mayerVietorisShortComplex V).g ≫ eqToHom (U.mayerVietorisShortComplex_X₃ V) =
      Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free := by
  simp [mayerVietorisShortComplex]

@[simp]
lemma Subfunctor.mayerVietorisShortComplex_inr_g (U V : Subfunctor Y) :
    biprod.inr ≫ eqToHom (U.mayerVietorisShortComplex_X₂ V).symm ≫
        (U.mayerVietorisShortComplex V).g ≫ eqToHom (U.mayerVietorisShortComplex_X₃ V) =
      Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free := by
  simp [mayerVietorisShortComplex]

/-- **Mayer–Vietoris**: for two subfunctors `U, V` of `Y`, the sequence
`0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_mayerVietorisShortComplex (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).ShortExact := by
  have hpush : IsPushout
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free) :=
    IsPushout.of_forall_isPushout_app fun c ↦ by
      have hsq : Lattice.BicartSq ((U ⊓ V).obj c) (U.obj c) (V.obj c) ((U ⊔ V).obj c) :=
        ⟨Subfunctor.max_obj U V c, Subfunctor.min_obj U V c⟩
      exact (Types.isPushout_of_bicartSq hsq).map AddCommGrpCat.free
  refine ShortComplex.ShortExact.mk' hpush.exact_shortComplex ?_ hpush.epi_shortComplex_g
  dsimp [mayerVietorisShortComplex, CommSq.shortComplex]
  infer_instance

/-- A closed class of functors `C ⥤ AddCommGrpCat.{w}` containing `ℤ[U ⊓ V]`, `ℤ[U]`, and `ℤ[V]`
also contains `ℤ[U ⊔ V]`. -/
theorem ObjectProperty.IsClosedClass.prop_free_sup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass] {U V : Subfunctor Y}
    (hinf : P ((U ⊓ V).toFunctor ⋙ AddCommGrpCat.free))
    (hU : P (U.toFunctor ⋙ AddCommGrpCat.free))
    (hV : P (V.toFunctor ⋙ AddCommGrpCat.free)) :
    P ((U ⊔ V).toFunctor ⋙ AddCommGrpCat.free) :=
  (ObjectProperty.IsClosedClass.prop_X₂_iff_prop_X₃
    (U.shortExact_mayerVietorisShortComplex V) hinf).mp (P.prop_biprod hU hV)

/-- If `P` is a closed class of functors `C ⥤ AddCommGrpCat.{w}` and `S` is a family of
subfunctors of `Y` closed under binary intersections with `ℤ[U] ∈ P` for every `U ∈ S`, then
`ℤ[s.sup id] ∈ P` for every finite subfamily `s ⊆ S`. -/
theorem ObjectProperty.IsClosedClass.prop_free_finset_sup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    {S : Set (Subfunctor Y)} (hS_inf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (hS : ∀ U ∈ S, P (U.toFunctor ⋙ AddCommGrpCat.free)) :
    ∀ s : Finset (Subfunctor Y), (↑s : Set (Subfunctor Y)) ⊆ S →
      P ((s.sup id).toFunctor ⋙ AddCommGrpCat.free) := by
  classical
  suffices ∀ n : ℕ, ∀ s : Finset (Subfunctor Y), s.card = n → (↑s : Set (Subfunctor Y)) ⊆ S →
      P ((s.sup id).toFunctor ⋙ AddCommGrpCat.free) from fun s hs ↦ this s.card s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · refine ObjectProperty.IsClosedClass.prop_of_isZero ?_
      rw [Finset.sup_empty]
      refine Functor.isZero _ fun c ↦ ?_
      have hEmpty : IsEmpty ((⊥ : Subfunctor Y).toFunctor.obj c) := by
        rw [Subfunctor.toFunctor_obj, Subfunctor.bot_obj]
        infer_instance
      exact (IsInitial.isInitialObj AddCommGrpCat.free _
        ((Types.initial_iff_empty _).mpr hEmpty).some).isZero
    · set t : Finset (Subfunctor Y) := s.erase U
      have ht_lt : t.card < n := hcard ▸ Finset.card_erase_lt_of_mem hU
      have ht_sub : (↑t : Set (Subfunctor Y)) ⊆ S :=
        (Finset.coe_subset.mpr (Finset.erase_subset U s)).trans hs
      rw [← Finset.insert_erase hU, Finset.sup_insert, id_eq]
      refine ObjectProperty.IsClosedClass.prop_free_sup ?_ (hS U (hs hU))
        (ih t.card ht_lt t rfl ht_sub)
      have hinf_eq : U ⊓ t.sup id = (t.image (U ⊓ ·)).sup id := by
        rw [Finset.sup_image, Finset.sup_eq_iSup, Finset.sup_eq_iSup, inf_comm U,
          Subfunctor.iSup_min]
        simp_rw [Subfunctor.iSup_min, inf_comm _ U]
        rfl
      rw [hinf_eq]
      refine ih (t.image (U ⊓ ·)).card (Finset.card_image_le.trans_lt ht_lt) _ rfl ?_
      rw [Finset.coe_image, Set.image_subset_iff]
      intro V hV
      exact hS_inf U (hs hU) V (ht_sub hV)

/-- If `P` is a closed class of functors `C ⥤ AddCommGrpCat.{w}` and `S` is a family of
subfunctors of `Y` closed under binary intersections with `ℤ[U] ∈ P` for every `U ∈ S`, then
`ℤ[⨆ i, U i] ∈ P` for every finite family `U : ι → Subfunctor Y` in `S`. -/
theorem ObjectProperty.IsClosedClass.prop_free_iSup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    {S : Set (Subfunctor Y)} (hS_inf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (hS : ∀ U ∈ S, P (U.toFunctor ⋙ AddCommGrpCat.free))
    {ι : Type*} [Finite ι] {U : ι → Subfunctor Y} (hU : ∀ i, U i ∈ S) :
    P ((⨆ i, U i).toFunctor ⋙ AddCommGrpCat.free) := by
  classical
  cases nonempty_fintype ι
  have hsup : ⨆ i, U i = (Finset.univ.image U).sup id := by
    simp only [Finset.sup_image, Function.id_comp, Finset.sup_univ_eq_iSup]
  rw [hsup]
  refine ObjectProperty.IsClosedClass.prop_free_finset_sup hS_inf hS (Finset.univ.image U) ?_
  rw [Finset.coe_image, Set.image_subset_iff]
  intro i _
  exact hU i

end CategoryTheory
