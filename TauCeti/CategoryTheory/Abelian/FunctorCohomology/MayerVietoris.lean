/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.Data.Finset.Lattice.Fold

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
  `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]` for subfunctors `U, V : Subfunctor Y`.
* `CategoryTheory.Subfunctor.shortExact_mayerVietoris`: the Mayer–Vietoris short complex is
  short exact.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_sup`: a closed class containing
  `ℤ[U ⊓ V]`, `ℤ[U]`, and `ℤ[V]` contains `ℤ[U ⊔ V]`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_finset_sup`: a closed class containing
  `ℤ[U]` for all `U` in an intersection-closed family `S` contains `ℤ[s.sup id]` for every
  finite `s ⊆ S`.
* `CategoryTheory.ObjectProperty.IsClosedClass.prop_free_iSup`: indexed finite-family version
  for `[Finite ι]`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
(`New.Variety.mayer_vietoris_shortExact` and `New.Variety.IsClosedClass.freeAb_iSup`).
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {Y : C ⥤ Type w}

/-- The Mayer–Vietoris short complex `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]` for two subfunctors
`U, V` of `Y`, with maps `x ↦ (x, -x)` and `(x, y) ↦ x + y`. -/
@[expose] noncomputable def Subfunctor.mayerVietorisShortComplex (U V : Subfunctor Y) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk
    (biprod.lift (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))
        AddCommGrpCat.free)
      (-Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V))
        AddCommGrpCat.free))
    (biprod.desc (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V))
        AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V))
        AddCommGrpCat.free))
    (by
      have hcomp : Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U) ≫
          Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V) =
        Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V) ≫
          Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V) := rfl
      rw [biprod.lift_desc, Preadditive.neg_comp, ← Functor.whiskerRight_comp,
        ← Functor.whiskerRight_comp, hcomp, add_neg_cancel])

/-- **Mayer–Vietoris**: for two subfunctors `U, V` of `Y`, the sequence
`0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_mayerVietoris (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).ShortExact := by
  have hpush : IsPushout
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free) :=
    IsPushout.of_forall_isPushout_app fun _ ↦
      (Types.isPushout_of_bicartSq ⟨rfl, rfl⟩).map AddCommGrpCat.free
  refine ShortComplex.ShortExact.mk' hpush.exact_shortComplex ?_ hpush.epi_shortComplex_g
  have hmono : Mono (Functor.whiskerRight (U ⊓ V).ι AddCommGrpCat.free) :=
    (U ⊓ V).shortExact_free.mono_f
  have hfac : Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))
      AddCommGrpCat.free ≫ Functor.whiskerRight U.ι AddCommGrpCat.free =
      Functor.whiskerRight (U ⊓ V).ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _
    (@mono_of_mono_fac _ _ _ _ _ _ _ _ hmono hfac) (biprod.lift_fst _ _)

/-- A closed class of functors `C ⥤ AddCommGrpCat.{w}` containing `ℤ[U ⊓ V]`, `ℤ[U]`, and `ℤ[V]`
also contains `ℤ[U ⊔ V]`. -/
theorem ObjectProperty.IsClosedClass.prop_free_sup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass] {U V : Subfunctor Y}
    (hinf : P ((U ⊓ V).toFunctor ⋙ AddCommGrpCat.free))
    (hU : P (U.toFunctor ⋙ AddCommGrpCat.free))
    (hV : P (V.toFunctor ⋙ AddCommGrpCat.free)) :
    P ((U ⊔ V).toFunctor ⋙ AddCommGrpCat.free) :=
  (ObjectProperty.IsClosedClass.prop_X₂_iff_prop_X₃
    (U.shortExact_mayerVietoris V) hinf).mp (P.prop_biprod hU hV)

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
  suffices ∀ n : ℕ, ∀ s : Finset (Subfunctor Y), s.card ≤ n → (↑s : Set (Subfunctor Y)) ⊆ S →
      P ((s.sup id).toFunctor ⋙ AddCommGrpCat.free) from fun s hs ↦ this s.card s le_rfl hs
  intro n
  induction n with
  | zero =>
    intro s hcard _
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ObjectProperty.IsClosedClass.prop_of_isZero ?_
    rw [Finset.sup_empty, Limits.IsZero.iff_id_eq_zero]
    ext c : 2
    exact (AddCommGrpCat.adj.homEquiv ((⊥ : Subfunctor Y).toFunctor.obj c) _).injective
      (by ext y; exact False.elim y.property)
  | succ n ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · exact ih ∅ (Nat.zero_le n) (by simp)
    · set t : Finset (Subfunctor Y) := s.erase U
      have ht_card : t.card ≤ n := by
        have h1 : t.card = s.card - 1 := Finset.card_erase_of_mem hU
        omega
      have ht_sub : (↑t : Set (Subfunctor Y)) ⊆ S :=
        Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset U s)) hs
      rw [← Finset.insert_erase hU, Finset.sup_insert, id_eq]
      refine ObjectProperty.IsClosedClass.prop_free_sup ?_ (hS U (hs hU)) (ih t ht_card ht_sub)
      have hinf_eq : U ⊓ t.sup id = (t.image (U ⊓ ·)).sup id := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert V t' _ iht' =>
          rw [Finset.sup_insert, Finset.image_insert, Finset.sup_insert, id_eq, id_eq, ← iht']
          ext c x
          exact and_or_left
      rw [hinf_eq]
      refine ih (t.image (U ⊓ ·)) (Finset.card_image_le.trans ht_card) ?_
      rintro _ hW
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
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
  have hsup : ⨆ i, U i = (Finset.univ.image U).sup id :=
    le_antisymm (iSup_le fun i ↦ Finset.le_sup (f := id)
        (Finset.mem_image_of_mem U (Finset.mem_univ i)))
      (Finset.sup_le fun _ hW ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
        exact le_iSup U i)
  rw [hsup]
  refine ObjectProperty.IsClosedClass.prop_free_finset_sup hS_inf hS (Finset.univ.image U) ?_
  rintro _ hW
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
  exact hU i

end CategoryTheory
