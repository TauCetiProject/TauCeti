/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Lattice
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Mayer–Vietoris short exact sequence for subfunctors

For a functor `F : C ⥤ Type w`, write `ℤ[F]` for `F ⋙ AddCommGrpCat.free`, and for a subfunctor
`U : Subfunctor Y`, write `ℤ[U]` for `ℤ[U.toFunctor]`. For subfunctors `U, V : Subfunctor Y`, the
pointwise pushout square `U ⊓ V → U, V → U ⊔ V` is preserved by `AddCommGrpCat.free`, giving the
Mayer–Vietoris short exact sequence `0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0`.
Consequently, any closed class `P : ObjectProperty (C ⥤ AddCommGrpCat.{w})` containing `ℤ[U]`
for every `U` in a family closed under binary intersections also contains `ℤ[⨆ i, U i]` for
every finite family `U` of members.

## Main results

* `CategoryTheory.Subfunctor.isPushout_free`: the free abelian group functor sends the
  intersection-union square of `U, V : Subfunctor Y` to a pushout square.
* `CategoryTheory.Subfunctor.isPushout_preimage`,
  `CategoryTheory.Subfunctor.isPushout_free_preimage`: for `u : V' ⟶ Y` injective off `u⁻¹ U`
  (e.g. a monomorphism), the square formed by the inclusions `u⁻¹ U ⟶ V'`, `U ⟶ range u ⊔ U` and
  the maps `u⁻¹ U ⟶ U`, `V' ⟶ range u ⊔ U` induced by `u` is a pushout, before and after applying
  `AddCommGrpCat.free`.
* `CategoryTheory.Subfunctor.mayerVietorisShortComplex`: the Mayer–Vietoris short complex
  `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]` with maps `x ↦ (x, -x)` and `(a, b) ↦ a + b`.
* `CategoryTheory.Subfunctor.shortExact_mayerVietorisShortComplex`: the Mayer–Vietoris short
  complex is short exact.
* `CategoryTheory.Subfunctor.isZero_free_bot`: `ℤ[⊥]` is a zero object.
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

/-- The free abelian group functor sends the intersection-union square of two subfunctors
`U, V : Subfunctor Y` to a pushout square in `C ⥤ AddCommGrpCat.{w}`. -/
theorem Subfunctor.isPushout_free (U V : Subfunctor Y) :
    IsPushout
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free) :=
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have hsq : Lattice.BicartSq ((U ⊓ V).obj c) (U.obj c) (V.obj c) ((U ⊔ V).obj c) :=
      ⟨Subfunctor.max_obj U V c, Subfunctor.min_obj U V c⟩
    exact (Types.isPushout_of_bicartSq hsq).map AddCommGrpCat.free

/-- Let `u : V' ⟶ Y` be injective off `u⁻¹ U` for a subfunctor `U` of `Y` (e.g. a monomorphism).
The square with top the inclusion `u⁻¹ U ⟶ V'`, left the restriction `u⁻¹ U ⟶ U` of `u`, right the
factorization `lift u _ : V' ⟶ range u ⊔ U` of `u` and bottom the inclusion `U ⟶ range u ⊔ U` is a
pushout. -/
theorem Subfunctor.isPushout_preimage {V' : C ⥤ Type w} (U : Subfunctor Y) (u : V' ⟶ Y)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    IsPushout (U.preimage u).ι (U.fromPreimage u) (lift u (le_sup_left : range u ≤ range u ⊔ U))
      (homOfLe (le_sup_right : U ≤ range u ⊔ U)) :=
  -- `Subfunctor.isPushout_free` does not apply: `V'` need not be isomorphic to `range u`
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have hsurj : Set.range ((homOfLe (le_sup_right : U ≤ range u ⊔ U)).app c) ⊔
        Set.range ((lift u (le_sup_left : range u ≤ range u ⊔ U)).app c) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      rw [max_obj, range_obj] at hx
      rcases hx with ⟨y, rfl⟩ | hx
      · exact Or.inr ⟨y, rfl⟩
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    exact (Types.isPushout_of_isPullback_of_mono ((U.isPullback_fromPreimage u).app c).flip
      (NatTrans.congr_app (homOfLe_ι _) c) (NatTrans.congr_app (lift_ι _ _) c) hsurj
      fun x y hx hy ↦ hu c (fun h ↦ hx ⟨⟨x, h⟩, rfl⟩) fun h ↦ hy ⟨⟨y, h⟩, rfl⟩).flip

/-- `Subfunctor.isPushout_preimage` after applying `AddCommGrpCat.free`. -/
theorem Subfunctor.isPushout_free_preimage {V' : C ⥤ Type w} (U : Subfunctor Y) (u : V' ⟶ Y)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    IsPushout (Functor.whiskerRight (U.preimage u).ι AddCommGrpCat.free)
      (Functor.whiskerRight (U.fromPreimage u) AddCommGrpCat.free)
      (Functor.whiskerRight (lift u (le_sup_left : range u ≤ range u ⊔ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (homOfLe (le_sup_right : U ≤ range u ⊔ U)) AddCommGrpCat.free) :=
  IsPushout.of_forall_isPushout_app fun c ↦
    ((U.isPushout_preimage u hu).app c).map AddCommGrpCat.free

/-- The Mayer–Vietoris short complex `ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V]` for two subfunctors
`U, V` of `Y`, with maps `x ↦ (x, -x)` and `(a, b) ↦ a + b`. -/
@[expose, simps! X₁ X₂ X₃ f g]
noncomputable def Subfunctor.mayerVietorisShortComplex (U V : Subfunctor Y) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  (U.isPushout_free V).shortComplex

instance (U V : Subfunctor Y) : Mono (U.mayerVietorisShortComplex V).f := by
  dsimp only [Subfunctor.mayerVietorisShortComplex, CommSq.shortComplex_f]
  infer_instance

/-- **Mayer–Vietoris**: for two subfunctors `U, V` of `Y`, the sequence
`0 ⟶ ℤ[U ⊓ V] ⟶ ℤ[U] ⊞ ℤ[V] ⟶ ℤ[U ⊔ V] ⟶ 0` is short exact. -/
theorem Subfunctor.shortExact_mayerVietorisShortComplex (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).ShortExact :=
  ShortComplex.ShortExact.mk' (U.isPushout_free V).exact_shortComplex
    inferInstance (U.isPushout_free V).epi_shortComplex_g

/-- The free abelian functor `ℤ[⊥]` on the bottom subfunctor of `Y` is a zero object. -/
theorem Subfunctor.isZero_free_bot :
    IsZero ((⊥ : Subfunctor Y).toFunctor ⋙ AddCommGrpCat.free) :=
  Functor.isZero _ fun c ↦ by
    have hEmpty : IsEmpty ((⊥ : Subfunctor Y).toFunctor.obj c) := by
      rw [Subfunctor.toFunctor_obj, Subfunctor.bot_obj]
      infer_instance
    exact (IsInitial.isInitialObj AddCommGrpCat.free _
      ((Types.initial_iff_empty _).mpr hEmpty).some).isZero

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
    · rw [Finset.sup_empty]
      exact ObjectProperty.IsClosedClass.prop_of_isZero Subfunctor.isZero_free_bot
    · set t : Finset (Subfunctor Y) := s.erase U
      have ht_lt : t.card < n := hcard ▸ Finset.card_erase_lt_of_mem hU
      have ht_sub : (↑t : Set (Subfunctor Y)) ⊆ S :=
        (Finset.coe_subset.mpr (Finset.erase_subset U s)).trans hs
      rw [← Finset.insert_erase hU, Finset.sup_insert, id_eq]
      refine ObjectProperty.IsClosedClass.prop_free_sup ?_ (hS U (hs hU))
        (ih t.card ht_lt t rfl ht_sub)
      have hinf_eq : U ⊓ t.sup id = (t.image (U ⊓ ·)).sup id := by
        simp [Finset.sup_image, Finset.sup_inf_distrib_left]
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
