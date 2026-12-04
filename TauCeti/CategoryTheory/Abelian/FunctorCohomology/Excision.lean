/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Excision and triple Ext-equivalence for relative free abelian functors

For a monomorphism `u : V' ⟶ V` of Type-valued functors and `U : Subfunctor V`, the short exact
sequence of triples `0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` from
`TauCeti.CategoryTheory.Subfunctor.RelativeFree` yields two cohomological comparison principles
for `Extⁿ(-, F)`:

* `CategoryTheory.Subfunctor.isExtEquivFor_relativeFreeMap_of_le`: if `U' ≤ U` are subfunctors of
  `V` and `ℤ[U'] ⟶ ℤ[U]` (whiskered from `Subfunctor.homOfLe h_le`) is an Ext-equivalence for `F`,
  then `ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` is an Ext-equivalence for `F`.
* `CategoryTheory.Subfunctor.isExtEquivFor_relativeFreeMap_excision`: if `ℤ[range u ⊔ U] ⟶ ℤ[V]`
  is an Ext-equivalence for `F`, then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]` is an Ext-equivalence for
  `F`.

Both theorems take the sharp `IsExtEquivFor` hypothesis directly; once §2.4(b) (`IsDenseFor`
implies `IsExtEquivFor` for arbitrary functors, which depends on §2.3 Čech descent) is formalized,
density hypotheses compose directly with both results.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.isCohomEquiv_of_le`,
`New.Variety.relFreeAb.excision`), generalized to arbitrary universes `t, w, v, u` and sharpened
to require only Ext-equivalence of the relevant subfunctor inclusion rather than global density.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- If `U' ≤ U` are subfunctors of `V` and `ℤ[U'] ⟶ ℤ[U]` is an Ext-equivalence for `F`, then
`ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` is an Ext-equivalence for `F`. -/
theorem Subfunctor.isExtEquivFor_relativeFreeMap_of_le [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V : C ⥤ Type w} {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (Subfunctor.homOfLe h_le) AddCommGrpCat.free)) :
    IsExtEquivFor.{t} F (Subfunctor.relativeFreeMap (U' := U') (U := U) (𝟙 V)
      (by rw [Subfunctor.preimage_id]; exact h_le)) := by
  have h_pre : IsExtEquivFor.{t} F
      (Functor.whiskerRight (U'.preimage U.ι).ι AddCommGrpCat.free) := by
    have : Mono (Subfunctor.homOfLe h_le) := mono_of_mono_fac (Subfunctor.homOfLe_ι h_le)
    have hrange : Subfunctor.range (Subfunctor.homOfLe h_le) = U'.preimage U.ι := by
      apply le_antisymm
      · rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp, Subfunctor.homOfLe_ι,
          Subfunctor.range_ι]
      · rintro c ⟨x, hx⟩ hx'
        exact ⟨⟨x, hx'⟩, Subtype.ext rfl⟩
    let e := Subfunctor.isoOfRangeEq (Subfunctor.homOfLe h_le) hrange
    have hcomp : Functor.whiskerRight e.hom AddCommGrpCat.free ≫
        Functor.whiskerRight (U'.preimage U.ι).ι AddCommGrpCat.free =
        Functor.whiskerRight (Subfunctor.homOfLe h_le) AddCommGrpCat.free := by
      rw [← Functor.whiskerRight_comp, Subfunctor.isoOfRangeEq_hom_ι]
    exact ((isExtEquivFor_of_isIso (F := F)
      (Functor.whiskerRight e.hom AddCommGrpCat.free)).comp_iff_right _).mp (hcomp.symm ▸ h_eq)
  have hS := Subfunctor.shortExact_mk_relativeFreeMap U.ι U'
  have h₁ := (isExtEquivFor_iff_of_shortExact (U'.preimage U.ι).shortExact_free).mp h_pre
  have hU : Subfunctor.range U.ι ⊔ U' = U := by rw [Subfunctor.range_ι, sup_eq_left]; exact h_le
  clear h_eq
  revert h_le
  rw [← hU]
  exact fun _ ↦ (isExtEquivFor_g_iff_of_shortExact hS).mpr h₁

/-- **Excision** for relative free abelian functors: if `u : V' ⟶ V` is a monomorphism and
`ℤ[range u ⊔ U] ⟶ ℤ[V]` is an Ext-equivalence for `F`, then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`
is an Ext-equivalence for `F`. -/
theorem Subfunctor.isExtEquivFor_relativeFreeMap_excision [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free)) :
    IsExtEquivFor.{t} F (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u)) :=
  (isExtEquivFor_iff_of_shortExact (Subfunctor.shortExact_mk_relativeFreeMap u U)).mpr
    ((isExtEquivFor_iff_of_shortExact (Subfunctor.range u ⊔ U).shortExact_free).mp h_eq)

end CategoryTheory
