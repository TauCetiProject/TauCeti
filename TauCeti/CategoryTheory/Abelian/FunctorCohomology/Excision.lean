/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree

/-!
# Ext-excision for relative free abelian functors

For a functor `V : C ⥤ Type w` and subfunctors `U' ≤ U` of `V`, the short exact sequence of triples
from `TauCeti.CategoryTheory.Subfunctor.RelativeFree` yields two Ext-comparison theorems:
invariance of `Extⁿ(ℤ[V] / ℤ[-], F)` under Ext-equivalent enlargements of the subfunctor, and
excision for monomorphisms `u : V' ⟶ V` whose image together with `U` is Ext-equivalent to `V`.

## Main results

* `CategoryTheory.Subfunctor.bijective_precomp_relativeFreeMap_of_le`: if `U' ≤ U` and
  `ℤ[U'] ⟶ ℤ[U]` is an Ext-equivalence for `F`, then `ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` induces
  bijections on `Extⁿ(-, F)` for all `n`.
* `CategoryTheory.Subfunctor.isExtEquivFor_relativeFreeMap_excision`: **excision** — if
  `u : V' ⟶ V` is a monomorphism and `ℤ[range u ⊔ U] ⟶ ℤ[V]` is an Ext-equivalence for `F`, then
  `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]` is an Ext-equivalence for `F`.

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
`ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` induces bijections on `Extⁿ(-, F)` for every `n`. -/
theorem Subfunctor.bijective_precomp_relativeFreeMap_of_le [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V : C ⥤ Type w} {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (U'.preimage U.ι).ι AddCommGrpCat.free)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ (Subfunctor.relativeFreeMap (U' := U') (U := U) (𝟙 V)
        (by rw [Subfunctor.preimage_id]; exact h_le))).precomp F (zero_add n)) := by
  have hS := Subfunctor.shortExact_relativeFreeTripleShortComplex U.ι U'
  have h₁ : ∀ m, Subsingleton
      (Ext.{t} (Subfunctor.relativeFreeTripleShortComplex U.ι U').X₁ F m) := by
    rw [Subfunctor.relativeFreeTripleShortComplex_X₁]
    exact (isExtEquivFor_iff_of_shortExact (U'.preimage U.ι).shortExact_free).mp h_eq
  have hU : Subfunctor.range U.ι ⊔ U' = U := by rw [Subfunctor.range_ι, sup_eq_left]; exact h_le
  have hg : Function.Bijective
      ((Ext.mk₀ (Subfunctor.relativeFreeTripleShortComplex U.ι U').g).precomp F (zero_add n)) :=
    ⟨hS.precomp_mk₀_g_injective F fun m _ y ↦ ⟨0, @Subsingleton.elim _ (h₁ m) _ _⟩,
      fun x ↦ Ext.contravariant_sequence_exact₂ hS F x (@Subsingleton.elim _ (h₁ n) _ _)⟩
  rw [Subfunctor.relativeFreeTripleShortComplex_g] at hg
  have haux : ∀ {A₂ A₃ : C ⥤ AddCommGrpCat.{w}} (h₂ : A₂ = _) (h₃ : A₃ = _),
      Function.Bijective ((Ext.mk₀ (eqToHom h₂ ≫
        Subfunctor.relativeFreeMap (U' := U') (U := Subfunctor.range U.ι ⊔ U') (𝟙 V)
          (by rw [Subfunctor.preimage_id]; exact le_sup_right) ≫
        eqToHom h₃.symm)).precomp F (zero_add n)) →
      Function.Bijective ((Ext.mk₀ (Subfunctor.relativeFreeMap (U' := U')
        (U := Subfunctor.range U.ι ⊔ U') (𝟙 V)
        (by rw [Subfunctor.preimage_id]; exact le_sup_right))).precomp F (zero_add n)) := by
    rintro _ _ rfl rfl h; simpa using h
  have hg' := haux (Subfunctor.relativeFreeTripleShortComplex_X₂ U.ι U')
    (Subfunctor.relativeFreeTripleShortComplex_X₃ U.ι U') hg
  have hstep : ∀ (W : Subfunctor V) (hW : U' ≤ W), Subfunctor.range U.ι ⊔ U' = W →
      Function.Bijective ((Ext.mk₀ (Subfunctor.relativeFreeMap (U' := U') (U := W) (𝟙 V)
        (by rw [Subfunctor.preimage_id]; exact hW))).precomp F (zero_add n)) := by
    rintro _ _ rfl; exact hg'
  exact hstep U h_le hU

/-- **Excision** for relative free abelian functors: if `u : V' ⟶ V` is a monomorphism and
`ℤ[range u ⊔ U] ⟶ ℤ[V]` is an Ext-equivalence for `F`, then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`
is an Ext-equivalence for `F`. -/
theorem Subfunctor.isExtEquivFor_relativeFreeMap_excision [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}} {V' V : C ⥤ Type w} (u : V' ⟶ V) [Mono u] (U : Subfunctor V)
    (h_eq : IsExtEquivFor.{t} F
      (Functor.whiskerRight (Subfunctor.range u ⊔ U).ι AddCommGrpCat.free)) :
    IsExtEquivFor.{t} F (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u)) := by
  have hS := Subfunctor.shortExact_relativeFreeTripleShortComplex u U
  have hf : IsExtEquivFor.{t} F (Subfunctor.relativeFreeTripleShortComplex u U).f :=
    (isExtEquivFor_iff_of_shortExact hS).mpr <| by
      rw [Subfunctor.relativeFreeTripleShortComplex_X₃]
      exact (isExtEquivFor_iff_of_shortExact (Subfunctor.range u ⊔ U).shortExact_free).mp h_eq
  rw [Subfunctor.relativeFreeTripleShortComplex_f] at hf
  have haux : ∀ {A₁ A₂ : C ⥤ AddCommGrpCat.{w}} (h₁ : A₁ = _) (h₂ : A₂ = _),
      IsExtEquivFor.{t} F (eqToHom h₁ ≫
        Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u) ≫ eqToHom h₂.symm) →
      IsExtEquivFor.{t} F
        (Subfunctor.relativeFreeMap u (le_rfl : U.preimage u ≤ U.preimage u)) := by
    rintro _ _ rfl rfl h; simpa using h
  exact haux (Subfunctor.relativeFreeTripleShortComplex_X₁ u U)
    (Subfunctor.relativeFreeTripleShortComplex_X₂ u U) hf

end CategoryTheory
