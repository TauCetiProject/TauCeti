/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.RelationLocus

/-!
# Pullback relations on functor cohomology from relation loci

For a finite family of morphisms `f : ι → (W ⟶ Y)` and integer coefficients `c : ι → ℤ`, if the
inclusion `ℤ[relationLocus s c f] ⟶ ℤ[W]` induces an injective map on `Extⁿ(-, F)` (in particular,
whenever it is an equivalence for `F` in the sense of `CategoryTheory.IsExtEquivFor`), then the
pullback relation `∑ i ∈ s, c i • (Ext.mk₀ ℤ[f i]).precomp F (zero_add n) x = 0` holds on
`Extⁿ(ℤ[Y], F)`.

## Main results

* `TauCeti.sum_precomp_eq_zero_of_injective_relationLocus`: if precomposition with
  `ℤ[(relationLocus s c f).ι]` is injective on `Extⁿ(-, F)`, then
  `∑ i ∈ s, c i • (Ext.mk₀ ℤ[f i]).precomp F (zero_add n) x = 0`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
(`New.Variety.H.sum_map_eq_zero_of_relationLocus`).
-/

public section

open CategoryTheory Abelian

universe t w v u u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {W : C ⥤ Type w}

/-- If precomposition with `ℤ[(relationLocus s c f).ι]` is injective on `Extⁿ(-, F)`,
then `∑ i ∈ s, c i • (f i)* x = 0` for every class `x : Extⁿ(ℤ[Y], F)`. -/
theorem sum_precomp_eq_zero_of_injective_relationLocus
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} {ι : Type u'}
    {F : C ⥤ AddCommGrpCat.{w}}
    (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) {n : ℕ}
    (hinj : Function.Injective ((Ext.mk₀
      (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free)).precomp F (zero_add n)))
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i • (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F
      (zero_add n) x = 0 := by
  rw [← Ext.precomp_mk₀_sum_zsmul]
  exact Ext.precomp_mk₀_eq_zero_of_comp_eq_zero (whiskerRight_relationLocus_ι_comp s c f) hinj x

end TauCeti
