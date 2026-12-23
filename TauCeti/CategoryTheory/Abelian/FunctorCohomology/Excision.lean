/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree

/-!
# Excision for relative free abelian functors

Let `F : C ⥤ AddCommGrpCat` be a coefficient functor. For a subfunctor `U` of `V` and a map
`u : V' ⟶ V` injective off `u⁻¹ U` (e.g. a monomorphism), the sequence
`0 ⟶ ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U] ⟶ ℤ[V] / ℤ[range u ⊔ U] ⟶ 0` is short exact
(`CategoryTheory.Subfunctor.shortExact_relativeFreeMap`). With the local-to-global statement for
dense subfunctors, its long exact `Ext` sequence gives two comparison results.

## Main results

* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap_id`: if `U' ≤ U` and `U'` is
  dense in `U` for `F`, then `ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` is an equivalence for `F`.
* `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap` (**excision**): if `u` is
  injective off `u⁻¹ U` (e.g. a monomorphism) and `range u ⊔ U` is dense in `V` for `F`, then
  `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]` is an equivalence for `F`.
* `CategoryTheory.Subfunctor.whiskerLeft_relativeFreeMap`: restricting `relativeFreeMap` along a
  functor gives `relativeFreeMap` of the restricted subfunctors.

## References

Adapted from `New.Variety.relFreeAb.isCohomEquiv_of_le` and `New.Variety.relFreeAb.excision` in
`grh-lean` (https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean),
Apache 2.0, Copyright 2026 Anthropic, PBC, restated with Mathlib's Ext groups. A first Tau Ceti
formalization of these statements is by weiwensangsang (https://github.com/TauCetiProject/TauCeti/pull/53079).

`CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop` is a variant for the same map and
coefficients with Zariski descent: `u` need not be injective off `u⁻¹ U`, and density for any `F`
is replaced by Zariski-local conditions on `range u ⊔ U` and on the same-class locus of `u`.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

/-- `relativeFreeMap` along the restriction `u⁻¹ U ⟶ U` of `u` is `Subfunctor.relFreeMap u U`. -/
theorem CategoryTheory.Subfunctor.relativeFreeMap_preimage_eq_relFreeMap {C : Type u}
    [Category.{v} C] {V' V : C ⥤ Type w} (U : Subfunctor V) (u : V' ⟶ V) :
    (U.preimage u).relativeFreeMap U u le_rfl = relFreeMap u U :=
  (cancel_epi (cokernel.π _)).1 (by simp)

/-- Restricting `relativeFreeMap` along a functor `G` is `relativeFreeMap` of the restricted
subfunctors, up to `Subfunctor.whiskerLeftCokernelFreeIso`. -/
lemma CategoryTheory.Subfunctor.whiskerLeft_relativeFreeMap {C D : Type*} [Category* C]
    [Category* D] (G : D ⥤ C) {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (f : V' ⟶ V) (h : U' ≤ U.preimage f) :
    (U'.whiskerLeftCokernelFreeIso G).inv ≫ Functor.whiskerLeft G (U'.relativeFreeMap U f h) ≫
      (U.whiskerLeftCokernelFreeIso G).hom =
    (U'.whiskerLeft G).relativeFreeMap (U.whiskerLeft G) (Functor.whiskerLeft G f)
      (whiskerLeft_le_preimage G h) := by
  refine (cancel_epi (cokernel.π (Functor.whiskerRight (U'.whiskerLeft G).ι
    AddCommGrpCat.free))).1 ?_
  rw [← whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc, Iso.hom_inv_id_assoc,
    ← Functor.whiskerLeft_comp_assoc, π_comp_relativeFreeMap, Functor.whiskerLeft_comp_assoc,
    whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom, π_comp_relativeFreeMap]
  -- both sides are `ℤ[f]` restricted along `G`, followed by the projection
  rfl

namespace CategoryTheory.Subfunctor.IsDenseFor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}}

/-- If `U' ≤ U` are subfunctors of `V` and `U'` is dense in `U` for `F`, then
`ℤ[V] / ℤ[U'] ⟶ ℤ[V] / ℤ[U]` is an equivalence for `F`. -/
theorem isExtEquivFor_relativeFreeMap_id {V : C ⥤ Type (max u v w)} {U' U : Subfunctor V}
    (h : U' ≤ U) (hd : (U'.preimage U.ι).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (U'.relativeFreeMap U (𝟙 V) (h.trans U.preimage_id.ge)) := by
  -- by the short exact sequence of `U.ι`, the map onto `ℤ[V] / ℤ[range U.ι ⊔ U']` is one
  have hg := isExtEquivFor_g_of_shortExact (U'.shortExact_relativeFreeMap U.ι
    fun c ↦ (injective_of_mono (U.ι.app c)).injOn)
    ((isExtEquivFor_iff_of_shortExact (U'.preimage U.ι).shortExact_free).1 hd.isExtEquivFor)
  have e : range U.ι ⊔ U' = U := by rw [range_ι, sup_eq_left.2 h]
  convert hg using 2 <;> rw [e]

/-- **Excision.** Let `U` be a subfunctor of `V` and `u : V' ⟶ V` injective off `u⁻¹ U` (e.g. a
monomorphism) such that `range u ⊔ U` is dense in `V` for `F`. Then
`ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`, which is `Subfunctor.relFreeMap u U`
(`Subfunctor.relativeFreeMap_preimage_eq_relFreeMap`), is an equivalence for `F`. -/
theorem isExtEquivFor_relativeFreeMap {V' V : C ⥤ Type (max u v w)} {U : Subfunctor V}
    {u : V' ⟶ V} (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ)
    (hd : (range u ⊔ U).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F ((U.preimage u).relativeFreeMap U u le_rfl) :=
  (isExtEquivFor_iff_of_shortExact (U.shortExact_relativeFreeMap u hu)).2
    ((isExtEquivFor_iff_of_shortExact (range u ⊔ U).shortExact_free).1 hd.isExtEquivFor)

end CategoryTheory.Subfunctor.IsDenseFor
