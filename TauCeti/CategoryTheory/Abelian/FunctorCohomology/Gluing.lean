/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.MayerVietoris
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Excision
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree.MayerVietoris

/-!
# Gluing of relative classes

For a subfunctor `U` of `V`, relative classes in `Hᵈ(W, U ∩ W; F)` glue over finite unions of
subfunctors `W` of `V` in the lowest degree `d` where they may be nonzero.

## Main results

* `CategoryTheory.Subfunctor.existsUnique_relFreeInter_gluing` (**gluing**): let `S` be a set of
  subfunctors of `V`, closed under finite intersections, with `Hⁿ(B, U ∩ B; F) = 0` for every
  `B ∈ S` and `n < d`, and let `W i ∈ S` (`i ∈ s`, a finite set) with `⋃ W i ∪ U` dense in `V`.
  Classes `x i ∈ Hᵈ(W i, U ∩ W i; F)` whose restrictions to the `W i ∩ W j` agree are the
  restrictions of exactly one class in `Hᵈ(V, U; F)`.

The proof combines the relative Mayer–Vietoris sequence
(`CategoryTheory.Subfunctor.shortExact_relFreeInter_mayerVietoris`) with the lattice gluing
`CategoryTheory.Functor.existsUnique_gluing_of_isExtEquivFor` and excision
(`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap`).

## References

* [ShortProof]: `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/Etale/RelativeChains.lean`
  (`New.Variety.relFreeAb.eq_zero_and_exists_glued_of_iSup`,
  `New.Variety.relFreeAb.exists_glued_class`). The lattice gluing used here is from
  https://github.com/TauCetiProject/TauCeti/pull/54308 (weiwensangsang).
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory.Subfunctor

/-- **Gluing of relative classes.** Let `S` be a set of subfunctors of `V`, closed under finite
intersections, with `Hⁿ(B, U ∩ B; F) = 0` for every `B ∈ S` and `n < d`, and let `W i ∈ S` for `i`
in a finite set `s`, with `⋃ W i ∪ U` dense in `V` for `F`. Classes `x i ∈ Hᵈ(W i, U ∩ W i; F)`
whose restrictions to the `W i ∩ W j` agree are the restrictions of exactly one class in
`Hᵈ(V, U; F)`. -/
theorem existsUnique_relFreeInter_gluing {C : Type u} [Category.{v} C]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {V : C ⥤ Type (max u v w)} (U : Subfunctor V)
    {F : C ⥤ AddCommGrpCat.{max u v w}} {d : ℕ} (S : Set (Subfunctor V)) (hS : InfClosed S)
    (hvanish : ∀ B ∈ S, ∀ n < d, Subsingleton (Ext.{t} (U.relFreeInter.obj B) F n))
    {ι : Type*} (s : Finset ι) (W : ι → Subfunctor V) (hW : ∀ i ∈ s, W i ∈ S)
    (hd : (s.sup W ⊔ U).IsDenseFor.{t} F) (x : ∀ i, Ext.{t} (U.relFreeInter.obj (W i)) F d)
    (hx : ∀ i ∈ s, ∀ j ∈ s,
      (Ext.mk₀ (U.relFreeInter.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i)
        (zero_add d) =
      (Ext.mk₀ (U.relFreeInter.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j)
        (zero_add d)) :
    ∃! y : Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) F d,
      ∀ i ∈ s, (Ext.mk₀ ((U.preimage (W i).ι).relativeFreeMap U (W i).ι le_rfl)).comp y
        (zero_add d) = x i := by
  have hα := IsDenseFor.isExtEquivFor_relativeFreeMap (U := U) (u := (s.sup W).ι)
    (fun c ↦ (injective_of_mono ((s.sup W).ι.app c)).injOn) (by rwa [range_ι])
  obtain ⟨y, hy, huniq⟩ := U.relFreeInter.existsUnique_gluing_of_isExtEquivFor
    U.isZero_relFreeInter_bot U.shortExact_relFreeInter_mayerVietoris S hS hvanish s W hW hα x hx
  refine ⟨y, fun i hi ↦ ?_, fun y' hy' ↦ huniq y' fun i hi ↦ ?_⟩
  · rw [← hy i hi, relFreeInter_map_comp_relativeFreeMap]
  · rw [relFreeInter_map_comp_relativeFreeMap]
    exact hy' i hi

end CategoryTheory.Subfunctor
