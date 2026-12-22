/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Diamonds of composition steps

If `B` gives a composition step to `A ⊔ B`, then `A ⊓ B` gives a composition step to `A`, by
Noether's second isomorphism theorem. In particular, if a subgroup `A` and a normal subgroup `B`
with simple quotient generate the group, then `A ⊓ B` gives a composition step to `A`, with factor
identified with `G ⧸ B` by `Subgroup.quotientSubgroupOfMulEquivOfSupEqTop`. Two distinct
composition steps to the same subgroup generate it, and therefore meet in a subgroup giving a
composition step to each.

The intersection step is used in the proof of Glauberman independence of the series.

## Main results

* `Subgroup.isCompositionStep_inf_of_isCompositionStep_sup`: the composition step from `A ⊓ B` to
  `A` when `B` gives a composition step to `A ⊔ B`.
* `Subgroup.isCompositionStep_inf_of_sup_eq_top`: the composition step from `A ⊓ B` to `A` when
  `A ⊔ B = ⊤`.
* `Subgroup.sup_eq_of_isCompositionStep_of_ne`: two distinct composition steps to the same
  subgroup generate it.
* `Subgroup.isCompositionStep_inf_of_ne`: the composition steps from the intersection of two
  distinct composition steps to the same subgroup to each of them.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canadian Journal of Mathematics 20 (1968), proof of Theorem 4(c), p. 1479.
-/

public section

open QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- If `B` gives a composition step to `A ⊔ B`, then `A ⊓ B` gives a composition step to `A`; the
factor `A / (A ⊓ B)` is isomorphic to `(A ⊔ B) / B` by Noether's second isomorphism theorem. -/
theorem isCompositionStep_inf_of_isCompositionStep_sup (A B : Subgroup G)
    (hB : B.IsCompositionStep (A ⊔ B)) : (A ⊓ B).IsCompositionStep A := by
  have hle : A ≤ normalizer B :=
    le_sup_left.trans ((normal_subgroupOf_iff_le_normalizer le_sup_right).1 hB.normal)
  have := hB.normal
  have := hB.isSimpleGroup_quotient
  have := normal_subgroupOf_of_le_normalizer hle
  have he : (A ⊓ B).subgroupOf A = B.subgroupOf A := inf_subgroupOf_left B A
  let hN : ((A ⊓ B).subgroupOf A).Normal := he ▸ inferInstance
  let e := (quotientMulEquivOfEq he).trans (quotientInfEquivProdNormalizerQuotient A B hle)
  have hsimple : IsSimpleGroup (A ⧸ (A ⊓ B).subgroupOf A) := e.isSimpleGroup
  exact (isCompositionStep_iff_isCoatom inf_le_left hN).2
    (TauCeti.NormalSubgroup.isCoatom_iff_isSimpleGroup.2 hsimple)

/-- If a subgroup `A` and a normal subgroup `B` with simple quotient generate `G`, then `A ⊓ B`
gives a composition step to `A`. -/
theorem isCompositionStep_inf_of_sup_eq_top (A B : Subgroup G) [B.Normal]
    [IsSimpleGroup (G ⧸ B)] (h : A ⊔ B = ⊤) : (A ⊓ B).IsCompositionStep A := by
  refine isCompositionStep_inf_of_isCompositionStep_sup A B (h ▸ ⟨?_, inferInstance, ?_⟩)
  · exact lt_top_iff_ne_top.2 (QuotientGroup.nontrivial_iff.1 inferInstance)
  · exact (quotientSubgroupOfMulEquivOfSupEqTop ⊤ B (top_sup_eq B)).isSimpleGroup

open TauCeti in
/-- Two distinct composition steps to the same subgroup `K` generate `K`. -/
theorem sup_eq_of_isCompositionStep_of_ne {U V K : Subgroup G} (hU : U.IsCompositionStep K)
    (hV : V.IsCompositionStep K) (hne : U ≠ V) : U ⊔ V = K := by
  have hU' := (isCompositionStep_iff_isCoatom hU.lt.le hU.normal).1 hU
  have hV' := (isCompositionStep_iff_isCoatom hV.lt.le hV.normal).1 hV
  have hsup : U.subgroupOf K ⊔ V.subgroupOf K = ⊤ := codisjoint_iff.mp <|
    (CompleteSublattice.codisjoint_iff (L := normalSubgroups K)).mp <|
      hU'.codisjoint_of_ne hV' fun e ↦ hne <| by
        simpa [inf_of_le_left hU.lt.le, inf_of_le_left hV.lt.le] using
          subgroupOf_inj.1 (congrArg Subtype.val e)
  exact le_antisymm (sup_le hU.lt.le hV.lt.le) <|
    subgroupOf_eq_top.1 (by rw [subgroupOf_sup hU.lt.le hV.lt.le, hsup])

/-- Two distinct composition steps to the same subgroup `K` meet in a subgroup giving a
composition step to each of them. -/
theorem isCompositionStep_inf_of_ne {U V K : Subgroup G} (hU : U.IsCompositionStep K)
    (hV : V.IsCompositionStep K) (hne : U ≠ V) :
    (U ⊓ V).IsCompositionStep U ∧ (U ⊓ V).IsCompositionStep V := by
  have hK := sup_eq_of_isCompositionStep_of_ne hU hV hne
  exact ⟨isCompositionStep_inf_of_isCompositionStep_sup U V (hK ▸ hV),
    inf_comm V U ▸ isCompositionStep_inf_of_isCompositionStep_sup V U (sup_comm U V ▸ hK ▸ hU)⟩

end Subgroup
