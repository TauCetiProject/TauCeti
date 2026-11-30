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

If a subgroup `A` and a normal subgroup `B` with simple quotient generate the group, then
`A ⊓ B` gives a composition step to `A`, with factor identified with `G ⧸ B` by
`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop`. Distinct maximal proper normal subgroups therefore
meet in a normal subgroup giving a composition step to each.

The intersection step is used in the proof of Glauberman independence of the series.

## Main results

* `Subgroup.isCompositionStep_inf_of_sup_eq_top`: the composition step from `A ⊓ B` to `A`.
* `Subgroup.isCompositionStep_inf_of_isSimpleGroup_quotient_of_ne`: the composition steps from
  the intersection of two distinct maximal proper normal subgroups to each of them.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canadian Journal of Mathematics 20 (1968), proof of Theorem 4(c), p. 1479.
-/

public section

open QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

/-- If a subgroup `A` and a normal subgroup `B` with simple quotient generate `G`, then `A ⊓ B`
gives a composition step to `A`. -/
theorem isCompositionStep_inf_of_sup_eq_top (A B : Subgroup G) [B.Normal]
    [IsSimpleGroup (G ⧸ B)] (h : A ⊔ B = ⊤) : (A ⊓ B).IsCompositionStep A := by
  have he : (A ⊓ B).subgroupOf A = B.subgroupOf A := Subgroup.inf_subgroupOf_left B A
  let hN : ((A ⊓ B).subgroupOf A).Normal := he ▸ inferInstance
  let e := (quotientMulEquivOfEq he).trans (quotientSubgroupOfMulEquivOfSupEqTop A B h)
  have hsimple : IsSimpleGroup (A ⧸ (A ⊓ B).subgroupOf A) := e.isSimpleGroup
  exact (isCompositionStep_iff_isCoatom inf_le_left hN).2
    (TauCeti.NormalSubgroup.isCoatom_iff_isSimpleGroup.2 hsimple)

open TauCeti in
/-- The intersection of two distinct maximal proper normal subgroups gives a composition
step to each of them. -/
theorem isCompositionStep_inf_of_isSimpleGroup_quotient_of_ne
    (U V : Subgroup G) [U.Normal] [V.Normal] [IsSimpleGroup (G ⧸ U)]
    [IsSimpleGroup (G ⧸ V)] (hne : U ≠ V) :
    (U ⊓ V).IsCompositionStep U ∧ (U ⊓ V).IsCompositionStep V := by
  let U' : NormalSubgroup G := ⟨U, mem_normalSubgroups.2 inferInstance⟩
  let V' : NormalSubgroup G := ⟨V, mem_normalSubgroups.2 inferInstance⟩
  have hU : IsCoatom U' := NormalSubgroup.isCoatom_iff_isSimpleGroup.2 inferInstance
  have hV : IsCoatom V' := NormalSubgroup.isCoatom_iff_isSimpleGroup.2 inferInstance
  have hsup : U ⊔ V = ⊤ := codisjoint_iff.mp <|
    (CompleteSublattice.codisjoint_iff (L := normalSubgroups G)).mp
      (hU.codisjoint_of_ne hV fun e ↦ hne (congrArg Subtype.val e))
  exact ⟨isCompositionStep_inf_of_sup_eq_top U V hsup,
    inf_comm V U ▸ isCompositionStep_inf_of_sup_eq_top V U (sup_comm U V ▸ hsup)⟩

end Subgroup
