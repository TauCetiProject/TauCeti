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

Distinct maximal proper normal subgroups meet in a normal subgroup giving a composition
step to each. The quotient isomorphisms are induced by inclusion into the original group.

The intersection step is used in the proof of Glauberman independence of the series.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canadian Journal of Mathematics 20 (1968), proof of Theorem 4, p. 1478.
-/

public section

open QuotientGroup

namespace Subgroup

variable {G : Type*} [Group G]

private theorem map_quotientMk_eq_top (U V : Subgroup G) [V.Normal]
    (h : U ⊔ V = ⊤) : U.map (mk' V) = ⊤ := by
  have hc := codisjoint_map (mk'_surjective V) (codisjoint_iff.2 h)
  have hV : V.map (mk' V) = ⊥ := by
    apply le_antisymm ?_ bot_le
    rintro _ ⟨v, hv, rfl⟩
    exact mem_bot.2 ((QuotientGroup.eq_one_iff v).2 hv)
  rwa [hV, codisjoint_iff, sup_bot_eq] at hc

/-- Inclusion induces an isomorphism from the quotient of U by its intersection with V
to the quotient of G by V, when U and V generate G and V is normal. -/
noncomputable def quotientSubgroupOfEquivOfSupEqTop (U V : Subgroup G) [V.Normal]
    (h : U ⊔ V = ⊤) : U ⧸ V.subgroupOf U ≃* G ⧸ V :=
  (quotientSubgroupOfMulEquivMap V U).trans
    ((MulEquiv.subgroupCongr (map_quotientMk_eq_top U V h)).trans Subgroup.topEquiv)

/-- On quotient representatives the isomorphism is the original subgroup inclusion. -/
@[simp] theorem quotientSubgroupOfEquivOfSupEqTop_apply_mk (U V : Subgroup G) [V.Normal]
    (h : U ⊔ V = ⊤) (u : U) :
    quotientSubgroupOfEquivOfSupEqTop U V h (u : U ⧸ V.subgroupOf U) =
      QuotientGroup.mk' V u.val := by
  simp only [quotientSubgroupOfEquivOfSupEqTop, MulEquiv.trans_apply,
    Subgroup.topEquiv_apply, MulEquiv.subgroupCongr_apply,
    coe_quotientSubgroupOfMulEquivMap_mk, QuotientGroup.mk'_apply]

open TauCeti in
/-- Two distinct normal subgroups with simple quotients generate the whole group. -/
theorem sup_eq_top_of_ne_of_isSimpleGroup_quotient (U V : Subgroup G) [U.Normal] [V.Normal]
    [IsSimpleGroup (G ⧸ U)] [IsSimpleGroup (G ⧸ V)] (hne : U ≠ V) : U ⊔ V = ⊤ := by
  let U' : NormalSubgroup G := ⟨U, mem_normalSubgroups.2 inferInstance⟩
  let V' : NormalSubgroup G := ⟨V, mem_normalSubgroups.2 inferInstance⟩
  have hU : IsCoatom U' := NormalSubgroup.isCoatom_iff_isSimpleGroup.2 inferInstance
  have hV : IsCoatom V' := NormalSubgroup.isCoatom_iff_isSimpleGroup.2 inferInstance
  have hne' : U' ≠ V' := fun e ↦ hne (congrArg Subtype.val e)
  have hUV : ¬ V' ≤ U' := fun h ↦ hU.1 (hV.2 _ (lt_of_le_of_ne h hne'.symm))
  have he : U' ⊔ V' = ⊤ := hU.2 _ (lt_of_le_of_ne le_sup_left
    (fun e ↦ hUV (sup_eq_left.1 e.symm)))
  exact congrArg Subtype.val he

/-- The intersection of two distinct maximal proper normal subgroups gives a composition
step to each of them. -/
theorem isCompositionStep_inf_of_ne_of_isSimpleGroup_quotient
    (U V : Subgroup G) [U.Normal] [V.Normal] [IsSimpleGroup (G ⧸ U)]
    [IsSimpleGroup (G ⧸ V)] (hne : U ≠ V) :
    (U ⊓ V).IsCompositionStep U ∧ (U ⊓ V).IsCompositionStep V := by
  have h (A B : Subgroup G) [B.Normal] [IsSimpleGroup (G ⧸ B)]
      (hab : A ⊔ B = ⊤) : (A ⊓ B).IsCompositionStep A := by
    have he : (A ⊓ B).subgroupOf A = B.subgroupOf A := by
      ext x
      simp [Subgroup.mem_subgroupOf]
    let hN : ((A ⊓ B).subgroupOf A).Normal := he ▸ inferInstance
    let e := (quotientMulEquivOfEq he).trans (quotientSubgroupOfEquivOfSupEqTop A B hab)
    have hsimple : IsSimpleGroup (A ⧸ (A ⊓ B).subgroupOf A) := e.isSimpleGroup
    refine ⟨lt_of_le_of_ne inf_le_left fun hEq ↦ ?_, hN, hsimple⟩
    have hle : A ≤ B := inf_eq_left.mp hEq
    have htop : B = ⊤ := (sup_eq_right.2 hle).symm.trans hab
    have hqt : Subsingleton (G ⧸ B) := htop ▸ subsingleton_quotient_top
    exact (not_nontrivial_iff_subsingleton.2 hqt) inferInstance
  have hsup := sup_eq_top_of_ne_of_isSimpleGroup_quotient U V hne
  exact ⟨h U V hsup, inf_comm V U ▸ h V U (sup_comm U V ▸ hsup)⟩

end Subgroup
