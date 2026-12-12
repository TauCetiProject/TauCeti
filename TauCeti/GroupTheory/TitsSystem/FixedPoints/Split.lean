/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.FixedPoints.TitsSystem
public import TauCeti.GroupTheory.TitsSystem.Split

/-!
# The split Tits system on the fixed points of an endomorphism

Let `(B, N, U)` be a split Tits system in a group `G`, so that `B = U ⋊ (B ∩ N)`, and let `F` be
an endomorphism of `G` mapping each of `B`, `N` and `U` into itself. Because the factorization of
an element of `B` as a product of an element of `U` and an element of `B ∩ N` is unique, both
factors of a fixed point of `B` are fixed:

```text
B^F = U^F ⋊ (B^F ∩ N^F).
```

Hence the Tits system `(B^F, N^F)` of `TauCeti.TitsSystem.fixedPoints` on the fixed points `G^F`,
which exists under the hypotheses of that definition, is split by `U^F`. Those hypotheses are
expected to hold for a Steinberg endomorphism of a reductive group, where `G^F` is a finite group
of Lie type, but this file does not prove them. They are proved in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.TitsSystem.FixedPoints` for the endomorphisms of the
extended elementary subgroup of a Chevalley datum induced by endomorphisms of the field, and not
yet for twisted Steinberg endomorphisms.

The split Tits system on `G^F` is an input of the simplicity criterion
`TauCeti.SplitTitsSystem.isSimpleGroup_derivedCentralQuotient`. The criterion needs, besides the
split Tits system, that the Weyl group of `G^F` be irreducible, that `U^F` be nontrivial and meet
the intersection `Z` of the conjugates of `B^F` in `G^F` trivially, that the normal closure of
`U^F` be the derived subgroup of `G^F`, and that this derived subgroup be perfect. Of these, this
file treats only `Z ∩ U^F = 1`: it holds as soon as some fixed element `n` satisfies
`U ∩ n B n⁻¹ = 1`, as a representative of the longest Weyl element does.

## Main declarations

* `TauCeti.SplitTitsSystem.exists_mul_eq_of_mem_subgroupB_inf_fixedSubgroup`: a fixed point of `B`
  is a product of fixed points of `U` and of `B ∩ N`.
* `TauCeti.SplitTitsSystem.fixedPoints`: the split Tits system `(B^F, N^F, U^F)` on the fixed
  points.
* `TauCeti.SplitTitsSystem.normalCore_fixedPoints_subgroupB_inf_subgroupU_eq_bot`: the subgroup
  `U^F` meets the intersection of the conjugates of `B^F` trivially.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11, Theorem 33.
* R. W. Carter, *Simple Groups of Lie Type*, §§13.5--13.6.
-/

public section

open scoped Pointwise
open DoubleCoset

namespace TauCeti.SplitTitsSystem

variable {G : Type*} [Group G] (S : SplitTitsSystem G) (F : G →* G)
  (hB : ∀ b ∈ S.subgroupB, F b ∈ S.subgroupB) (hN : ∀ n ∈ S.subgroupN, F n ∈ S.subgroupN)
  (hU : ∀ u ∈ S.subgroupU, F u ∈ S.subgroupU)

include hB hN hU in
/-- A fixed point of `B` is the product of a fixed point of `U` and a fixed point of `B ∩ N`, for
an endomorphism mapping each of `B`, `N` and `U` into itself. -/
theorem exists_mul_eq_of_mem_subgroupB_inf_fixedSubgroup {b : G}
    (hb : b ∈ S.subgroupB ⊓ fixedSubgroup F) :
    ∃ u ∈ S.subgroupU ⊓ fixedSubgroup F, ∃ t ∈ S.subgroupB ⊓ S.subgroupN ⊓ fixedSubgroup F,
      u * t = b := by
  have hmem : b ∈ (S.subgroupU : Set G) * ((S.subgroupB ⊓ S.subgroupN : Subgroup G) : Set G) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (inf_le_left.trans S.subgroupB_le_normalizer), S.subgroupU_sup_eq]
    exact hb.1
  obtain ⟨u, (hu : u ∈ S.subgroupU), t, (ht : t ∈ S.subgroupB ⊓ S.subgroupN), rfl⟩ := hmem
  -- The two factorizations `F u * F t = u * t` agree because `U ∩ (B ∩ N) = 1`.
  have hfix : F u * F t = u * t := (map_mul F u t).symm.trans (mem_fixedSubgroup.mp hb.2)
  have hFt : F t ∈ S.subgroupB ⊓ S.subgroupN := ⟨hB t ht.1, hN t ht.2⟩
  have hmem : u⁻¹ * F u ∈ S.subgroupU ⊓ (S.subgroupB ⊓ S.subgroupN) := by
    refine Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hu) (hU u hu), ?_⟩
    rw [show u⁻¹ * F u = t * (F t)⁻¹ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hfix]; group]
    exact mul_mem ht (inv_mem hFt)
  rw [S.subgroupU_inf_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  have hu' : F u = u := hmem.symm
  exact ⟨u, ⟨hu, hu'⟩, t, ⟨ht, mul_left_cancel (hu' ▸ hfix)⟩, rfl⟩

variable (R : Set S.WeylGroup)
  (hcell : ∀ w ∈ fixedSubgroup (S.weylMap S.toTitsSystem F hB hN), ∃ n : S.subgroupN,
    QuotientGroup.mk n = w ∧ F n = n ∧ S.bruhatCell w ∩ (fixedSubgroup F : Set G) ⊆
      doubleCoset (n : G) (S.subgroupB ⊓ fixedSubgroup F : Subgroup G)
        (S.subgroupB ⊓ fixedSubgroup F : Subgroup G))
  (hR : Subgroup.closure R = fixedSubgroup (S.weylMap S.toTitsSystem F hB hN))
  (hpar : ∀ r ∈ R, ∃ J : Set S.simple, r ∈ Subgroup.closure (Subtype.val '' J) ∧
    ∀ v ∈ Subgroup.closure (Subtype.val '' J), S.weylMap S.toTitsSystem F hB hN v = v →
      v = 1 ∨ v = r)
  (hconj : ∀ r ∈ R, ∃ n : S.subgroupN, QuotientGroup.mk n = r ∧ F n = n ∧
    ∃ b ∈ S.subgroupB ⊓ fixedSubgroup F, (n : G) * b * (n : G)⁻¹ ∉ S.subgroupB)

/-- **The split Tits system on the fixed points of an endomorphism.** Let `F` be an endomorphism
of a group with a split Tits system `(B, N, U)` mapping each of `B`, `N` and `U` into itself.
Under the hypotheses of `TauCeti.TitsSystem.fixedPoints`, the fixed points of `B`, `N` and `U`
form a split Tits system on the fixed points of `F`. -/
noncomputable def fixedPoints : SplitTitsSystem (fixedSubgroup F) where
  toTitsSystem := S.toTitsSystem.fixedPoints F hB hN R hcell hR hpar hconj
  subgroupU := S.subgroupU.subgroupOf (fixedSubgroup F)
  subgroupU_le_subgroupB := by
    rw [TitsSystem.fixedPoints_subgroupB]
    exact Subgroup.comap_mono S.subgroupU_le_subgroupB
  normal_subgroupU_subgroupOf := by
    rw [TitsSystem.fixedPoints_subgroupB,
      Subgroup.normal_subgroupOf_iff_le_normalizer
        (Subgroup.subgroupOf_mono _ S.subgroupU_le_subgroupB)]
    exact (Subgroup.comap_mono S.subgroupB_le_normalizer).trans (Subgroup.le_normalizer_comap _)
  isSolvable_subgroupU :=
    Group.isSolvable_of_isSolvable_injective
      ((fixedSubgroup F).subtype.subgroupComap_injective _ (Subgroup.subtype_injective _))
  subgroupU_sup_eq := by
    rw [TitsSystem.fixedPoints_subgroupB, TitsSystem.fixedPoints_subgroupN]
    refine le_antisymm (sup_le (Subgroup.comap_mono S.subgroupU_le_subgroupB) inf_le_left)
      fun b hb ↦ ?_
    obtain ⟨u, hu, t, ht, hut⟩ :=
      S.exists_mul_eq_of_mem_subgroupB_inf_fixedSubgroup F hB hN hU ⟨hb, b.property⟩
    have hb' : (⟨u, hu.2⟩ * ⟨t, ht.2⟩ : fixedSubgroup F) = b := Subtype.ext hut
    rw [← hb']
    exact Subgroup.mul_mem_sup hu.1 ⟨ht.1.1, ht.1.2⟩
  subgroupU_inf_eq_bot := by
    rw [TitsSystem.fixedPoints_subgroupB, TitsSystem.fixedPoints_subgroupN]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hmem : (x : G) ∈ S.subgroupU ⊓ (S.subgroupB ⊓ S.subgroupN) :=
      ⟨hx.1, hx.2.1, hx.2.2⟩
    rw [S.subgroupU_inf_eq_bot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

/-- The underlying Tits system of the split Tits system on the fixed points is the Tits system on
the fixed points. -/
@[simp]
theorem fixedPoints_toTitsSystem :
    (S.fixedPoints F hB hN hU R hcell hR hpar hconj).toTitsSystem =
      S.toTitsSystem.fixedPoints F hB hN R hcell hR hpar hconj :=
  (rfl)

/-- The subgroup `U` of the split Tits system on the fixed points consists of the fixed points of
`U`. -/
@[simp]
theorem fixedPoints_subgroupU :
    (S.fixedPoints F hB hN hU R hcell hR hpar hconj).subgroupU =
      S.subgroupU.subgroupOf (fixedSubgroup F) :=
  (rfl)

/-- If some fixed element `n` satisfies `U ∩ n B n⁻¹ = 1`, then the fixed points of `U` meet the
intersection of the conjugates of the fixed points of `B`, in the group of fixed points,
trivially. -/
theorem normalCore_fixedPoints_subgroupB_inf_subgroupU_eq_bot {n : G} (hn : F n = n)
    (hdisj : Disjoint S.subgroupU (S.subgroupB.map (MulAut.conj n).toMonoidHom)) :
    (S.fixedPoints F hB hN hU R hcell hR hpar hconj).subgroupB.normalCore ⊓
      (S.fixedPoints F hB hN hU R hcell hR hpar hconj).subgroupU = ⊥ := by
  rw [fixedPoints_subgroupU]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  -- Conjugating by the fixed point `n⁻¹` shows `x ∈ n B n⁻¹`.
  have hconj' : (n⁻¹ * x * n⁻¹⁻¹ : G) ∈ S.subgroupB := by
    have h := hx.1 (⟨n, hn⟩ : fixedSubgroup F)⁻¹
    rwa [fixedPoints_toTitsSystem, TitsSystem.fixedPoints_subgroupB] at h
  have hmem : (x : G) ∈ S.subgroupB.map (MulAut.conj n).toMonoidHom :=
    ⟨_, hconj', by simp [mul_assoc]⟩
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hdisj hx.2 hmem))

end TauCeti.SplitTitsSystem
