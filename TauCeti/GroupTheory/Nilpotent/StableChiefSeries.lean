/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.NormalSubgroup.StableChiefSeries

/-!
# Chief series of nilpotent groups with operators are central

Let a monoid `Γ` act by endomorphisms on a group `G`. A **central `Γ`-series** of `G` is a chain of
`Γ`-stable normal subgroups `1 = G₀ < G₁ < ⋯ < Gₙ = G` with each `Gᵢ₊₁ ⧸ Gᵢ` central in `G ⧸ Gᵢ`.
This file shows that when `G` is nilpotent, for instance a finite `p`-group, the maximal central
`Γ`-series are exactly the `Γ`-chief series `TauCeti.StableChiefSeries Γ G`, and that their factors
are abelian and have no `Γ`-stable subgroups other than the trivial ones. For `p`-groups the
factors moreover have exponent dividing `p`; see `TauCeti.GroupTheory.PGroup.StableChiefSeries`.

The key point is that a covering `x ⋖ y` in the lattice of `Γ`-stable normal subgroups of a
nilpotent group is central, `⁅y, ⊤⁆ ≤ x`: otherwise `x ⊔ ⁅y, ⊤⁆ = y`, which nilpotency forbids
(`TauCeti.le_of_le_commutator_sup`). Centrality makes every subgroup between `x` and `y` normal.

## Main results

* `TauCeti.StableNormalSubgroup.commutator_le_of_covBy`: a covering `x ⋖ y` of `Γ`-stable normal
  subgroups of a nilpotent group has central factor.
* `TauCeti.StableNormalSubgroup.covBy_iff`: in a nilpotent group, `x ⋖ y` exactly when `x < y`,
  the factor is central, and no `Γ`-stable subgroup lies strictly between `x` and `y`.
* `TauCeti.StableNormalSubgroup.isMulCommutative_factor_of_covBy`,
  `TauCeti.StableNormalSubgroup.eq_bot_or_eq_top_of_covBy`: the factor of a covering is
  abelian and has no `Γ`-stable subgroups other than `⊥` and `⊤`.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p` Galois
  representations over global fields*, Invent. Math. 228 (2022), Appendix A, before Lemma A.3.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti.StableNormalSubgroup

variable {Γ G : Type*} [Monoid Γ] [Group G] [MulDistribMulAction Γ G] [Group.IsNilpotent G]
  {x y : StableNormalSubgroup Γ G}

/-- **A covering of `Γ`-stable normal subgroups of a nilpotent group is central**: if `x ⋖ y`
among the `Γ`-stable normal subgroups of a nilpotent group `G`, then `⁅y, ⊤⁆ ≤ x`, so `y ⧸ x` is
central in `G ⧸ x`. -/
theorem commutator_le_of_covBy (h : x ⋖ y) :
    ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G) := by
  let c : StableNormalSubgroup Γ G := ⟨_, commutator_top_mem_stableNormalSubgroups y⟩ ⊔ x
  have hcy : c ≤ y := sup_le (Subtype.coe_le_coe.mp (commutator_le_left _ _)) h.le
  rcases h.eq_or_eq le_sup_right hcy with hc | hc
  · exact (le_sup_left : _ ≤ (c : Subgroup G)).trans (Subtype.coe_le_coe.mpr hc.le)
  · exact absurd
      (le_of_le_commutator_sup (N := (x : Subgroup G)) (Subtype.coe_le_coe.mpr hc.ge))
      (not_le_of_gt (Subtype.coe_lt_coe.mpr h.lt))

/-- In a nilpotent group, a `Γ`-stable subgroup between the two ends of a covering `x ⋖ y` of
`Γ`-stable normal subgroups is one of them. It need not be assumed normal: it contains `⁅y, ⊤⁆`. -/
theorem eq_or_eq_of_covBy (h : x ⋖ y) {H : Subgroup G}
    (hxH : (x : Subgroup G) ≤ H) (hHy : H ≤ y) (hH : ∀ γ : Γ, ∀ a ∈ H, γ • a ∈ H) :
    H = x ∨ H = y := by
  have hn : H.Normal := commutator_top_right_le_iff.mp
    ((commutator_mono_left hHy).trans ((commutator_le_of_covBy h).trans hxH))
  let K : StableNormalSubgroup Γ G := ⟨H, mem_stableNormalSubgroups.mpr ⟨hn, hH⟩⟩
  exact (h.eq_or_eq (c := K) (Subtype.coe_le_coe.mp hxH) (Subtype.coe_le_coe.mp hHy)).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

/-- **Coverings are the maximal central steps.** In a nilpotent group, a `Γ`-stable normal
subgroup `x` is covered by `y` among the `Γ`-stable normal subgroups exactly when `x < y`, the
factor `y ⧸ x` is central in `G ⧸ x`, and no `Γ`-stable subgroup lies strictly between `x` and
`y`. Hence the `Γ`-chief series from `⊥` to `⊤` are the maximal central `Γ`-series. -/
theorem covBy_iff :
    x ⋖ y ↔ x < y ∧ ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G) ∧
      ∀ H : Subgroup G, (x : Subgroup G) ≤ H → H ≤ y → (∀ γ : Γ, ∀ a ∈ H, γ • a ∈ H) →
        H = x ∨ H = y :=
  ⟨fun h ↦ ⟨h.lt, commutator_le_of_covBy h, fun _ ↦ eq_or_eq_of_covBy h⟩,
    fun ⟨hlt, _, hH⟩ ↦ covBy_iff_lt_and_eq_or_eq.mpr ⟨hlt, fun z hxz hzy ↦
      (hH z hxz hzy fun γ _ ↦ z.smul_mem γ).imp Subtype.ext Subtype.ext⟩⟩

/-- The factor of a covering of `Γ`-stable normal subgroups of a nilpotent group is abelian. -/
theorem isMulCommutative_factor_of_covBy (h : x ⋖ y) :
    IsMulCommutative (x.Factor y) :=
  ⟨⟨fun q r ↦ QuotientGroup.induction_on q fun a ↦ QuotientGroup.induction_on r fun b ↦
    (QuotientGroup.commute_mk_iff.mpr <| mem_subgroupOf.mpr <| by
      have hab := map_commutatorElement (y : Subgroup G).subtype a b
      rw [coe_subtype] at hab
      rw [hab]
      exact commutator_le_of_covBy h (commutator_mem_commutator a.property (mem_top b))).eq⟩⟩

/-- **The factor of a covering is `Γ`-simple.** In a nilpotent group, the factor `y ⧸ x` of a
covering `x ⋖ y` of `Γ`-stable normal subgroups has no `Γ`-stable subgroups other than `⊥` and
`⊤`. -/
theorem eq_bot_or_eq_top_of_covBy (h : x ⋖ y)
    {H : Subgroup (x.Factor y)} (hH : ∀ γ : Γ, ∀ q ∈ H, γ • q ∈ H) : H = ⊥ ∨ H = ⊤ := by
  -- Pull `H` back to a `Γ`-stable subgroup of `G` between `x` and `y`.
  let K : Subgroup G := (H.comap (QuotientGroup.mk' _)).map (y : Subgroup G).subtype
  have hxK : (x : Subgroup G) ≤ K := fun a ha ↦ by
    refine ⟨⟨a, Subtype.coe_le_coe.mpr h.le ha⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr ha)]
    exact H.one_mem
  have hK : ∀ γ : Γ, ∀ a ∈ K, γ • a ∈ K := by
    rintro γ _ ⟨b, hb, rfl⟩
    exact ⟨γ • b, hH γ _ hb, rfl⟩
  rcases eq_or_eq_of_covBy h hxK (map_subtype_le _) hK with hKx | hKy
  · refine Or.inl (eq_bot_iff.mpr fun q hq ↦ ?_)
    induction q using QuotientGroup.induction_on with | H b =>
    have hb : (b : G) ∈ K := ⟨b, hq, rfl⟩
    rw [hKx] at hb
    exact (mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr hb)))
  · refine Or.inr (eq_top_iff.mpr fun q _ ↦ ?_)
    induction q using QuotientGroup.induction_on with | H b =>
    have hb : (b : G) ∈ K := hKy.ge b.property
    obtain ⟨b', hb', hbb'⟩ := hb
    rwa [Subtype.ext hbb'] at hb'

end TauCeti.StableNormalSubgroup
