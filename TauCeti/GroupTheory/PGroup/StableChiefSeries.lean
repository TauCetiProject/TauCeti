/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.GroupTheory.Commutator
public import TauCeti.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.NormalSubgroup.StableChiefSeries

/-!
# Central factors of chief series of `p`-groups with operators

Let a monoid `Γ` act by endomorphisms on a group `G`. A **central `Γ`-series** of `G` is a chain of
`Γ`-stable normal subgroups `1 = G₀ < G₁ < ⋯ < Gₙ = G` with each `Gᵢ₊₁ ⧸ Gᵢ` central in `G ⧸ Gᵢ`.
This file shows that when `G` is nilpotent, for instance a finite `p`-group, the maximal central
`Γ`-series are exactly the `Γ`-chief series `TauCeti.StableChiefSeries Γ G`, and that when `G` is
moreover a `p`-group their factors are elementary abelian. Hence every factor of a maximal central
`Γ`-series of a finite `p`-group is a nonzero `𝔽_p`-vector space on which `Γ` acts with no stable
subspace other than `0` and the whole space, that is, a simple `𝔽_p[Γ]`-module; by the
Jordan–Hölder theorem `TauCeti.StableChiefSeries.exists_equiv_factorIso` the multiset of these
modules does not depend on the series. The results here are stated for the factor groups and their
`Γ`-actions; the `𝔽_p`-module structure is not constructed.

The key point is that a covering `x ⋖ y` in the lattice of `Γ`-stable normal subgroups of a
nilpotent group is central, `⁅y, ⊤⁆ ≤ x`: otherwise `x ⊔ ⁅y, ⊤⁆ = y`, which nilpotency forbids
(`TauCeti.le_of_le_commutator_sup`). Centrality makes every subgroup between `x` and `y` normal,
and makes the elements of `y` whose `p`-th power lies in `x` a `Γ`-stable normal subgroup
strictly above `x`, hence equal to `y`.

## Main results

* `TauCeti.StableNormalSubgroup.commutator_le_of_covBy`: a covering `x ⋖ y` of `Γ`-stable normal
  subgroups of a nilpotent group has central factor.
* `TauCeti.StableNormalSubgroup.covBy_iff`: in a nilpotent group, `x ⋖ y` exactly when `x < y`,
  the factor is central, and no `Γ`-stable subgroup lies strictly between `x` and `y`.
* `TauCeti.StableNormalSubgroup.pow_mem_of_covBy`: for a nilpotent `p`-group, the factor of a
  covering has exponent dividing `p`.
* `TauCeti.StableNormalSubgroup.isMulCommutative_factor_of_covBy`,
  `TauCeti.StableNormalSubgroup.pow_eq_one_of_covBy`,
  `TauCeti.StableNormalSubgroup.eq_bot_or_eq_top_of_covBy`: the factor of a covering is
  abelian, of exponent dividing `p`, and has no `Γ`-stable subgroups other than `⊥` and `⊤`.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p` Galois
  representations over global fields*, Invent. Math. 228 (2022), Appendix A, before Lemma A.3.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti.StableNormalSubgroup

variable {Γ G : Type*} [Monoid Γ] [Group G] [MulDistribMulAction Γ G]
  {x y : StableNormalSubgroup Γ G}

/-- **A covering of `Γ`-stable normal subgroups of a nilpotent group is central**: if `x ⋖ y`
among the `Γ`-stable normal subgroups of a nilpotent group `G`, then `⁅y, ⊤⁆ ≤ x`, so `y ⧸ x` is
central in `G ⧸ x`. -/
theorem commutator_le_of_covBy [Group.IsNilpotent G] (h : x ⋖ y) :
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
theorem eq_or_eq_of_covBy [Group.IsNilpotent G] (h : x ⋖ y) {H : Subgroup G}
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
theorem covBy_iff [Group.IsNilpotent G] :
    x ⋖ y ↔ x < y ∧ ⁅(y : Subgroup G), ⊤⁆ ≤ (x : Subgroup G) ∧
      ∀ H : Subgroup G, (x : Subgroup G) ≤ H → H ≤ y → (∀ γ : Γ, ∀ a ∈ H, γ • a ∈ H) →
        H = x ∨ H = y :=
  ⟨fun h ↦ ⟨h.lt, commutator_le_of_covBy h, fun _ ↦ eq_or_eq_of_covBy h⟩,
    fun ⟨hlt, _, hH⟩ ↦ covBy_iff_lt_and_eq_or_eq.mpr ⟨hlt, fun z hxz hzy ↦
      (hH z hxz hzy fun γ _ ↦ z.smul_mem γ).imp Subtype.ext Subtype.ext⟩⟩

/-- **The factors of a `Γ`-chief series of a nilpotent `p`-group have exponent dividing `p`.** If
`x ⋖ y` among the `Γ`-stable normal subgroups, then `a ^ p ∈ x` for every `a ∈ y`. -/
theorem pow_mem_of_covBy {p : ℕ} (hG : IsPGroup p G) [Group.IsNilpotent G] (h : x ⋖ y) {a : G}
    (ha : a ∈ (y : Subgroup G)) : a ^ p ∈ (x : Subgroup G) := by
  have hc : ∀ b ∈ (y : Subgroup G), ∀ g : G, ⁅b, g⁆ ∈ (x : Subgroup G) := fun b hb g ↦
    commutator_le_of_covBy h (commutator_mem_commutator hb (mem_top g))
  -- The elements of `y` whose `p`-th power lies in `x` form a `Γ`-stable normal subgroup, because
  -- `y ⧸ x` is central in `G ⧸ x`.
  let K : Subgroup G :=
    { carrier := {b | b ∈ (y : Subgroup G) ∧ b ^ p ∈ (x : Subgroup G)}
      mul_mem' := fun {b c} hb hc' ↦ ⟨mul_mem hb.1 hc'.1, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
          (QuotientGroup.commute_mk_iff.mpr (hc b hb.1 c)).mul_pow, ← QuotientGroup.mk_pow,
          ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr hb.2,
          (QuotientGroup.eq_one_iff _).mpr hc'.2, one_mul]⟩
      one_mem' := ⟨one_mem _, by simp⟩
      inv_mem' := fun {b} hb ↦ ⟨inv_mem hb.1, by simpa [inv_pow] using inv_mem hb.2⟩ }
  have hK : K ∈ stableNormalSubgroups Γ G := mem_stableNormalSubgroups.mpr
    ⟨⟨fun b hb g ↦ ⟨(inferInstance : (y : Subgroup G).Normal).conj_mem b hb.1 g, by
      simpa [conj_pow] using (inferInstance : (x : Subgroup G).Normal).conj_mem _ hb.2 g⟩⟩,
      fun γ b hb ↦ ⟨y.smul_mem γ hb.1, by simpa [smul_pow'] using x.smul_mem γ hb.2⟩⟩
  have hxK : x ≤ ⟨K, hK⟩ := fun b hb ↦ ⟨Subtype.coe_le_coe.mpr h.le hb, pow_mem hb p⟩
  -- Some `b ∈ y` lies outside `x` but has `b ^ p ∈ x`: take a suitable `p`-power of any
  -- element of `y` outside `x`.
  have hxK' : x ≠ ⟨K, hK⟩ := by
    obtain ⟨b, hby, hbx⟩ := exists_mem_notMem_of_lt (Subtype.coe_lt_coe.mpr h.lt)
    obtain ⟨k, hk⟩ := hG b
    have hex : ∃ n, b ^ p ^ n ∈ (x : Subgroup G) := ⟨k, hk ▸ one_mem _⟩
    classical
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero fun h0 : Nat.find hex = 0 ↦
      hbx (by simpa [h0] using Nat.find_spec hex)
    refine fun he ↦ Nat.find_min hex (by omega : m < Nat.find hex) ?_
    have hmem : b ^ p ^ m ∈ K := ⟨pow_mem hby _, by
      rw [← pow_mul, ← pow_succ, ← hm]
      exact Nat.find_spec hex⟩
    exact (congrArg Subtype.val he).symm ▸ hmem
  rcases h.eq_or_eq hxK (Subtype.coe_le_coe.mp fun b hb ↦ hb.1) with hKx | hKy
  · exact absurd hKx.symm hxK'
  · exact ((congrArg Subtype.val hKy).ge ha : a ∈ K).2

/-- The factor of a covering of `Γ`-stable normal subgroups of a nilpotent group is abelian. -/
theorem isMulCommutative_factor_of_covBy [Group.IsNilpotent G] (h : x ⋖ y) :
    IsMulCommutative (x.Factor y) :=
  ⟨⟨fun q r ↦ QuotientGroup.induction_on q fun a ↦ QuotientGroup.induction_on r fun b ↦
    (QuotientGroup.commute_mk_iff.mpr <| mem_subgroupOf.mpr <| by
      have hab := map_commutatorElement (y : Subgroup G).subtype a b
      rw [coe_subtype] at hab
      rw [hab]
      exact commutator_le_of_covBy h (commutator_mem_commutator a.property (mem_top b))).eq⟩⟩

/-- The factor of a covering of `Γ`-stable normal subgroups of a nilpotent `p`-group has exponent
dividing `p`. -/
theorem pow_eq_one_of_covBy {p : ℕ} (hG : IsPGroup p G) [Group.IsNilpotent G] (h : x ⋖ y)
    (q : x.Factor y) : q ^ p = 1 :=
  QuotientGroup.induction_on q fun a ↦ by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_pow]
    exact pow_mem_of_covBy hG h a.property

/-- **The factor of a covering is `Γ`-simple.** In a nilpotent group, the factor `y ⧸ x` of a
covering `x ⋖ y` of `Γ`-stable normal subgroups has no `Γ`-stable subgroups other than `⊥` and
`⊤`. -/
theorem eq_bot_or_eq_top_of_covBy [Group.IsNilpotent G] (h : x ⋖ y)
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
