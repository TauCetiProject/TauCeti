/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ZStar.Isolated
import TauCeti.GroupTheory.Abelianization.Exponent

/-!
# Minimal counterexamples to the Z* theorem

Glauberman's Z* theorem says that every isolated involution `t` of a finite group `G` lies in
`Z*(G) = TauCeti.zStar 2 G`. It is proved by induction on `|G|`: a counterexample of least order
is a group in which the theorem fails for `t` but holds for every isolated involution of every
proper subgroup and of every quotient by a nontrivial normal subgroup. This file records that
hypothesis as `TauCeti.IsMinimalZStarCounterexample t` and sets up the induction
(`TauCeti.IsIsolatedInvolution.mem_zStar_of_forall_not_isMinimalZStarCounterexample`): if no
finite group has a minimal counterexample, the Z* theorem holds.

It then proves the first reductions of the argument. In a minimal counterexample `t ∈ G`:

* `O(G) = 1`, that is, `G` has no nontrivial normal subgroup of odd order
  (`TauCeti.IsMinimalZStarCounterexample.piCore_eq_bot`), so `Z*(G) = Z(G)` and `t` is not
  central;
* the conjugates of `t` generate `G`
  (`TauCeti.IsMinimalZStarCounterexample.normalClosure_eq_top`), so `[G, G]` has index dividing
  two;
* `G` has no nontrivial normal `2`-subgroup
  (`TauCeti.IsMinimalZStarCounterexample.eq_bot_of_isPGroup`);
* `t ∈ Z*(H)` for every proper subgroup `H` containing `t`.

Together with `TauCeti.IsIsolatedInvolution.commute_of_mem` and
`TauCeti.IsIsolatedInvolution.isConj_iff_eq_of_mem`, these leave two cases for a Sylow
`2`-subgroup `S` containing `t`: either `t` is the only involution of `S`, or `S` contains an
involution `s ≠ t`, which commutes with `t` and is not conjugate to it.

## References

* G. Glauberman, *Central elements in core-free groups*, J. Algebra 4 (1966), 403–420.
* R. Waldecker, *Isolated Involutions in Finite Groups*, Mem. Amer. Math. Soc. 226 (2013),
  Hypothesis 4.1, Lemma 4.2 and Lemma 4.4.
-/

public section

open Subgroup

namespace TauCeti

universe u

variable {G : Type*} [Group G] {t : G}

/-- An element `t` of a group `G` is a **minimal counterexample to the Z* theorem** when it is an
isolated involution outside `Z*(G)`, while every isolated involution of a proper subgroup of `G`,
and of a quotient of `G` by a nontrivial normal subgroup, lies in the `Z*` of that group. A finite
counterexample of least order is one (see
`TauCeti.IsIsolatedInvolution.mem_zStar_of_forall_not_isMinimalZStarCounterexample`). -/
structure IsMinimalZStarCounterexample (t : G) : Prop where
  /-- The element is an isolated involution. -/
  isIsolatedInvolution : IsIsolatedInvolution t
  /-- The Z* theorem fails for the element. -/
  notMem_zStar : t ∉ zStar 2 G
  /-- The Z* theorem holds in every proper subgroup. -/
  mem_zStar_of_ne_top :
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ s : H, IsIsolatedInvolution s → s ∈ zStar 2 H
  /-- The Z* theorem holds in every quotient by a nontrivial normal subgroup. -/
  mem_zStar_quotient_of_ne_bot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    ∀ s : G ⧸ N, IsIsolatedInvolution s → s ∈ zStar 2 (G ⧸ N)

/-- **Order induction for the Z* theorem.** If no finite group in the universe `u` has a minimal
counterexample to the Z* theorem, then every isolated involution of a finite group in that
universe lies in `Z*`. -/
theorem IsIsolatedInvolution.mem_zStar_of_forall_not_isMinimalZStarCounterexample
    (hmin : ∀ (K : Type u) [Group K] [Finite K] (s : K), ¬ IsMinimalZStarCounterexample s)
    {G : Type u} [Group G] [Finite G] {t : G} (h : IsIsolatedInvolution t) :
    t ∈ zStar 2 G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_contra ht
    refine hmin G t ⟨h, ht, fun K hK s hs ↦ ih _ ?_ hs rfl, fun N _ hN s hs ↦ ih _ ?_ hs rfl⟩
    · rw [← hn, ← card_top (G := G)]
      exact card_lt_of_lt (lt_top_iff_ne_top.mpr hK)
    · rw [← hn, card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot N).mpr hN)

namespace IsMinimalZStarCounterexample

variable (hm : IsMinimalZStarCounterexample t)
include hm

/-- A minimal counterexample is not central. -/
theorem notMem_center : t ∉ center G := fun hc ↦ hm.notMem_zStar (center_le_zStar hc)

/-- A minimal counterexample lies in the `Z*` of every proper subgroup containing it. -/
theorem mem_zStar_subgroup {H : Subgroup G} (hH : H ≠ ⊤) (ht : t ∈ H) :
    (⟨t, ht⟩ : H) ∈ zStar 2 H :=
  hm.mem_zStar_of_ne_top H hH _ (hm.isIsolatedInvolution.of_map H.subtype_injective)

variable [Finite G]

/-- A group with a minimal counterexample has no nontrivial normal subgroup of odd order:
`O(G) = 1`. -/
theorem piCore_eq_bot : piCore {2}ᶜ G = ⊥ := by
  by_contra hne
  have h2 := not_dvd_card_piCore_compl_singleton (G := G) Nat.prime_two
  refine hm.notMem_zStar ((mk_mem_zStar_quotient_iff Nat.prime_two h2).mp ?_)
  exact hm.mem_zStar_quotient_of_ne_bot _ hne _ ((isIsolatedInvolution_quotient_iff
    (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)) hm.isIsolatedInvolution.orderOf_eq).mpr
    hm.isIsolatedInvolution)

/-- In a group with a minimal counterexample, `Z*(G)` is the centre. -/
theorem zStar_eq_center : zStar 2 G = center G :=
  zStar_eq_center_of_piCore_eq_bot hm.piCore_eq_bot

/-- A minimal counterexample generates the group as a normal subgroup: `⟨t^G⟩ = G`. -/
theorem normalClosure_eq_top : normalClosure {t} = ⊤ := by
  by_contra hne
  have ht : t ∈ normalClosure {t} := subset_normalClosure rfl
  exact hm.notMem_zStar ((hm.isIsolatedInvolution.mem_zStar_subgroup_iff ht).mp
    (hm.mem_zStar_subgroup hne ht))

/-- In a group with a minimal counterexample, the commutator subgroup has index one or two. -/
theorem index_commutator_dvd_two : (commutator G).index ∣ 2 :=
  hm.isIsolatedInvolution.orderOf_eq ▸ index_commutator_dvd_orderOf hm.normalClosure_eq_top

/-- A group with a minimal counterexample has no nontrivial normal `2`-subgroup. -/
theorem eq_bot_of_isPGroup {N : Subgroup G} [N.Normal] (hN : IsPGroup 2 N) : N = ⊥ := by
  have h := hm.isIsolatedInvolution
  -- `t` centralizes `N`, hence so does every conjugate of `t`, and these generate `G`.
  have hct : t ∈ centralizer (N : Set G) := fun n hn ↦
    (mem_centralizer_singleton_iff.mp (h.le_centralizer hN (by simp [normalizer_eq_top]) hn)).eq
  have hcen : N ≤ center G := by
    have hle : normalClosure {t} ≤ centralizer (N : Set G) :=
      normalClosure_le_normal (Set.singleton_subset_iff.mpr hct)
    rwa [hm.normalClosure_eq_top, top_le_iff, centralizer_eq_top_iff_subset] at hle
  -- By minimality the image of `t` lies in `Z*(G ⧸ N)`, which is the centre of `G ⧸ N`, since
  -- quotienting by the central `2`-subgroup `N` keeps the `2'`-core trivial.
  by_contra hne
  have htN : (t : G ⧸ N) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    exact fun htN ↦ hm.notMem_center (hcen htN)
  have hz := hm.mem_zStar_quotient_of_ne_bot N hne _
    (h.map (QuotientGroup.mk'_surjective N) htN)
  have hcore : piCore {2}ᶜ (G ⧸ N) = ⊥ := by
    rw [← map_piCore_compl_singleton_of_ker_le_center _ (QuotientGroup.mk'_surjective N)
      (by rwa [QuotientGroup.ker_mk']) (by rwa [QuotientGroup.ker_mk']), hm.piCore_eq_bot,
      Subgroup.map_bot]
  rw [zStar_eq_center_of_piCore_eq_bot hcore] at hz
  -- So each conjugate of `t` is `t` times an element of the central subgroup `N`, hence
  -- commutes with `t`, and isolation makes `t` central.
  refine hm.notMem_center (mem_center_iff.mpr fun g ↦ ?_)
  have hn : t⁻¹ * (g * t * g⁻¹) ∈ N := by
    have hgt : (g : G ⧸ N) * t = t * g := by
      simpa only [QuotientGroup.mk'_apply] using mem_center_iff.mp hz g
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgt,
      mul_inv_cancel_right]
  have hc : Commute (g * t * g⁻¹) t := by
    rw [← mul_inv_cancel_left t (g * t * g⁻¹)]
    exact (Commute.refl t).mul_left (mem_center_iff.mp (hcen hn) t).symm
  have he := h.eq_of_commute (isConj_iff.mpr ⟨g, rfl⟩) hc
  rwa [mul_inv_eq_iff_eq_mul] at he

end IsMinimalZStarCounterexample

end TauCeti
