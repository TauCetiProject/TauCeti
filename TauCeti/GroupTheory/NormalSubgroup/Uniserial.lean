/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.NormalSubgroup.Lattice

/-!
# Groups whose normal subgroups form a chain of length three

Let `Z ≤ Q` be subgroups of a group `G`, with `Q` normal. This file gives a criterion for
`⊥`, `Z`, `Q` and `⊤` to be the only normal subgroups of `G`. The hypotheses are:

* every nontrivial normal subgroup of `G` contained in `Q` contains `Z`;
* `Q / Z` is a chief factor of `G`: a normal subgroup of `G` between `Z` and `Q` is `Z` or `Q`;
* the quotient `G ⧸ Q` is simple;
* `G ⧸ Q` acts faithfully on `Q / Z`: an element `g` of `G` with `⁅g, q⁆ ∈ Z` for every `q ∈ Q`
  lies in `Q`.

The first two give the normal subgroups of `G` inside `Q`
(`Subgroup.Normal.eq_bot_or_eq_or_eq_of_le`). For an arbitrary normal subgroup `N`, either
`Q ≤ N`, and then `N` is `Q` or `⊤` because `G ⧸ Q` is simple, or `N ⊓ Q ≤ Z`; in the second case
`⁅N, Q⁆ ≤ N ⊓ Q ≤ Z`, so `N ≤ Q` by faithfulness
(`Subgroup.Normal.eq_bot_or_eq_or_eq_or_eq_top`).

The standard example is a group `G` with a normal extraspecial `p`-subgroup `Q` with centre `Z`,
such that `G ⧸ Q` is simple and acts faithfully and irreducibly on the vector space `Q / Z` over
the field with `p` elements. A nontrivial normal subgroup of the `p`-group `Q` meets its centre,
which has order `p`, and so contains it; and the normal subgroups of `G` between `Z` and `Q` are
the invariant subspaces of `Q / Z`. The smallest case is `SL(2, 3)`, with `Q` the quaternion group
and `Z = {1, -1}`, whose normal subgroups are `1`, `Z`, `Q` and `SL(2, 3)`. Another is the
centralizer `2^{1+24}.Co₁` of a `2B` involution of the Monster, where `Q / Z` is the Leech lattice
modulo two.

Faithfulness cannot be dropped: in the cyclic group of order 12, with `Z` and `Q` the subgroups of
orders 2 and 4, every other hypothesis holds, and there are six normal subgroups.

## Main results

* `Subgroup.Normal.eq_bot_or_eq_or_eq_of_le`: the normal subgroups of `G` contained in `Q`.
* `Subgroup.Normal.eq_bot_or_eq_or_eq_or_eq_top`: the normal subgroups of `G`.

## References

* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  Lemma 5.5.
* S. Carnahan, *Why do the symmetries of the monster vertex algebra form a finite simple group?*,
  arXiv:2206.15391, Lemma 4.5.
-/

public section

open TauCeti

open scoped commutatorElement

namespace Subgroup

variable {G : Type*} [Group G] {Z Q N : Subgroup G}

/-- **Normal subgroups below a chief factor.** Suppose that every nontrivial normal subgroup of
`G` contained in `Q` contains `Z`, and that no normal subgroup of `G` lies strictly between `Z`
and `Q`. Then a normal subgroup of `G` contained in `Q` is `⊥`, `Z` or `Q`. -/
theorem Normal.eq_bot_or_eq_or_eq_of_le (hN : N.Normal) (hNQ : N ≤ Q)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ Q → K ≠ ⊥ → Z ≤ K)
    (hchief : ∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ Q → K = Z ∨ K = Q) :
    N = ⊥ ∨ N = Z ∨ N = Q :=
  or_iff_not_imp_left.mpr fun h ↦ hchief N hN (hmin N hN hNQ h) hNQ

/-- **The normal subgroups of a group with a normal series of length three.** Let `Q` be a normal
subgroup of `G` with simple quotient and `Z` a subgroup such that every nontrivial normal subgroup
of `G` contained in `Q` contains `Z`, no normal subgroup of `G` lies strictly between `Z` and `Q`,
and every element of `G` that centralizes `Q` modulo `Z` lies in `Q`. Then the normal subgroups of
`G` are `⊥`, `Z`, `Q` and `⊤`. -/
theorem Normal.eq_bot_or_eq_or_eq_or_eq_top [hQ : Q.Normal] [IsSimpleGroup (G ⧸ Q)]
    (hN : N.Normal)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ Q → K ≠ ⊥ → Z ≤ K)
    (hchief : ∀ K : Subgroup G, K.Normal → Z ≤ K → K ≤ Q → K = Z ∨ K = Q)
    (hfaithful : ∀ g : G, (∀ q ∈ Q, ⁅g, q⁆ ∈ Z) → g ∈ Q) :
    N = ⊥ ∨ N = Z ∨ N = Q ∨ N = ⊤ := by
  by_cases hQN : Q ≤ N
  · -- The quotient by `Q` is simple, so `Q` is a coatom among the normal subgroups.
    have hcoatom : IsCoatom (⟨Q, mem_normalSubgroups.mpr hQ⟩ : NormalSubgroup G) :=
      NormalSubgroup.isCoatom_iff_isSimpleGroup.mpr ‹_›
    have hle : (⟨Q, mem_normalSubgroups.mpr hQ⟩ : NormalSubgroup G) ≤
        ⟨N, mem_normalSubgroups.mpr hN⟩ := Subtype.mk_le_mk.mpr hQN
    obtain h | h := eq_or_lt_of_le hle
    · exact .inr (.inr (.inl congr(Subtype.val $h.symm)))
    · exact .inr (.inr (.inr congr(Subtype.val $(hcoatom.2 _ h))))
  · -- Otherwise `N ⊓ Q ≤ Z`, so `N` centralizes `Q` modulo `Z` and therefore lies in `Q`.
    have hNQ : N ⊓ Q ≤ Z := by
      obtain h | h | h := (normal_inf_normal N Q).eq_bot_or_eq_or_eq_of_le inf_le_right hmin hchief
      · exact h.le.trans bot_le
      · exact h.le
      · exact absurd (inf_eq_right.mp h) hQN
    have hle : N ≤ Q := fun g hg ↦ hfaithful g fun q hq ↦
      hNQ (commutator_le_inf N Q (commutator_mem_commutator hg hq))
    exact (hN.eq_bot_or_eq_or_eq_of_le hle hmin hchief).imp_right (Or.imp_right .inl)

end Subgroup
