/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsCyclic.monoidHom_equiv_self` identifies the character group of a finite cyclic group with
-- the group itself.
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Characters of a finite cyclic group

Let `G` be a finite cyclic group and `M` a commutative monoid with enough roots of unity of order
`|G|`, so that Mathlib's `IsCyclic.monoidHom_equiv_self` identifies the character group
`G →* Mˣ` with `G`. This file counts the characters fixed by precomposition with the `n`-th power
map `g ↦ g ^ n`: for `n ≠ 0` there are exactly `gcd(|G|, n - 1)` of them, in particular at most
`n - 1` when `n > 1`. A character `χ` is fixed exactly when `χ ^ (n - 1) = 1`, so the count
reduces, via Mathlib's `IsCyclic.card_powMonoidHom_ker`, to the size `gcd(|G|, n - 1)` of the
kernel of `g ↦ g ^ (n - 1)` on `G`.

This count enters the classification of the irreducible characters of `GL₂(𝔽_q)`, where it bounds
the number of characters of the cyclic group `𝔽_{q²}ˣ` fixed by the Frobenius `u ↦ u ^ q`.

Every subgroup `H` of a finite cyclic group is the kernel of a character, once `M` has enough
roots of unity of order `|G : H|`: the cyclic quotient `G ⧸ H` is isomorphic to the group of
`|G : H|`-th roots of unity. Such a character is nontrivial at every element outside `H`, which is
what averaging arguments over the cosets of `H` need.

## Main results

* `IsCyclic.natCard_monoidHom_comp_powMonoidHom_eq_eq_gcd`: for `n ≠ 0`, exactly
  `gcd(|G|, n - 1)` characters of a finite cyclic group `G` are fixed by precomposition with the
  `n`-th power map.
* `IsCyclic.exists_monoidHom_eq_one_iff`: every subgroup of a finite cyclic group is the kernel of a
  character.
-/

public section

namespace IsCyclic

variable (G M : Type*) [CommGroup G] [Finite G] [IsCyclic G] [CommMonoid M]
  [HasEnoughRootsOfUnity M (Nat.card G)]

/-- **Exactly `gcd(|G|, n - 1)` characters of a finite cyclic group `G` are fixed by the `n`-th
power map** (`n ≠ 0`). -/
theorem natCard_monoidHom_comp_powMonoidHom_eq_eq_gcd {n : ℕ} (hn : n ≠ 0) :
    Nat.card {χ : G →* Mˣ // χ.comp (powMonoidHom n) = χ} = (Nat.card G).gcd (n - 1) := by
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self G M
  have hfix (χ : G →* Mˣ) : χ.comp (powMonoidHom n) = χ ↔ χ ^ (n - 1) = 1 := by
    rw [← mul_eq_right (b := χ), ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    simp [MonoidHom.ext_iff]
  rw [← IsCyclic.card_powMonoidHom_ker]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun χ => by
    simp [hfix, ← map_pow, map_eq_one_iff e e.injective])

/-- **Every subgroup of a finite cyclic group is the kernel of a character.** If `M` has enough
roots of unity of order `|G : H|`, then the cyclic quotient `G ⧸ H` embeds in `Mˣ` as the group
of `|G : H|`-th roots of unity, and the composite `G → G ⧸ H → Mˣ` has kernel `H`. -/
theorem exists_monoidHom_eq_one_iff {G : Type*} [Group G] [Finite G] [IsCyclic G] {M : Type*}
    [CommMonoid M] (H : Subgroup G) [HasEnoughRootsOfUnity M H.index] :
    ∃ ξ : G →* Mˣ, ∀ g, (ξ g : M) = 1 ↔ g ∈ H := by
  have : NeZero H.index := ⟨Subgroup.index_ne_zero_of_finite⟩
  have : IsCyclic (G ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  let e : G ⧸ H ≃* rootsOfUnity H.index M := mulEquivOfCyclicCardEq
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity M H.index).symm
  let ξ := (rootsOfUnity H.index M).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' H))
  have hξ : ξ.ker = H := by
    ext g
    simp [ξ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  exact ⟨ξ, fun g => by rw [← hξ, MonoidHom.mem_ker, Units.val_eq_one]⟩

end IsCyclic
