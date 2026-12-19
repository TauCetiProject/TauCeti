/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial

/-!
# Initial matroids of flags

For a chain `𝓕` of subsets of the ground set of a matroid `M` of finite rank (for instance a flag
of flats) and positive coefficients `c`, the bases of maximum weight `w = ∑_{F ∈ 𝓕} c_F 1_F` are
exactly the bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`
(`Matroid.isMaxWeightBase_sum_indicator_iff`, in `TauCeti.Combinatorics.Matroid.MaxWeightBase`).
The coefficients may lie in any partially ordered cancellative additive monoid.

The initial matroid `M_w` is defined when the ground set of `M` is finite and the weights are
linearly ordered. By the above it depends only on the chain and not on the positive coefficients
(`Matroid.initial_sum_indicator`), and we call it `Matroid.flagInitial`. As for every initial
matroid, its ground set is that of `M`, loops included. For real-valued weights, the weights
`∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients form the relative interior of the cone spanned by
the indicators of the members of `𝓕`.

The members of `𝓕` need not lie in the ground set if "a basis of `F`" is replaced by "a maximal
independent subset of `F`", Mathlib's `Matroid.IsBasis'`.

## Main definitions

* `Matroid.flagInitial M 𝓕`: for `M` with finite ground set, the initial matroid of the weight
  `∑_{F ∈ 𝓕} 1_F`.

## Main results

* `Matroid.flagInitial_isBase_iff`, `Matroid.flagInitial_isBase_iff_isBasis'`: the bases of the
  flag initial matroid are the bases adapted to the chain `𝓕`.
* `Matroid.initial_sum_indicator`: if the ground set is finite, `M_w = M.flagInitial 𝓕` for every
  such weight with positive coefficients.

## References

* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  Proposition 1: the bases of the initial matroid of a flag and its independence of the
  coefficients, stated here for bases of maximum weight.
* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Proposition 2.9.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} {M : Matroid α} {B : Set α} {𝓕 : Finset (Set α)}

section FlagInitial

/-- The flag initial matroid `M_𝓕` of a matroid `M` with finite ground set: the initial matroid of
the weight `∑_{F ∈ 𝓕} 1_F`. For a chain `𝓕` of sets, it is the initial matroid of every weight
`∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients (`Matroid.initial_sum_indicator`). It retains every
element of the ground set, loops included. -/
noncomputable def flagInitial (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) : Matroid α :=
  M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ)

theorem flagInitial_def (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) :
    M.flagInitial 𝓕 = M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ) := (rfl)

variable [M.Finite]

/-- The flag initial matroid has the ground set of `M`. -/
@[simp] theorem flagInitial_ground (𝓕 : Finset (Set α)) : (M.flagInitial 𝓕).E = M.E :=
  initial_ground M _

instance flagInitial_finite (𝓕 : Finset (Set α)) : (M.flagInitial 𝓕).Finite :=
  ⟨by simpa using M.ground_finite⟩

/-- The bases of the flag initial matroid of a chain `𝓕` of sets are the bases `B` of `M` such that
`B ∩ F` is a maximal independent subset of `F` for every `F ∈ 𝓕`. -/
theorem flagInitial_isBase_iff_isBasis' (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    (M.flagInitial 𝓕).IsBase B ↔ M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis' (B ∩ F) F := by
  rw [flagInitial_def, initial_isBase_iff]
  exact isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 fun _ _ ↦ Nat.one_pos

/-- For a chain `𝓕` of subsets of the ground set, the bases of the flag initial matroid are the
bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`. -/
theorem flagInitial_isBase_iff (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    (M.flagInitial 𝓕).IsBase B ↔ M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F := by
  rw [flagInitial_def, initial_isBase_iff]
  exact isMaxWeightBase_sum_indicator_iff h𝓕 hE fun _ _ ↦ Nat.one_pos

/-- The flag initial matroid of the empty flag is `M`. -/
@[simp] theorem flagInitial_empty : M.flagInitial ∅ = M := by
  rw [flagInitial_def, Finset.sum_empty]
  exact initial_const M 0

end FlagInitial

section LinearOrder

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] {c : Set α → R}
  [M.Finite]

/-- **The initial matroid of a flag weight depends only on the flag.** Let `M` have finite ground
set. For a chain `𝓕` of sets, every weight `∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients has the
initial matroid `M.flagInitial 𝓕`. For real-valued weights, these are the weights in the relative
interior of the cone spanned by the indicators of the members of `𝓕`. -/
theorem initial_sum_indicator (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.initial (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = M.flagInitial 𝓕 := by
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [initial_isBase_iff, isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 hc,
    flagInitial_isBase_iff_isBasis' h𝓕]

end LinearOrder

end Matroid
