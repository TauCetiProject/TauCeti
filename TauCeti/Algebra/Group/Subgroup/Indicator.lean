/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Left-invariance of subgroup indicator products

For a monoid homomorphism `r : G →* H` from a group `G` to a `MulOneClass H`, a subgroup `C ≤ G`,
and a function `F : H → A`, the pointwise product `(F ∘ r) * 1_C` is left-invariant under every
element `g ∈ r.ker ⊓ C`.

## Main results

* `Subgroup.mul_indicator_one_comp_inv_mul_eq`: left-invariance of `(F ∘ r) * 1_C` under
  `g ∈ r.ker ⊓ C`.
-/

public section

namespace Subgroup

/-- A function of the form `(F ∘ r) * 1_C` is left-invariant under every `g ∈ r.ker ⊓ C`. -/
theorem mul_indicator_one_comp_inv_mul_eq {G H A : Type*} [Group G] [MulOneClass H]
    [Mul A] [Zero A] [One A] (C : Subgroup G) {r : G →* H} (F : H → A)
    {g : G} (hg : g ∈ r.ker ⊓ C) (y : G) :
    (((F ∘ r) * (C : Set G).indicator 1 : G → A)) (g⁻¹ * y) =
      (((F ∘ r) * (C : Set G).indicator 1 : G → A)) y := by
  classical
  simp only [Pi.mul_apply, Function.comp_apply, map_mul,
    MonoidHom.mem_ker.mp (r.ker.inv_mem hg.left), one_mul, Set.indicator_apply, SetLike.mem_coe,
    C.mul_mem_cancel_left (C.inv_mem hg.right), Pi.one_apply]

/-- If `β : ι → G` represents distinct left cosets of a subgroup `K`, then at most one `g * β θ`
lies in `K`. Hence if `0 ≤ b` and `c θ ≤ b` whenever `g * β θ ∈ K`, the sum of the `K`-indicators
evaluated at `g * β θ` is at most `b`.

Adapted from `New.Floors.sum_indicator_mul_le_of_inv_mul_mem` in
`grh/src/New/Spanning/Frames/TopFloor.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sum_indicator_mul_le_of_inv_mul_mem {G ι M : Type*} [Group G] [Fintype ι]
    [AddCommMonoid M] [Preorder M] (K : Subgroup G) {β : ι → G}
    (h_sep : ∀ θ θ' : ι, (β θ)⁻¹ * β θ' ∈ K → θ = θ') {g : G} {c : ι → M} {b : M}
    (hb : 0 ≤ b) (h_le : ∀ θ : ι, g * β θ ∈ K → c θ ≤ b) :
    ∑ θ : ι, (K : Set G).indicator (fun _ : G ↦ c θ) (g * β θ) ≤ b := by
  by_cases h_mem : ∃ θ : ι, g * β θ ∈ K
  · obtain ⟨θ, hθ⟩ := h_mem
    have h_other (θ' : ι) (hθ' : θ' ≠ θ) : g * β θ' ∉ K := fun h_mem' ↦
      hθ' (h_sep θ' θ (by simpa [mul_assoc] using mul_mem (inv_mem h_mem') hθ))
    rw [Fintype.sum_eq_single θ fun θ' hθ' ↦ Set.indicator_of_notMem (h_other θ' hθ') _,
      Set.indicator_of_mem hθ]
    exact h_le θ hθ
  · simp only [Set.indicator_of_notMem (not_exists.mp h_mem _), Finset.sum_const_zero]
    exact hb

end Subgroup
