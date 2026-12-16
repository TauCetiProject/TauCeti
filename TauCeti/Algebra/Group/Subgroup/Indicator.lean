/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Notation.Indicator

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

end Subgroup
