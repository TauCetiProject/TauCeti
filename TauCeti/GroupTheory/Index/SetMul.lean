/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coset.Card

/-!
# Relative indices of subgroups with the same product set

Let `M`, `U` and `U'` be subgroups of a group with `M U = M U'`, such as two compact open subgroups
with the same image in the space of cosets of a closed subgroup `M`. Under a finiteness condition,
`U` and `U'` have the same ratio of sizes as `M ⊓ U` and `M ⊓ U'`, because the cosets of `U` in
`M U` correspond to those of `M ⊓ U` in `M`. The sizes are measured by the indices of a common
subgroup.

## Main results

* `Subgroup.relIndex_mul_relIndex_inf_of_mul_eq_mul`: for `W ≤ U ⊓ U'`, the identity
  `[U : W] [M ⊓ U' : M ⊓ W] = [U' : W] [M ⊓ U : M ⊓ W]`.

Its additive version is `AddSubgroup.relIndex_mul_relIndex_inf_of_add_eq_add`.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] {M W U U' U₁ : Subgroup G}

/-- Let `W` be contained in the subgroups `U` and `U'`, which lie in a common subgroup `U₁` such
that `[M ⊓ U₁ : M ⊓ U]` is finite. If `M U = M U'`, then
`[U : W] [M ⊓ U' : M ⊓ W] = [U' : W] [M ⊓ U : M ⊓ W]`. -/
@[to_additive relIndex_mul_relIndex_inf_of_add_eq_add
/-- Let `W` be contained in the additive subgroups `U` and `U'`, which lie in a common
additive subgroup `U₁` such that `[M ⊓ U₁ : M ⊓ U]` is finite. If `M + U = M + U'`, then
`[U : W] [M ⊓ U' : M ⊓ W] = [U' : W] [M ⊓ U : M ⊓ W]`. -/]
theorem relIndex_mul_relIndex_inf_of_mul_eq_mul (hWU : W ≤ U) (hWU' : W ≤ U') (h : U ≤ U₁)
    (h' : U' ≤ U₁) (h₀ : U.relIndex (M ⊓ U₁) ≠ 0)
    (hUU' : (M : Set G) * (U : Set G) = (M : Set G) * (U' : Set G)) :
    W.relIndex U * W.relIndex (M ⊓ U') = W.relIndex U' * W.relIndex (M ⊓ U) := by
  -- the number of cosets of `W` in `U₁ ∩ M V` is `[M ⊓ U₁ : M ⊓ V] [V : W]`
  have hn {V : Subgroup G} (hWV : W ≤ V) (hV : V ≤ U₁) : V.relIndex (M ⊓ U₁) * W.relIndex V =
      (((↑) : G → G ⧸ W) '' (U₁ ∩ ((M : Set G) * (V : Set G)))).ncard := by
    have e : (U₁ : Set G) ∩ ((M : Set G) * (V : Set G)) =
        ((↑) : G → G ⧸ V) ⁻¹' ((↑) '' ((U₁ ⊓ M : Subgroup G) : Set G)) := by
      rw [QuotientGroup.preimage_image_mk_eq_mul]
      exact (inf_mul_assoc _ _ _ hV).symm
    rw [inf_comm M, e, ncard_image_mk_of_le ?_ hWV,
      Set.image_preimage_eq _ QuotientGroup.mk_surjective, ncard_image_mk_eq_relIndex]
    intro k hk w hw
    rwa [Set.mem_preimage, QuotientGroup.mk_mul_of_mem k hw]
  have ht {V : Subgroup G} (hWV : W ≤ V) (hV : V ≤ U₁) :
      W.relIndex (M ⊓ V) * V.relIndex (M ⊓ U₁) = W.relIndex (M ⊓ U₁) := by
    simpa only [inf_left_comm V, inf_of_le_left hV, inf_of_le_left hWV] using
      relIndex_inf_mul_relIndex W V (M ⊓ U₁)
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h₀) ?_
  calc _ = U.relIndex (M ⊓ U₁) * W.relIndex U * W.relIndex (M ⊓ U') := by ring
    _ = W.relIndex U' * (W.relIndex (M ⊓ U') * U'.relIndex (M ⊓ U₁)) := by
      rw [hn hWU h, hUU', ← hn hWU' h']
      ring
    _ = _ := by
      rw [ht hWU' h', ← ht hWU h]
      ring

end Subgroup
