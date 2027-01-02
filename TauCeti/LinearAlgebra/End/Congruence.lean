/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.PowIterate

/-!
# Endomorphisms and congruences modulo an additive subgroup

Let `M` be a module over a semiring `K`, and let `L` be an additive subgroup of `M`, for instance a
submodule for the action of another ring. An endomorphism of `M` that maps `L` into itself respects
congruences modulo `L`.

## Main results

* `Module.End.pow_apply_mem_iff_of_sub_mem`: for `x ≡ y` modulo `L`, a power of the endomorphism
  maps `x` into `L` exactly when it maps `y` into `L`.
* `Module.End.apply_sub_mem_of_apply_sub_mem`: for two such endomorphisms `G` and `H`, if `H`
  inverts `G` at a vector modulo `L`, then it does so at every vector that is congruent to it.
-/

public section

namespace Module.End

variable {K M σ : Type*} [Semiring K] [AddCommGroup M] [Module K M] [SetLike σ M]
  [AddSubgroupClass σ M] {L : σ}

/-- Let an endomorphism `g` of `M` map an additive subgroup `L` into itself. If `x ≡ y` modulo `L`,
then `gⁿ x ∈ L` exactly when `gⁿ y ∈ L`. -/
theorem pow_apply_mem_iff_of_sub_mem {g : End K M} (hg : ∀ x ∈ L, g x ∈ L) {x y : M}
    (hxy : x - y ∈ L) (n : ℕ) : (g ^ n) x ∈ L ↔ (g ^ n) y ∈ L := by
  have hn : (g ^ n) x - (g ^ n) y ∈ L := by
    rw [← map_sub, FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (s := (L : Set M)) hg n hxy
  exact ⟨fun hx => by simpa using sub_mem hx hn, fun hy => by simpa using add_mem hn hy⟩

/-- Let endomorphisms `G` and `H` of `M` map an additive subgroup `L` into itself, and let
`G w ≡ p` and `H p ≡ w` modulo `L`. If `x ≡ w` and `G x ≡ y`, then `H y ≡ x`. -/
theorem apply_sub_mem_of_apply_sub_mem {G H : End K M} {x y w p : M}
    (hG : ∀ z ∈ L, G z ∈ L) (hH : ∀ z ∈ L, H z ∈ L) (hxw : x - w ∈ L) (hw : G w - p ∈ L)
    (hp : H p - w ∈ L) (h : G x - y ∈ L) : H y - x ∈ L := by
  have hyp : y - p ∈ L := by
    have h' := sub_mem (add_mem (hG _ hxw) hw) h
    rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h'
  have h' := sub_mem (add_mem (hH _ hyp) hp) hxw
  rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at h'

end Module.End
