/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Group.PowIterate

/-!
# Endomorphisms and congruences modulo a submodule

Let `M` be a module over a ring `O` and over a semiring `K`, for instance a vector space over the
fraction field `K` of `O`. A `K`-linear endomorphism of `M` that maps an `O`-submodule `L` into
itself respects congruences modulo `L`. The two actions need not be compatible.

## Main results

* `Submodule.pow_apply_mem_iff_of_sub_mem`: for `x ≡ y` modulo `L`, a power of the endomorphism maps
  `x` into `L` exactly when it maps `y` into `L`.
* `Submodule.apply_sub_mem_of_apply_sub_mem`: for two such endomorphisms `G` and `H`, if `H` inverts
  `G` at a vector modulo `L`, then it does so at every vector that is congruent to it.
-/

public section

namespace Submodule

variable {O K M : Type*} [Ring O] [Semiring K] [AddCommGroup M] [Module O M] [Module K M]
  {L : Submodule O M}

/-- Let a `K`-linear endomorphism `g` of `M` map an `O`-submodule `L` into itself. If `x ≡ y` modulo
`L`, then `gⁿ x ∈ L` exactly when `gⁿ y ∈ L`. -/
theorem pow_apply_mem_iff_of_sub_mem {g : Module.End K M} (hg : ∀ x ∈ L, g x ∈ L) {x y : M}
    (hxy : x - y ∈ L) (n : ℕ) : (g ^ n) x ∈ L ↔ (g ^ n) y ∈ L := by
  have hn : (g ^ n) x - (g ^ n) y ∈ L := by
    rw [← map_sub, FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (s := (L : Set M)) hg n hxy
  exact ⟨fun hx => by simpa using sub_mem hx hn, fun hy => by simpa using add_mem hn hy⟩

/-- Let `K`-linear endomorphisms `G` and `H` of `M` map an `O`-submodule `L` into itself, and let
`G w ≡ p` and `H p ≡ w` modulo `L`. If `x ≡ w` and `G x ≡ y`, then `H y ≡ x`. -/
theorem apply_sub_mem_of_apply_sub_mem {G H : Module.End K M} {x y w p : M}
    (hG : ∀ z ∈ L, G z ∈ L) (hH : ∀ z ∈ L, H z ∈ L) (hxw : x - w ∈ L) (hw : G w - p ∈ L)
    (hp : H p - w ∈ L) (h : G x - y ∈ L) : H y - x ∈ L := by
  have hyp : y - p ∈ L := by
    have h' := sub_mem (add_mem (hG _ hxw) hw) h
    rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h'
  have h' := sub_mem (add_mem (hH _ hyp) hp) hxw
  rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at h'

end Submodule
