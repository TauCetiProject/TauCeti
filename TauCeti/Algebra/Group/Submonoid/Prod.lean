/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Submonoid.Defs

/-!
# Submonoids containing a factor of a product

If a submonoid contains the image of the group `G` under a homomorphism from `G × M`, then
membership of the image of `(g, m)` does not depend on `g`
(`Submonoid.map_mem_iff_map_one_snd_mem`). In particular a submonoid of `G × M` containing `G` is
the preimage of its slice by `M`. The factor `G` must be a group: the submonoid of `ℕ × ℕ` of the
pairs `(a, b)` with `b = 0` or `0 < a` contains the first factor, and `(1, 1)`, but not `(0, 1)`.
-/

public section

namespace Submonoid

/-- If a submonoid contains the image of the first factor of a product `G × M`, for a group `G`,
then it contains the image of an element exactly when it contains the image of its second
component. -/
@[to_additive
/-- If an additive submonoid contains the image of the first factor of a product `G × M`, for an
additive group `G`, then it contains the image of an element exactly when it contains the image of
its second component. -/]
theorem map_mem_iff_map_one_snd_mem {G M N F : Type*} [Group G] [MulOneClass M] [MulOneClass N]
    [FunLike F (G × M) N] [MonoidHomClass F (G × M) N] {f : F} {S : Submonoid N}
    (h : ∀ g : G, f (g, 1) ∈ S) (x : G × M) : f x ∈ S ↔ f (1, x.2) ∈ S := by
  obtain ⟨g, m⟩ := x
  constructor <;> intro hx
  · simpa [← map_mul] using mul_mem (h g⁻¹) hx
  · simpa [← map_mul] using mul_mem (h g) hx

end Submonoid
