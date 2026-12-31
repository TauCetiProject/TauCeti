/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Submodules under a split correspondence

Let `p : M₁ → M` and `i : M₁ → M'` be linear maps, and let `s : M → M₁` be a section of `p`. A
submodule `K` of `M` gives the submodule `i (p⁻¹ K)` of `M'`. This file compares the two along
`i ∘ s : M → M'`.

* If `i` is injective, then `K` is the inverse image of `i (p⁻¹ K)` along `i ∘ s`
  (`Submodule.comap_comp_map_comap`).
* The maps `i` and `i ∘ s ∘ p` agree modulo `i (p⁻¹ K)` (`Submodule.sub_mem_map_comap`), so
  `i (p⁻¹ K)` and the image of `i ∘ s` together span the image of `i`
  (`Submodule.map_comap_sup_range_comp`).

Hence, for injective `i`, the map `i ∘ s` induces an isomorphism of `M ⧸ K` with
`range i ⧸ i (p⁻¹ K)`.
-/

public section

namespace Submodule

section Semiring

variable {R M M₁ M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₁]
  [Module R M₁] [AddCommMonoid M'] [Module R M'] {p : M₁ →ₗ[R] M} {s : M →ₗ[R] M₁}
  {i : M₁ →ₗ[R] M'}

/-- If `s` is a section of `p` and `i` is injective, then the inverse image of `i (p⁻¹ K)` along
`i ∘ s` is `K`. -/
theorem comap_comp_map_comap (hp : p ∘ₗ s = .id) (hi : Function.Injective i) (K : Submodule R M) :
    ((K.comap p).map i).comap (i ∘ₗ s) = K := by
  rw [comap_comp, comap_map_eq_of_injective hi, ← comap_comp, hp, comap_id]

end Semiring

variable {R M M₁ M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup M'] [Module R M'] {p : M₁ →ₗ[R] M} {s : M →ₗ[R] M₁}

/-- If `s` is a section of `p`, then `i` and `i ∘ s ∘ p` agree modulo `i (p⁻¹ K)`. -/
theorem sub_mem_map_comap (hp : p ∘ₗ s = .id) (i : M₁ →ₗ[R] M') (K : Submodule R M) (x : M₁) :
    i x - i (s (p x)) ∈ (K.comap p).map i := by
  rw [← map_sub]
  refine mem_map_of_mem ?_
  rw [mem_comap, map_sub, ← LinearMap.comp_apply p s, hp, LinearMap.id_apply, sub_self]
  exact zero_mem K

/-- If `s` is a section of `p`, then `i (p⁻¹ K)` and the image of `i ∘ s` span the image of `i`. -/
theorem map_comap_sup_range_comp (hp : p ∘ₗ s = .id) (i : M₁ →ₗ[R] M') (K : Submodule R M) :
    (K.comap p).map i ⊔ LinearMap.range (i ∘ₗ s) = LinearMap.range i := by
  refine le_antisymm (sup_le LinearMap.map_le_range (LinearMap.range_comp_le_range _ _)) ?_
  rintro _ ⟨x, rfl⟩
  rw [← sub_add_cancel (i x) (i (s (p x)))]
  exact add_mem_sup (sub_mem_map_comap hp i K x) ⟨p x, rfl⟩

end Submodule
