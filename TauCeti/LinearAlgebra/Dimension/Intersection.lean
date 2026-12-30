/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Dimensions of intersections

The simultaneous equations given by a finite family of linear maps remove at most as many
dimensions as the sum of their individual ranks. The targets can be different spaces.

An injective linear map keeps the dimension of the intersection of two submodules
(`Submodule.finrank_map_inf_map_of_injective`).

If `V` is a complement of `A ≤ O`, then `dim (O ∩ V) + dim A = dim O`
(`Submodule.finrank_comap_subtype_add_finrank`).
-/

public section

namespace LinearMap

/-- The codimension of the common kernel of finitely many maps is bounded by the sum of the
ranks of the maps. The bound counts image dimensions, even for infinite-dimensional targets.
For an infinite-dimensional source the left-hand `finrank` is zero. -/
theorem finrank_le_finrank_iInf_ker_add_sum_finrank_range {K V ι : Type*} {W : ι → Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype ι]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] (f : ∀ i, V →ₗ[K] W i) :
    Module.finrank K V ≤ Module.finrank K (⨅ i, ker (f i) : Submodule K V) +
      ∑ i, Module.finrank K (range (f i)) := by
  by_cases hV : Module.Finite K V
  · let F := LinearMap.pi fun i ↦ (f i).rangeRestrict
    have hker : ker F = ⨅ i, ker (f i) := by simp [F, LinearMap.ker_pi]
    have hrank := F.finrank_range_add_finrank_ker
    rw [hker] at hrank
    have hle := F.range.finrank_le
    rw [Module.finrank_pi_fintype] at hle
    omega
  · rw [Module.finrank_of_not_finite hV]
    exact Nat.zero_le _

end LinearMap

namespace Submodule

/-- An injective linear map carries the intersection of two submodules onto the intersection of
their images, so the two intersections have the same dimension. -/
theorem finrank_map_inf_map_of_injective {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    (L L' : Submodule R M) :
    Module.finrank R (L.map f ⊓ L'.map f : Submodule R N) =
      Module.finrank R (L ⊓ L' : Submodule R M) := by
  rw [← map_inf _ hf]
  exact (equivMapOfInjective _ hf _).finrank_eq.symm

/-- If `V` is a complement of `A` and `A ≤ O`, then `dim (O ∩ V) + dim A = dim O`, where `O ∩ V` is
read as a subspace of `V`. -/
theorem finrank_comap_subtype_add_finrank {K E : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] {A V O : Submodule K E} [FiniteDimensional K O] (hV : IsCompl A V) (hAO : A ≤ O) :
    Module.finrank K (O.comap V.subtype) + Module.finrank K A = Module.finrank K O := by
  have h := finrank_inf_add_finrank_inf_eq (P := O) hV.disjoint fun x hx ↦ by
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_sup.1 (hV.sup_eq_top ▸ mem_top : x ∈ A ⊔ V)
    exact ⟨a, ⟨hAO ha, ha⟩, v, ⟨by simpa using sub_mem hx (hAO ha), hv⟩, rfl⟩
  rwa [inf_eq_right.2 hAO, add_comm, ← finrank_comap_subtype] at h

end Submodule
