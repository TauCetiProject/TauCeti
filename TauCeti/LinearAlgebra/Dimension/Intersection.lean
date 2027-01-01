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

For a linear map `f : V → V'` and finite-dimensional subspaces `P` of `V` and `Q` of `V'`, the
dimensions of `P ∩ f⁻¹(Q)` and `Q + f(P)` add up to those of `P` and `Q`
(`Submodule.finrank_inf_comap_add_finrank_sup_map`). For the identity this is the modular law for
dimensions. If `f` maps a subspace `F` into `F'`, the dimensions of the intersections with `F` and
`F'` add up to at least those for `P` and `Q`
(`Submodule.finrank_inf_add_finrank_inf_le_inf_comap_add_sup_map`), with equality if `P ≤ F` or
`F' ≤ Q` (`Submodule.finrank_inf_add_finrank_inf_eq_inf_comap_add_sup_map`).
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

/-- **The modular law for dimensions along a linear map.** For `f : V → V'` and finite-dimensional
subspaces `P` of `V` and `Q` of `V'`, the dimensions of `P ∩ f⁻¹(Q)` and `Q + f(P)` add up to those
of `P` and `Q`. -/
theorem finrank_inf_comap_add_finrank_sup_map {K V V' : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') (P : Submodule K V)
    (Q : Submodule K V') [Module.Finite K P] [Module.Finite K Q] :
    Module.finrank K ↥(P ⊓ Q.comap f) + Module.finrank K ↥(Q ⊔ P.map f) =
      Module.finrank K P + Module.finrank K Q := by
  have h := (f ∘ₗ P.subtype).finrank_sup_range_add_finrank_comap Q
  rwa [LinearMap.range_comp, range_subtype, comap_comp, finrank_comap_subtype, inf_comm, add_comm,
    add_comm (Module.finrank K Q)] at h

section Filtered

variable {K V V' : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] {f : V →ₗ[K] V'} {F : Submodule K V} {F' : Submodule K V'} (h : F ≤ F'.comap f)
  {P : Submodule K V} {Q : Submodule K V'} [Module.Finite K P] [Module.Finite K Q]
include h

/-- Let `f` map the subspace `F` into `F'`. Passing from `P` and `Q` to `P ∩ f⁻¹(Q)` and `Q + f(P)`
does not lower the sum of the dimensions of the intersections with `F` and `F'`. -/
theorem finrank_inf_add_finrank_inf_le_inf_comap_add_sup_map :
    Module.finrank K ↥(P ⊓ F) + Module.finrank K ↥(Q ⊓ F') ≤
      Module.finrank K ↥(P ⊓ Q.comap f ⊓ F) + Module.finrank K ↥((Q ⊔ P.map f) ⊓ F') := by
  rw [← finrank_inf_comap_add_finrank_sup_map f (P ⊓ F) (Q ⊓ F'), comap_inf, inf_inf_inf_comm,
    inf_eq_left.2 h]
  exact Nat.add_le_add_left (finrank_mono (le_inf (sup_le_sup inf_le_left (map_mono inf_le_left))
    (sup_le inf_le_right (map_le_iff_le_comap.2 (inf_le_right.trans h))))) _

/-- Let `f` map the subspace `F` into `F'`, and let `P ≤ F` or `F' ≤ Q`. Passing from `P` and `Q` to
`P ∩ f⁻¹(Q)` and `Q + f(P)` does not change the sum of the dimensions of the intersections with `F`
and `F'`. -/
theorem finrank_inf_add_finrank_inf_eq_inf_comap_add_sup_map (hPQ : P ≤ F ∨ F' ≤ Q) :
    Module.finrank K ↥(P ⊓ F) + Module.finrank K ↥(Q ⊓ F') =
      Module.finrank K ↥(P ⊓ Q.comap f ⊓ F) + Module.finrank K ↥((Q ⊔ P.map f) ⊓ F') := by
  rw [← finrank_inf_comap_add_finrank_sup_map f (P ⊓ F) (Q ⊓ F'), comap_inf, inf_inf_inf_comm,
    inf_eq_left.2 h]
  rcases hPQ with hP | hQ
  · rw [inf_eq_left.2 hP, sup_comm Q, sup_comm (Q ⊓ F'),
      sup_inf_assoc_of_le _ (map_le_iff_le_comap.2 (hP.trans h))]
  · rw [inf_eq_right.2 hQ, inf_eq_right.2 (hQ.trans le_sup_left),
      sup_eq_left.2 (map_le_iff_le_comap.2 (inf_le_right.trans h))]

end Filtered

end Submodule
