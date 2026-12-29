/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# The orthogonal projection to the span of a discrete subgroup

Let `Λ` be an additive subgroup of a finite-dimensional real inner product space `E`, with real span
`V`, and let `π : E → V` be the orthogonal projection. Translating a point by an element of `Λ`
translates its projection by the same element.

The tube `π ⁻¹' K` over a compact set `K` in `V` is not compact unless `K` is empty or `V = E`. If
`Λ` is discrete, then the translates of such a tube by `Λ` still have bounded overlap, and only
finitely many of them meet a given compact set. The elements of `Λ` are called periods, as in the
applications to `Λ`-periodic functions on `E`.

## Main definitions

* `AddSubgroup.spanProjection`: the orthogonal projection `π` to the real span of `Λ`.
* `AddSubgroup.periodInSpan`: an element of `Λ`, as an element of the real span of `Λ`.

## Main results

* `AddSubgroup.exists_encard_vadd_mem_preimage_spanProjection_le`: a point lies in boundedly many
  translates of the tube over a compact set. `AddSubgroup.exists_encard_spanProjection_sub_mem_le`
  is the same statement with the periods subtracted.
* `AddSubgroup.finite_setOf_exists_spanProjection_sub_mem`: only finitely many translates of the
  tube over a compact set meet a compact set.
* `AddSubgroup.norm_sub_spanProjection_le`: the distance of a point to the span of `Λ` is at most
  its distance to an element of `Λ`.
-/

public section

open Set

namespace AddSubgroup

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-- A period, as an element of the span of the periods. -/
abbrev periodInSpan (a : Λ) : Submodule.span ℝ (Λ : Set E) :=
  ⟨a, Submodule.subset_span a.property⟩

end Module

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : AddSubgroup E)

/-- The orthogonal projection to the real span of the periods. -/
noncomputable abbrev spanProjection : E →L[ℝ] Submodule.span ℝ (Λ : Set E) :=
  (Submodule.span ℝ (Λ : Set E)).orthogonalProjectionOnto

variable {Λ}

/-- The projection to the span of the periods fixes the periods. -/
@[simp]
theorem spanProjection_coe (a : Λ) : spanProjection Λ (a : E) = periodInSpan a :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (periodInSpan a)

/-- Translating a point by a period translates its projection by the same period. -/
theorem spanProjection_sub (x : E) (a : Λ) :
    spanProjection Λ (x - a) = spanProjection Λ x - periodInSpan a := by
  rw [map_sub, spanProjection_coe]

/-- The distance of a point to the span of the periods is at most its distance to a period. -/
theorem norm_sub_spanProjection_le (x : E) (a : Λ) : ‖x - spanProjection Λ x‖ ≤ ‖x - a‖ := by
  rw [← Submodule.starProjection_apply, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist,
    ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Submodule.subset_span a.property)

variable [DiscreteTopology Λ] {K : Set (Submodule.span ℝ (Λ : Set E))}

variable (Λ) in
/-- A point lies in boundedly many translates of the tube over a compact set. -/
theorem exists_encard_vadd_mem_preimage_spanProjection_le (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : E, {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K}.encard ≤ N := by
  obtain ⟨N, hN⟩ := Λ.exists_forall_encard_vadd_mem_le (hK.image continuous_subtypeVal)
  refine ⟨N, fun x ↦ (encard_le_encard fun a ha ↦ ?_).trans (hN (spanProjection Λ x))⟩
  refine ⟨spanProjection Λ (a +ᵥ x), ha, ?_⟩
  rw [AddSubgroup.vadd_def, vadd_eq_add, map_add, spanProjection_coe, Submodule.coe_add,
    AddSubgroup.vadd_def, vadd_eq_add]

variable (Λ) in
/-- A point lies in boundedly many translates of the tube over a compact set. This is
`exists_encard_vadd_mem_preimage_spanProjection_le` with the periods subtracted. -/
theorem exists_encard_spanProjection_sub_mem_le (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : E, {a : Λ | spanProjection Λ (x - a) ∈ K}.encard ≤ N := by
  obtain ⟨N, hN⟩ := Λ.exists_encard_vadd_mem_preimage_spanProjection_le hK
  refine ⟨N, fun x ↦ ?_⟩
  have hset : {a : Λ | spanProjection Λ (x - a) ∈ K} =
      Neg.neg ⁻¹' {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K} := by
    ext a
    simp [AddSubgroup.vadd_def, sub_eq_neg_add, -AddSubgroup.spanProjection_coe]
  rw [hset, encard_preimage_of_injective_subset_range neg_injective (by simp)]
  exact hN x

variable (Λ) in
/-- Only finitely many translates of the tube over a compact set meet a compact set. -/
theorem finite_setOf_exists_spanProjection_sub_mem (hK : IsCompact K) {B : Set E}
    (hB : IsCompact B) : {a : Λ | ∃ y ∈ B, spanProjection Λ (y - a) ∈ K}.Finite := by
  have hC : IsCompact ((fun p : E × E ↦ p.1 - p.2) ''
      (((fun y ↦ (spanProjection Λ y : E)) '' B) ×ˢ ((↑) '' K : Set E))) :=
    ((hB.image (continuous_subtypeVal.comp (spanProjection Λ).continuous)).prod
      (hK.image continuous_subtypeVal)).image continuous_sub
  refine (Λ.finite_preimage_coe_of_isCompact hC).subset ?_
  rintro a ⟨y, hy, hya⟩
  refine ⟨(_, _), ⟨⟨y, hy, rfl⟩, ⟨_, hya, rfl⟩⟩, ?_⟩
  rw [spanProjection_sub]
  simp

end InnerProductSpace

end AddSubgroup
