/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Symmetric pairs are unimodular

Let `G` be a locally compact group and `θ` an automorphism of the topological group `G`. The
modular character is invariant under `θ`, so it is trivial at every `p` with `θ p = p⁻¹`
(`MeasureTheory.Measure.modularCharacter_eq_one_of_map_eq_inv`). It is also trivial on compact
subgroups. Hence `G` is unimodular if every element is `k * p` with `k` in a fixed compact subgroup
`K` and `θ p = p⁻¹`
(`MeasureTheory.Measure.modularCharacter_eq_one_of_forall_exists_mul`). This applies to the
decomposition `G = K P` of a Riemannian symmetric pair `(G, K)` with a compact `K` and its Cartan
involution `θ`; neither `θ ∘ θ = id` nor `θ k = k` for `k ∈ K` is needed.
-/

public section

open scoped NNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The modular character is trivial at an element that some automorphism of the topological group
maps to its inverse. -/
theorem modularCharacter_eq_one_of_map_eq_inv (θ : G ≃ₜ* G) {p : G} (hp : θ p = p⁻¹) :
    modularCharacter p = 1 := by
  have h : modularCharacter p ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← θ.modularCharacter_apply p]
    rw [hp, ← map_mul, inv_mul_cancel, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp h

/-- **Symmetric pairs are unimodular.** If `K` is a compact subgroup of `G` and `θ` an automorphism
of the topological group `G` such that every element is `k * p` with `k ∈ K` and `θ p = p⁻¹`, then
the modular character of `G` is trivial. -/
theorem modularCharacter_eq_one_of_forall_exists_mul (θ : G ≃ₜ* G) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (hKP : ∀ x, ∃ k ∈ K, ∃ p, θ p = p⁻¹ ∧ x = k * p) :
    (modularCharacter : G →* ℝ≥0) = 1 := by
  ext x
  obtain ⟨k, hk, p, hp, rfl⟩ := hKP x
  rw [map_mul, TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hK hk,
    modularCharacter_eq_one_of_map_eq_inv θ hp, one_mul, one_apply]

end MeasureTheory.Measure
