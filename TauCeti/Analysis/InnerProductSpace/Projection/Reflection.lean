/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Complex structures that anticommute with a reflection

Let `K` be a subspace of a finite-dimensional inner product space `E` of half its dimension, and
let `A` be a linear map with `A² = -1` that maps `K` into its orthogonal complement `Kᗮ`. Then `A`
maps `K` onto `Kᗮ` and `Kᗮ` onto `K`, so it anticommutes with the reflection in `K`:
`reflection K (A v) = -A (reflection K v)`
(`Submodule.reflection_apply_eq_neg_apply_reflection`).

For a complex structure `A` compatible with the inner product this says that a Lagrangian
subspace, one of half the dimension with `A K ⊆ Kᗮ`, such as `ℝⁿ ⊆ ℂⁿ` for multiplication by `i`,
has a reflection anticommuting with `A`; total reality, `A K ∩ K = 0`, alone does not suffice.
This is the form in which elliptic estimates up to a totally real boundary condition, which reflect
a solution across the boundary, take the boundary condition.
-/

public section

open Module

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **A complex structure exchanging a half-dimensional subspace with its orthogonal complement
anticommutes with the reflection in it.** Let `K` be a subspace of half the dimension of `E` and
`A` a linear map with `A (A v) = -v` mapping `K` into `Kᗮ`. Then
`reflection K (A v) = -A (reflection K v)` for every `v`. -/
theorem reflection_apply_eq_neg_apply_reflection (K : Submodule 𝕜 E) {A : E →ₗ[𝕜] E}
    (hA : ∀ v, A (A v) = -v) (hAK : ∀ v ∈ K, A v ∈ Kᗮ) (hK : finrank 𝕜 E = 2 * finrank 𝕜 K)
    (v : E) : K.reflection (A v) = -A (K.reflection v) := by
  have hinj : Function.Injective A := fun x y h ↦ by
    simpa [hA] using congrArg (fun w ↦ -A w) h
  -- `A` maps `K` onto `Kᗮ`, which has the same dimension, and therefore `Kᗮ` back into `K`.
  have hmap : K.map A = Kᗮ := by
    refine eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 hAK) ?_
    rw [← (K.equivMapOfInjective A hinj).finrank_eq]
    have := K.finrank_add_finrank_orthogonal
    omega
  have hAKo (w : E) (hw : w ∈ Kᗮ) : A w ∈ K := by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (hmap ▸ hw)
    simpa [hA] using K.neg_mem hx
  -- Split `v` into its components in `K` and in `Kᗮ`.
  set a := K.starProjection v
  have ha : a ∈ K := K.starProjection_apply_mem v
  have hb : v - a ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have hv : v = a + (v - a) := (add_sub_cancel a v).symm
  rw [hv, map_add, map_add, map_add, reflection_mem_subspace_eq_self ha,
    reflection_mem_subspace_orthogonalComplement_eq_neg hb,
    reflection_mem_subspace_orthogonalComplement_eq_neg (hAK a ha),
    reflection_mem_subspace_eq_self (hAKo _ hb)]
  simp only [map_add, map_neg]
  abel

end Submodule
