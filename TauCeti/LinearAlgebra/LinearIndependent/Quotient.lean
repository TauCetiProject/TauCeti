/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Independent families modulo the span of a subfamily

Let `v : ι → M` be linearly independent on a set `A` of indices and let `s ⊆ A`. A linear map
`φ : M → M'` whose kernel lies in the span of `v '' s`, for instance the quotient map
`M → M ⧸ span (v '' s)`, sends the remaining vectors `v j`, `j ∈ A \ s`, to a linearly independent
family (`LinearIndepOn.comp_sdiff_of_ker_le_span`). If moreover `v '' A` spans `M` and `φ` is
onto, their images span `M'` (`Submodule.span_image_comp_sdiff_eq_top`). So the images of the
vectors of a basis outside a subfamily form a basis of the quotient by the span of that subfamily.

Over `ℤ` this is how a sublattice spanned by part of a lattice basis has a free quotient lattice,
with an explicit basis.

## Main results

* `LinearIndepOn.comp_sdiff_of_ker_le_span`: the images of the remaining vectors are independent.
* `Submodule.span_image_comp_sdiff_eq_top`: the images of the remaining vectors span.
-/

public section

open Set Submodule

variable {R M M' ι : Type*} {v : ι → M} {s A : Set ι}

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {φ : M →ₗ[R] M'}

/-- Let `v` be linearly independent on `A` and `s ⊆ A`. A linear map whose kernel lies in the span
of `v '' s` is injective on the span of the remaining vectors: their images `φ (v j)`,
`j ∈ A \ s`, are linearly independent. -/
theorem LinearIndepOn.comp_sdiff_of_ker_le_span (hv : LinearIndepOn R v A) (hsA : s ⊆ A)
    (hφ : LinearMap.ker φ ≤ span R (v '' s)) : LinearIndepOn R (φ ∘ v) (A \ s) := by
  -- The remaining vectors are independent, and their span meets the span of `v '' s`, which
  -- contains the kernel of `φ`, only in `0`.
  obtain ⟨-, hli, hdj⟩ := (linearIndepOn_union_iff (s := s) (t := A \ s) disjoint_sdiff_right).1
    (by rwa [union_sdiff_cancel hsA])
  exact hli.map_injOn φ (LinearMap.injOn_of_disjoint_ker le_rfl (hdj.symm.mono_right hφ))

end Ring

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  {φ : M →ₗ[R] M'}

/-- If `v '' A` spans `M` and the onto linear map `φ` kills `v j` for `j ∈ s`, the images of the
remaining vectors `φ (v j)`, `j ∈ A \ s`, span `M'`. -/
theorem Submodule.span_image_comp_sdiff_eq_top (hA : span R (v '' A) = ⊤)
    (hφ : Function.Surjective φ) (hφs : ∀ j ∈ s, φ (v j) = 0) :
    span R ((φ ∘ v) '' (A \ s)) = ⊤ := by
  have htop : span R ((φ ∘ v) '' A) = ⊤ := by
    rw [image_comp, ← map_span, hA, map_top, LinearMap.range_eq_top.2 hφ]
  refine eq_top_iff.2 (htop.ge.trans (span_le.2 ?_))
  rintro _ ⟨j, hj, rfl⟩
  by_cases hjs : j ∈ s
  · simp [hφs j hjs]
  · exact subset_span ⟨j, ⟨hj, hjs⟩, rfl⟩

end Semiring
