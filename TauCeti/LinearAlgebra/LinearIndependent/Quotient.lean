/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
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
with an explicit basis. For a basis indexed by `Fin (n + 1)` and the line spanned by its first
vector, the images of the other vectors form a basis indexed by `Fin n`
(`Module.Basis.exists_basis_apply_eq_apply_succ`).

## Main results

* `LinearIndepOn.comp_sdiff_of_ker_le_span`: the images of the remaining vectors are independent.
* `Submodule.span_image_comp_sdiff_eq_top`: the images of the remaining vectors span.
* `Module.Basis.mapOfKerEqSpan`: the projected basis retains the coordinates outside the kernel,
  as given by `Module.Basis.mapOfKerEqSpan_repr`.
* `Module.Basis.exists_basis_apply_eq_apply_succ`: modulo the line of the first vector of a basis,
  the images of the other vectors form a basis.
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

namespace Module.Basis

variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (b : Basis ι R M) {f : M →ₗ[R] M'} (hf : Function.Surjective f)
  (hker : LinearMap.ker f = span R (b '' sᶜ))

/-- The basis obtained by projecting along the span of the vectors indexed outside `s`. -/
noncomputable def mapOfKerEqSpan : Basis s R M' := by
  have hi := (b.linearIndepOn univ).comp_sdiff_of_ker_le_span (subset_univ _) hker.le
  have ht := span_image_comp_sdiff_eq_top (v := ⇑b) (A := univ) (s := sᶜ)
    (by rw [image_univ, b.span_eq]) hf fun i hi ↦
      LinearMap.mem_ker.mp (hker.symm ▸ subset_span (mem_image_of_mem _ hi))
  rw [← compl_eq_univ_sdiff, compl_compl] at hi ht
  rw [image_eq_range] at ht
  exact Basis.mk hi ht.ge

/-- Projected basis vectors are the images of the retained basis vectors. -/
@[simp] theorem mapOfKerEqSpan_apply (i : s) : b.mapOfKerEqSpan hf hker i = f (b i) := by
  simp only [mapOfKerEqSpan, Basis.mk_apply, Function.comp_apply]

/-- Projecting discards the coordinates in the kernel and leaves all others unchanged. -/
@[simp] theorem mapOfKerEqSpan_repr (x : M) (i : s) :
    (b.mapOfKerEqSpan hf hker).repr (f x) i = b.repr x i.val := by
  classical
  suffices ((b.mapOfKerEqSpan hf hker).coord i).comp f = b.coord i.val by
    simpa only [LinearMap.comp_apply, coord_apply] using DFunLike.congr_fun this x
  refine b.ext fun j ↦ ?_
  rw [LinearMap.comp_apply, coord_apply, coord_apply]
  by_cases hj : j ∈ s
  · rw [← b.mapOfKerEqSpan_apply hf hker ⟨j, hj⟩]
    simp only [repr_self, Finsupp.single_apply, Subtype.ext_iff]
  have hz : f (b j) = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact subset_span (mem_image_of_mem _ hj)
  simp [hz, ne_of_mem_of_not_mem i.property hj]

end Module.Basis

/-- **A basis modulo the line of its first vector.** Let `b` be a basis of `M` indexed by
`Fin (n + 1)` and `φ : M →ₗ[R] M'` an onto linear map whose kernel is the line spanned by `b 0`,
for instance the quotient map by that line. Then the images `φ (b (k + 1))` form a basis of `M'`. -/
theorem Module.Basis.exists_basis_apply_eq_apply_succ {R M M' : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {n : ℕ} (b : Basis (Fin (n + 1)) R M)
    {φ : M →ₗ[R] M'} (hφ : LinearMap.ker φ = R ∙ b 0) (hφs : Function.Surjective φ) :
    ∃ b' : Basis (Fin n) R M', ∀ k, b' k = φ (b k.succ) := by
  have hli := (b.linearIndependent.linearIndepOn (s := univ)).comp_sdiff_of_ker_le_span
    (subset_univ {0}) (by rw [hφ, image_singleton])
  rw [← compl_eq_univ_sdiff, ← Fin.range_succ] at hli
  have hsp := span_image_comp_sdiff_eq_top (v := ⇑b) (s := {0}) (A := univ)
    (by rw [image_univ, b.span_eq]) hφs fun l hl ↦ by
      rw [mem_singleton_iff.1 hl, ← LinearMap.mem_ker, hφ]
      exact mem_span_singleton_self _
  rw [← compl_eq_univ_sdiff, ← Fin.range_succ, ← range_comp] at hsp
  exact ⟨Basis.mk ((linearIndepOn_range_iff (Fin.succ_injective n) _).1 hli) hsp.ge,
    fun k ↦ Basis.mk_apply _ _ k⟩

