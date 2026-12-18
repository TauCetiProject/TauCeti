/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Coordinate subspaces of a basis

For a basis `e` of a module `M` indexed by `ι` and a set `s` of indices, the *coordinate subspace*
`span R (e '' s)` consists of the vectors whose coordinates vanish outside `s`. For the basis of
`ι →₀ R` it is `Finsupp.supported R R s`, and for the standard basis of `ι → R` it is
`Pi.spanSubset R s`. Coordinate subspaces meet in the coordinate subspace of the common indices,
the analogue of `Finsupp.supported_inter`, and this holds for the spans of the subfamilies of any
linearly independent family.

A *monomial* linear map sends each basis vector `e k` into the line of a basis vector `e' (σ k)`
of the target. If it is injective, the preimage of a coordinate subspace is again a coordinate
subspace: the preimage of the span of the `e' j` with `j ∈ s` is the span of the `e k` with
`σ k ∈ s`.

## Main results

* `LinearIndependent.span_image_inter`: coordinate subspaces meet in the coordinate subspace of
  the common indices.
* `Module.Basis.comap_span_image_of_apply_mem_span_singleton`: the preimage of a coordinate
  subspace under an injective monomial map is a coordinate subspace.
-/

public section

open Submodule

variable {ι κ R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **Coordinate subspaces meet in the coordinate subspace of the common indices**: for a linearly
independent family `v`, the span of the `v i` with `i ∈ s ∩ t` is the intersection of the spans of
the `v i` with `i ∈ s` and of those with `i ∈ t`. This is the analogue of
`Finsupp.supported_inter`. -/
theorem LinearIndependent.span_image_inter {v : ι → M} (hv : LinearIndependent R v)
    (s t : Set ι) : span R (v '' (s ∩ t)) = span R (v '' s) ⊓ span R (v '' t) := by
  refine le_antisymm (le_inf (span_mono (Set.image_mono Set.inter_subset_left))
    (span_mono (Set.image_mono Set.inter_subset_right))) fun x ⟨hs, ht⟩ ↦ ?_
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp hs
  obtain ⟨l', hl', h⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp ht
  -- Both supports carry the same coefficients, by linear independence.
  rw [← hv h] at hl
  exact (Finsupp.mem_span_image_iff_linearCombination R).mpr
    ⟨l', (Finsupp.supported_inter s t).ge ⟨hl, hl'⟩, h⟩

namespace Module.Basis

/-- **Preimages of coordinate subspaces under injective monomial maps.** If an injective linear map
`f` sends each basis vector `e k` into the line of `e' (σ k)`, then the preimage under `f` of the
span of the `e' j` with `j ∈ s` is the span of the `e k` with `σ k ∈ s`. -/
theorem comap_span_image_of_apply_mem_span_singleton (e : Basis ι R M) (e' : Basis κ R N)
    {f : M →ₗ[R] N} (hf : Function.Injective f) {σ : ι → κ} (h : ∀ k, f (e k) ∈ R ∙ e' (σ k))
    (s : Set κ) : (span R (e' '' s)).comap f = span R (e '' (σ ⁻¹' s)) := by
  classical
  have hle (t : Set κ) : span R (e '' (σ ⁻¹' t)) ≤ (span R (e' '' t)).comap f :=
    span_le.mpr <| Set.image_subset_iff.mpr fun k hk ↦
      (span_singleton_le_iff_mem (e' (σ k)) _).mpr (subset_span (Set.mem_image_of_mem e' hk))
        (h k)
  refine le_antisymm (fun v hv ↦ ?_) (hle s)
  -- Split `v` into its parts on the `e k` with `σ k ∈ s` and on those with `σ k ∉ s`.
  have hv₁ : e.repr.symm ((e.repr v).filter (σ · ∈ s)) ∈ span R (e '' (σ ⁻¹' s)) := by
    rw [e.mem_span_image, LinearEquiv.apply_symm_apply, Finsupp.support_filter]
    exact fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hv₂ : e.repr.symm ((e.repr v).filter (σ · ∉ s)) ∈ span R (e '' (σ ⁻¹' sᶜ)) := by
    rw [e.mem_span_image, LinearEquiv.apply_symm_apply, Finsupp.support_filter]
    exact fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hsplit : v = e.repr.symm ((e.repr v).filter (σ · ∈ s)) +
      e.repr.symm ((e.repr v).filter (σ · ∉ s)) := by
    rw [← map_add, Finsupp.filter_add_filter_not, LinearEquiv.symm_apply_apply]
  -- The image of the second part has no coordinate inside `s` and none outside `s`.
  have h₂ : f (e.repr.symm ((e.repr v).filter (σ · ∉ s))) = 0 := by
    have hs := e'.mem_span_image.mp (mem_comap.mp hv)
    have hs₁ := e'.mem_span_image.mp (mem_comap.mp (hle s hv₁))
    have hs₂ := e'.mem_span_image.mp (mem_comap.mp (hle sᶜ hv₂))
    refine e'.repr.injective (Finsupp.ext fun j ↦ ?_)
    by_cases hj : j ∈ s
    · simpa using Finsupp.notMem_support_iff.mp fun hj' ↦ hs₂ hj' hj
    · have hv' := congrArg (fun x ↦ e'.repr (f x) j) hsplit
      simp only [map_add, add_apply, Finsupp.notMem_support_iff.mp fun h ↦ hj (hs h),
        Finsupp.notMem_support_iff.mp fun h ↦ hj (hs₁ h), zero_add] at hv'
      simpa using hv'.symm
  rw [hsplit, (map_eq_zero_iff f hf).mp h₂, add_zero]
  exact hv₁

end Module.Basis
