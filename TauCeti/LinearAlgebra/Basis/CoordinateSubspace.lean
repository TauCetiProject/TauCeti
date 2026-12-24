/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Coordinate subspaces of a basis

For a basis `e` of a module `M` indexed by `ι` and a set `s` of indices, the *coordinate subspace*
`span R (e '' s)` consists of the vectors whose coordinates vanish outside `s`. For the basis of
`ι →₀ R` it is `Finsupp.supported R R s`, and for the standard basis of `ι → R` it is
`Pi.spanSubset R s`. Coordinate subspaces meet in the coordinate subspace of the common indices,
the analogue of `Finsupp.supported_inter`. This holds for the spans of the subfamilies of any
linearly independent family (`LinearIndependent.span_image_inter`, in
`TauCeti.LinearAlgebra.LinearIndependent.Basic`).

Restricting the coordinates of a vector to a set `s` of indices is a surjective linear map
`M → (s →₀ R)`, and its kernel is the coordinate subspace of the complement of `s`.

A *monomial* linear map sends each basis vector `e k` into the line of a basis vector `e' (σ k)`
of the target. If it is injective, the preimage of a coordinate subspace is again a coordinate
subspace: the preimage of the span of the `e' j` with `j ∈ s` is the span of the `e k` with
`σ k ∈ s`.

If `a * x = 0` implies `x = 0` in `R`, then `a` can be cancelled: `a • x` is in a coordinate
subspace if and only if `x` is.

## Main results

* `Module.Basis.lsubtypeDomain_comp_repr_surjective`: the restriction of coordinates to a set of
  indices is surjective.
* `Module.Basis.ker_lsubtypeDomain_comp_repr`: its kernel is the coordinate subspace of the
  complement.
* `Module.Basis.smul_mem_span_image_iff`: cancelling a scalar.
* `Module.Basis.comap_span_image_of_apply_mem_span_singleton`: the preimage of a coordinate
  subspace under an injective monomial map is a coordinate subspace.
-/

public section

open Submodule

variable {ι κ R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

namespace Module.Basis

section Coordinates

variable (b : Basis ι R M) (s : Set ι)

/-- The coordinates at the indices in `s` can be prescribed. -/
theorem lsubtypeDomain_comp_repr_surjective :
    Function.Surjective ((Finsupp.lsubtypeDomain s).comp (b.repr : M →ₗ[R] ι →₀ R)) := by
  classical
  intro y
  refine ⟨b.repr.symm y.extendDomain, ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr.apply_symm_apply,
    Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_extendDomain]

/-- The vectors whose coordinates at the indices in `s` vanish are the span of the other basis
vectors. -/
theorem ker_lsubtypeDomain_comp_repr :
    LinearMap.ker ((Finsupp.lsubtypeDomain s).comp (b.repr : M →ₗ[R] ι →₀ R)) =
      span R (b '' sᶜ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_eq_zero_iff',
    b.mem_span_image_iff_repr_eq_zero]
  simp only [Set.notMem_compl_iff]

end Coordinates

/-- If `a` is not a left zero divisor, then the vector `a • x` lies in the span of the basis vectors
`e i` with `i ∈ s` if and only if `x` does. -/
theorem smul_mem_span_image_iff (e : Basis ι R M) {a : R} (ha : a ∈ nonZeroDivisorsLeft R)
    {s : Set ι} {x : M} : a • x ∈ span R (e '' s) ↔ x ∈ span R (e '' s) := by
  refine ⟨fun h ↦ ?_, smul_mem _ a⟩
  rw [e.mem_span_image_iff_repr_eq_zero] at h ⊢
  intro i hi
  have h1 := h i hi
  rw [map_smul, smul_apply, smul_eq_mul] at h1
  exact ha _ h1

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
    have hs := e'.mem_span_image_iff_repr_eq_zero.mp (mem_comap.mp hv)
    have hs₁ := e'.mem_span_image_iff_repr_eq_zero.mp (mem_comap.mp (hle s hv₁))
    have hs₂ := e'.mem_span_image_iff_repr_eq_zero.mp (mem_comap.mp (hle sᶜ hv₂))
    refine e'.repr.injective (Finsupp.ext fun j ↦ ?_)
    by_cases hj : j ∈ s
    · simpa using hs₂ j fun h ↦ h hj
    · have hv' := congrArg (fun x ↦ e'.repr (f x) j) hsplit
      simp only [map_add, add_apply, hs j hj, hs₁ j hj, zero_add] at hv'
      simpa using hv'.symm
  rw [hsplit, (map_eq_zero_iff f hf).mp h₂, add_zero]
  exact hv₁

end Module.Basis
