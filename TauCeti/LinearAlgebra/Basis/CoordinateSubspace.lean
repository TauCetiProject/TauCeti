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

For a predicate `p` on the indices, `Module.Basis.restrictProj` is the projection of `M` onto the
coordinate subspace of `{i | p i}` that replaces the other coordinates by zero, the analogue of
`TauCeti.restrictProj` for a product. For a function `w` on the indices, the projections for the
predicates `w i = j` are the components of the grading in which `e i` has degree `w i`.

## Main definitions

* `Module.Basis.restrictProj`: the projection onto a coordinate subspace.

## Main results

* `Module.Basis.lsubtypeDomain_comp_repr_surjective`: the restriction of coordinates to a set of
  indices is surjective.
* `Module.Basis.ker_lsubtypeDomain_comp_repr`: its kernel is the coordinate subspace of the
  complement.
* `Module.Basis.smul_mem_span_image_iff`: cancelling a scalar.
* `Module.Basis.comap_span_image_of_apply_mem_span_singleton`: the preimage of a coordinate
  subspace under an injective monomial map is a coordinate subspace.
* `Module.Basis.repr_restrictProj`: the coordinates of a projection.
* `Module.Basis.range_restrictProj`: the range of the projection is the coordinate subspace.
* `Module.Basis.span_image_inf_span_range_smul`: a coordinate subspace meets the span of rescaled
  basis vectors `a i • e i` in the span of those with index in the given set.
* `Module.Basis.restrictProj_pow_apply_of_shift`: the projections to the degrees and the powers of
  an operator that shifts the degree by a constant.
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

section Projection

variable (e : Basis ι R M) (p : ι → Prop) [DecidablePred p]

/-- The projection onto the span of the `e i` with `p i`, which keeps the coordinates at these
indices and replaces the others by zero. In coordinates it is `Finsupp.restrictDom`. -/
noncomputable def restrictProj : M →ₗ[R] M :=
  e.repr.symm.toLinearMap ∘ₗ (Finsupp.supported R R {i | p i}).subtype ∘ₗ
    Finsupp.restrictDom R R {i | p i} ∘ₗ e.repr.toLinearMap

/-- The coordinates of a projection, as a finitely supported function. -/
theorem repr_restrictProj_eq_filter (x : M) :
    e.repr (e.restrictProj p x) = (e.repr x).filter p := by
  simp only [restrictProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, subtype_apply, Finsupp.restrictDom_apply, Set.mem_ofPred_eq]

@[simp]
theorem repr_restrictProj (x : M) (i : ι) :
    e.repr (e.restrictProj p x) i = if p i then e.repr x i else 0 := by
  rw [repr_restrictProj_eq_filter, Finsupp.filter_apply]

variable {p}

theorem restrictProj_mem (x : M) : e.restrictProj p x ∈ span R (e '' {i | p i}) := by
  refine e.mem_span_image.2 fun i hi ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, repr_restrictProj] at hi
  exact (ite_ne_right_iff.1 hi).1

variable {e}

/-- The projection fixes the vectors of its coordinate subspace. -/
theorem restrictProj_eq_self_of_mem {x : M} (hx : x ∈ span R (e '' {i | p i})) :
    e.restrictProj p x = x := by
  refine e.repr.injective ?_
  rw [repr_restrictProj_eq_filter, Finsupp.filter_eq_self_iff]
  exact fun i hi ↦ e.mem_span_image.1 hx (Finsupp.mem_support_iff.2 hi)

/-- The projection kills the coordinate subspaces of indices that do not satisfy `p`. -/
theorem restrictProj_eq_zero_of_mem {q : ι → Prop} (hpq : ∀ i, q i → ¬ p i) {x : M}
    (hx : x ∈ span R (e '' {i | q i})) : e.restrictProj p x = 0 := by
  refine e.repr.injective ?_
  rw [repr_restrictProj_eq_filter, map_zero, Finsupp.filter_eq_zero_iff]
  intro i hi
  by_contra h0
  exact hpq i (e.mem_span_image.1 hx (Finsupp.mem_support_iff.2 h0)) hi

variable (e p) in
@[simp]
theorem restrictProj_basis (i : ι) : e.restrictProj p (e i) = if p i then e i else 0 := by
  split_ifs with hi
  · exact restrictProj_eq_self_of_mem (subset_span ⟨i, hi, rfl⟩)
  · exact restrictProj_eq_zero_of_mem (q := fun k ↦ ¬ p k) (fun _ h ↦ h)
      (subset_span ⟨i, hi, rfl⟩)

/-- On the vectors of degree `m`, the projection to degree `j` is the identity if `m = j` and zero
otherwise. -/
theorem restrictProj_eq_ite_of_mem {κ : Type*} [DecidableEq κ] {w : ι → κ} {m : κ} (j : κ) {x : M}
    (hx : x ∈ span R (e '' {i | w i = m})) :
    e.restrictProj (fun i ↦ w i = j) x = if m = j then x else 0 := by
  split_ifs with hmj
  · subst hmj
    exact restrictProj_eq_self_of_mem hx
  · exact restrictProj_eq_zero_of_mem (fun i hi hij ↦ hmj (hi.symm.trans hij)) hx

/-- If an operator shifts the degree of the basis vectors by `d`, then the component of degree
`j + d` of the image of `x` is the image of the component of degree `j` of `x`. -/
theorem restrictProj_apply_of_shift {κ : Type*} [DecidableEq κ] [Add κ] [IsRightCancelAdd κ]
    {w : ι → κ} {A : Module.End R M} {d : κ}
    (hA : ∀ i, A (e i) ∈ span R (e '' {k | w k = w i + d})) (j : κ) (x : M) :
    e.restrictProj (fun i ↦ w i = j + d) (A x) = A (e.restrictProj (fun i ↦ w i = j) x) := by
  suffices heq : e.restrictProj (fun i ↦ w i = j + d) ∘ₗ A =
      A ∘ₗ e.restrictProj (fun i ↦ w i = j) from LinearMap.congr_fun heq x
  refine e.ext fun i ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictProj_basis,
    restrictProj_eq_ite_of_mem _ (hA i)]
  by_cases hi : w i = j
  · rw [ite_eq_left hi, ite_eq_left (by rw [hi])]
  · rw [ite_eq_right hi, ite_eq_right fun h ↦ hi (add_right_cancel h), map_zero]

/-- If an operator `A` shifts the degree of the basis vectors by `d`, then the component of degree
`j + m • d` of `Aᵐ x` is the image under `Aᵐ` of the component of degree `j` of `x`. -/
theorem restrictProj_pow_apply_of_shift {κ : Type*} [DecidableEq κ] [AddMonoid κ]
    [IsRightCancelAdd κ] {w : ι → κ} {A : Module.End R M} {d : κ}
    (hA : ∀ i, A (e i) ∈ span R (e '' {k | w k = w i + d})) (j : κ) (m : ℕ) (x : M) :
    e.restrictProj (fun i ↦ w i = j + m • d) ((A ^ m) x) =
      (A ^ m) (e.restrictProj (fun i ↦ w i = j) x) := by
  induction m with
  | zero => simp only [zero_nsmul, add_zero, pow_zero, one_apply_eq_self]
  | succ m ih =>
    simp only [succ_nsmul, ← add_assoc, pow_succ', mul_apply_eq_comp]
    rw [restrictProj_apply_of_shift hA, ih]

variable (e p) in
/-- The range of the projection is the coordinate subspace. -/
theorem range_restrictProj : LinearMap.range (e.restrictProj p) = span R (e '' {i | p i}) := by
  refine le_antisymm ?_ fun x hx ↦ LinearMap.mem_range.2 ⟨x, restrictProj_eq_self_of_mem hx⟩
  rw [LinearMap.range_le_iff_comap, eq_top_iff]
  exact fun x _ ↦ mem_comap.2 (e.restrictProj_mem x)

/-- The span of the basis vectors indexed by `s` meets the span of all the rescaled basis vectors
`a i • e i` in the span of the rescaled vectors indexed by `s`. -/
theorem span_image_inf_span_range_smul (e : Basis ι R M) (s : Set ι) (a : ι → R) :
    span R (e '' s) ⊓ span R (Set.range fun i ↦ a i • e i) =
      span R ((fun i ↦ a i • e i) '' s) := by
  classical
  -- the projection onto the coordinates in `s` maps each generator to itself or `0`
  have hle : span R (Set.range fun i ↦ a i • e i) ≤
      (span R ((fun i ↦ a i • e i) '' s)).comap (e.restrictProj (· ∈ s)) := by
    rw [span_le, Set.range_subset_iff]
    intro i
    rw [SetLike.mem_coe, mem_comap, map_smul, restrictProj_basis]
    split_ifs with hi
    · exact subset_span ⟨i, hi, rfl⟩
    · simp
  apply le_antisymm
  · intro x hx
    rw [mem_inf] at hx
    rw [← restrictProj_eq_self_of_mem (p := (· ∈ s)) hx.1]
    exact hle hx.2
  · refine le_inf (span_le.2 ?_) (span_mono (Set.image_subset_range _ _))
    rintro _ ⟨i, hi, rfl⟩
    exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)

end Projection

end Module.Basis
