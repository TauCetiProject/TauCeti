/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Regularizing a degenerate bilinear form

Let `B` be a bilinear form on a vector space `V` over an ordered field, let `g` be a positive
definite form and let `z` be a finite family of vectors. The regularization of `B` is the form

`B_z (v, w) = B (v, w) + ∑ i, g (z i, v) g (z i, w)`.

If `B` is alternating and the `z i` lie in its kernel, then `B_z` is injective, as a map from `V` to
its dual, exactly when the `z i` span the kernel of `B`. Moreover, if a linear form `α` vanishes on
the `z i`, then a solution `v` of `B_z (v, ·) = α` also solves `B (v, ·) = α`, and it is orthogonal
to every `z i`. So the regularization replaces an equation for a degenerate form by one for an
injective form, without a choice of a complement of the kernel. The `z i` need not be linearly
independent, `g` need not be symmetric, and `V` need not be finite-dimensional.

## Main definitions

* `LinearMap.BilinForm.regularize`: the regularization of `B` by `g` and `z`.

## Main results

* `LinearMap.BilinForm.injective_regularize_iff`: for vectors `z i` in the kernel of an alternating
  form, the regularization is injective exactly when they span the kernel.
* `LinearMap.BilinForm.apply_eq_of_regularize_apply_eq`: solutions for the regularization are
  solutions for the form, orthogonal to the `z i`.
-/

public section

namespace LinearMap.BilinForm

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The regularization `B (v, w) + ∑ i, g (z i, v) g (z i, w)` of a bilinear form `B` by a bilinear
form `g` and a finite family of vectors `z`. -/
def regularize (B g : LinearMap.BilinForm K V) (z : ι → V) : LinearMap.BilinForm K V :=
  B + ∑ i, linMulLin (g (z i)) (g (z i))

variable {B g : LinearMap.BilinForm K V} {z : ι → V}

theorem regularize_apply (B g : LinearMap.BilinForm K V) (z : ι → V) (v w : V) :
    B.regularize g z v w = B v w + ∑ i, g (z i) v * g (z i) w := by
  simp [regularize]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- If `∑ i, g (z i, v) g (z i, z j) = 0` for every `j`, then `v` is orthogonal to every `z i`. -/
private theorem forall_apply_eq_zero (hg : ∀ v ≠ 0, 0 < g v v) {v : V}
    (h : ∀ j, ∑ i, g (z i) v * g (z i) (z j) = 0) (i : ι) : g (z i) v = 0 := by
  -- The combination `u = ∑ i, g (z i, v) z i` is orthogonal to itself, so it vanishes.
  set u := ∑ i, g (z i) v • z i
  have hu (w : V) : g u w = ∑ i, g (z i) v * g (z i) w := by simp [u, map_sum]
  have hu0 : u = 0 := by
    by_contra hne
    refine (hg u hne).ne' ((map_sum (g u) _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [map_smul, hu, h, smul_zero]
  have hs : ∑ i, g (z i) v * g (z i) v = 0 := by rw [← hu, hu0, map_zero, LinearMap.zero_apply]
  exact (Finset.sum_mul_self_eq_zero_iff _ _).1 hs i (Finset.mem_univ i)

/-- If the vectors `z i` span a subspace containing the kernel of an alternating form, its
regularization is injective. -/
theorem injective_regularize (hB : B.IsAlt) (hg : ∀ v ≠ 0, 0 < g v v)
    (hker : LinearMap.ker B ≤ Submodule.span K (Set.range z)) :
    Function.Injective (B.regularize g z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hv' (w : V) : B v w + ∑ i, g (z i) v * g (z i) w = 0 := by
    rw [← regularize_apply, hv, LinearMap.zero_apply]
  have hz (i : ι) : g (z i) v = 0 :=
    (Finset.sum_mul_self_eq_zero_iff _ _).1 (by simpa [hB.self_eq_zero] using hv' v) i
      (Finset.mem_univ i)
  have hBv : B v = 0 := LinearMap.ext fun w ↦ by simpa [hz] using hv' w
  by_contra hne
  refine (hg v hne).ne' (LinearMap.eqOn_span (f := g.flip v) (g := 0) ?_ (hker hBv))
  rintro _ ⟨i, rfl⟩
  exact hz i

/-- If the vectors `z i` lie in the kernel of a form whose regularization is injective, they span
the kernel. -/
theorem ker_le_span_of_injective_regularize (hg : ∀ v ≠ 0, 0 < g v v) (hz : ∀ i, B (z i) = 0)
    (hinj : Function.Injective (B.regularize g z)) :
    LinearMap.ker B ≤ Submodule.span K (Set.range z) := by
  intro v hv
  set D := Submodule.span K (Set.range z)
  have : FiniteDimensional K D := FiniteDimensional.span_of_finite K (Set.finite_range z)
  have hzD (i : ι) : z i ∈ D := Submodule.subset_span (Set.mem_range_self i)
  -- `T w = ∑ i, g (z i, w) z i` maps `V` to the span `D`, and its restriction to `D` is injective.
  let T : V →ₗ[K] D := ∑ i, (g (z i)).smulRight ⟨z i, hzD i⟩
  have hT (w : V) : (T w : V) = ∑ i, g (z i) w • z i := by simp [T]
  have hTg {w : V} (hw : T w = 0) (i : ι) : g (z i) w = 0 := by
    refine forall_apply_eq_zero hg (fun j ↦ ?_) i
    have h := congrArg (fun u : D ↦ g (u : V) (z j)) hw
    simpa [hT, map_sum] using h
  have hker {w : V} (hw : B w = 0) (hTw : T w = 0) : w = 0 :=
    hinj (LinearMap.ext fun u ↦ by simp [regularize_apply, hw, hTg hTw])
  have hBD (d : D) : B d = 0 :=
    (Submodule.span_le.2 (Set.range_subset_iff.2 hz) : D ≤ LinearMap.ker B) d.property
  have hinjD : Function.Injective (T ∘ₗ D.subtype) := (injective_iff_map_eq_zero _).2 fun d hd ↦
    Subtype.ext (hker (hBD d) hd)
  -- So some `d ∈ D` has the same image as `v`, and `v = d`.
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.1 hinjD (T v)
  have h : v - d = 0 := hker (by rw [map_sub, LinearMap.mem_ker.1 hv, hBD, sub_zero])
    (by rw [map_sub, sub_eq_zero]; exact hd.symm)
  exact sub_eq_zero.1 h ▸ d.property

/-- **When the regularization is injective.** For vectors `z i` in the kernel of an alternating form
`B`, the regularization of `B` is injective exactly when the `z i` span the kernel. -/
theorem injective_regularize_iff (hB : B.IsAlt) (hg : ∀ v ≠ 0, 0 < g v v) (hz : ∀ i, B (z i) = 0) :
    Function.Injective (B.regularize g z) ↔ Submodule.span K (Set.range z) = LinearMap.ker B :=
  ⟨fun h ↦ (Submodule.span_le.2 (Set.range_subset_iff.2 hz)).antisymm
    (ker_le_span_of_injective_regularize hg hz h), fun h ↦ injective_regularize hB hg h.ge⟩

/-- **Solving against a degenerate form.** Let `z i` be vectors in the kernel of a reflexive form
`B`, and let `α` be a linear form which vanishes on them. A solution `v` of
`B.regularize g z v = α` satisfies `B v = α` and is orthogonal to every `z i`. -/
theorem apply_eq_of_regularize_apply_eq (hB : B.IsRefl) (hg : ∀ v ≠ 0, 0 < g v v)
    (hz : ∀ i, B (z i) = 0) {α : V →ₗ[K] K} (hα : ∀ i, α (z i) = 0) {v : V}
    (hv : B.regularize g z v = α) : B v = α ∧ ∀ i, g (z i) v = 0 := by
  have h0 : ∀ i, g (z i) v = 0 := forall_apply_eq_zero hg fun j ↦ by
    have hj : B v (z j) = 0 := hB _ _ (by simp [hz])
    have h := regularize_apply B g z v (z j)
    rwa [hv, hα, hj, zero_add, eq_comm] at h
  exact ⟨by rw [← hv]; ext w; simp [regularize_apply, h0], h0⟩

end LinearMap.BilinForm
