/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Vectors vanishing on the common kernel of finitely many vectors

Let `p : M → N → R` be a bilinear pairing over a domain `R` with no left kernel, and let `v` be a
finite family in `M`. If `x ∈ M` vanishes at every `y ∈ N` at which all `v i` vanish, then a nonzero
multiple of `x` is in the span of the `v i`
(`LinearMap.exists_smul_mem_span_range_of_forall_eq_zero`). Over a field this says that `x` is in
the span. Over `ℤ` it describes the saturation of a sublattice.
-/

public section

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {p : M →ₗ[R] N →ₗ[R] R} {v : ι → M}

/-- If `x` vanishes wherever `v i` vanishes for all `i` in a finite set `s`, then a nonzero multiple
of `x` is in the span of these `v i`. -/
theorem exists_smul_mem_span_image_of_forall_eq_zero (hp : Function.Injective p) (s : Finset ι)
    {x : M} (hx : ∀ y, (∀ i ∈ s, p (v i) y = 0) → p x y = 0) :
    ∃ m : R, m ≠ 0 ∧ m • x ∈ Submodule.span R (v '' s) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have h : x = 0 := hp (LinearMap.ext fun y ↦ by simpa using hx y (by simp))
    exact ⟨1, one_ne_zero, by simp [h]⟩
  | insert i s _ ih =>
    have hle : Submodule.span R (v '' s) ≤ Submodule.span R (v '' ↑(insert i s)) :=
      Submodule.span_mono (Set.image_mono (by simp))
    by_cases h : ∀ y, (∀ j ∈ s, p (v j) y = 0) → p (v i) y = 0
    · obtain ⟨m, hm, hmx⟩ := ih fun y hy ↦
        hx y ((Finset.forall_mem_insert _ _ _).mpr ⟨h y hy, hy⟩)
      exact ⟨m, hm, hle hmx⟩
    · push Not at h
      obtain ⟨y, hy, ha⟩ := h
      -- subtract a multiple of `v i` from a multiple of `x`, so that the difference vanishes at `y`
      obtain ⟨m, hm, hmx⟩ := ih (x := p (v i) y • x - p x y • v i) fun z hz ↦ by
        have h := hx (p (v i) y • z - p (v i) z • y) ((Finset.forall_mem_insert _ _ _).mpr
          ⟨by simp [mul_comm], fun j hj ↦ by simp [hz j hj, hy j hj]⟩)
        simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply,
          LinearMap.smul_apply] at h ⊢
        linear_combination h
      refine ⟨m * p (v i) y, mul_ne_zero hm ha, ?_⟩
      have h : (m * p (v i) y) • x =
          m • (p (v i) y • x - p x y • v i) + (m * p x y) • v i := by module
      rw [h]
      exact add_mem (hle hmx) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩))

/-- If `x` vanishes wherever all members of a finite family `v` vanish, then a nonzero multiple of
`x` is in the span of the family. -/
theorem exists_smul_mem_span_range_of_forall_eq_zero [Finite ι] (hp : Function.Injective p) {x : M}
    (hx : ∀ y, (∀ i, p (v i) y = 0) → p x y = 0) :
    ∃ m : R, m ≠ 0 ∧ m • x ∈ Submodule.span R (Set.range v) := by
  have := Fintype.ofFinite ι
  simpa using exists_smul_mem_span_image_of_forall_eq_zero hp Finset.univ (x := x) (v := v)
    fun y hy ↦ hx y fun i ↦ hy i (Finset.mem_univ i)

end LinearMap
