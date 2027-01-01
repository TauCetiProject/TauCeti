/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Symmetry of one linear map relative to another

Let `V` be a complex vector space, `H` a complex inner product space and `S, T : V → H` linear maps.
This file shows that `⟪S v, T w⟫ = ⟪T v, S w⟫` for all `v` and `w` if and only if `⟪S v, T v⟫` is
real for every `v` (`LinearMap.forall_inner_eq_inner_iff_forall_im_inner_eq_zero`). For `V = H` and
`T = id` this is Mathlib's `LinearMap.isSymmetric_iff_inner_map_self_real`. The relative form
applies to an operator `A` on a space `V` of smooth functions or sections, with no inner product
of its own, mapped to an `L²` space by `T`: with `S = T ∘ A` it says that `A` is formally
self-adjoint as soon as its quadratic form is real.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

/-- **Polarization for a pair of maps.** Two linear maps `S` and `T` from a complex vector space to
a complex inner product space satisfy `⟪S v, T w⟫ = ⟪T v, S w⟫` for all `v` and `w` if and only if
`⟪S v, T v⟫` is real for every `v`. -/
theorem forall_inner_eq_inner_iff_forall_im_inner_eq_zero {V H : Type*} [AddCommGroup V]
    [Module ℂ V] [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] {S T : V →ₗ[ℂ] H} :
    (∀ v w, ⟪S v, T w⟫_ℂ = ⟪T v, S w⟫_ℂ) ↔ ∀ v, (⟪S v, T v⟫_ℂ).im = 0 := by
  refine ⟨fun h v ↦ Complex.conj_eq_iff_im.1 (by rw [inner_conj_symm, h]), fun h v w ↦ ?_⟩
  have key (a : V) : ⟪S a, T a⟫_ℂ - ⟪T a, S a⟫_ℂ = 0 := by
    rw [← inner_conj_symm (T a), Complex.conj_eq_iff_im.2 (h a), sub_self]
  -- Compare the diagonal values at `v + w` and `v + i w`.
  have h₁ := key (v + w)
  have h₂ := key (v + Complex.I • w)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I] at h₁ h₂
  linear_combination (1 / 2 : ℂ) * h₁ - (Complex.I / 2) * h₂ - (1 / 2 - Complex.I / 2) * key v
    - (1 / 2 - Complex.I / 2) * key w
    + ((⟪S v, T w⟫_ℂ - ⟪S w, T v⟫_ℂ + ⟪T w, S v⟫_ℂ - ⟪T v, S w⟫_ℂ) / 2 -
      Complex.I / 2 * (⟪S w, T w⟫_ℂ - ⟪T w, S w⟫_ℂ)) * Complex.I_sq

end LinearMap
