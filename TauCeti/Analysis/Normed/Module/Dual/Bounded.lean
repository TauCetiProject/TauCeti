/-
Copyright (c) 2026 William Coram. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Coram, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import TauCeti.Analysis.Normed.Operator.RingOpNorm
import TauCeti.RingTheory.Artinian.Module

/-!
# A bounded-functional separation criterion

A map `f` is bounded by `N : V → ℝ` if `‖f y‖ ≤ C * N y` for all `y`, for some real constant
`C` of either sign. For example, the identity on `ℝ` is bounded by `y ↦ -|y|` with `C = -1`.

On a finite-dimensional vector space over a normed division ring, suppose the linear functionals
bounded by `N` separate points. Then every linear map into a seminormed module with bounded scalar
multiplication is bounded by `N`. This requires no topology on the domain or completeness of the
scalars, so it applies to spectral norms over incomplete fields.

The scalar case over a normed field is Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*,
§2.3.1, Proposition 2. This generalizes William Coram's
`Module.Dual.exists_bound_of_forall_exists_ne_zero` in
`PhD/TauCeti/Code/RigidAnalyticGeometry/WeaklyStable.lean` at commit
`eefb3d91f34b27d0bc7822140fa85fecae029884` of <https://github.com/WilliamCoram/PhD>.
-/

public section

namespace LinearMap

/-- If the linear functionals bounded by `N` separate points of a finite-dimensional vector space
over a normed division ring, then every linear map out of that space into a seminormed module with
bounded scalar multiplication is bounded by `N`. This means that some real constant `C` of either
sign satisfies `‖f y‖ ≤ C * N y` for every `y`. No norm axioms on `N` are required. -/
theorem exists_bound_of_forall_exists_ne_zero {K : Type*} [NormedDivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Type*} [SeminormedAddCommGroup E] [Module K E] [IsBoundedSMul K E]
    (f : V →ₗ[K] E) (N : V → ℝ)
    (h : ∀ x : V, x ≠ 0 → ∃ φ : Module.Dual K V,
      (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C * N y) ∧ φ x ≠ 0) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C * N y := by
  classical
  let S := {φ : Module.Dual K V // ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C * N y}
  obtain ⟨t, ht⟩ := exists_finset_ker_pi_eq_bot (fun φ : S ↦ φ.val) fun x hx ↦ by
    obtain ⟨φ, hφ, hne⟩ := h x hx
    exact ⟨⟨φ, hφ⟩, hne⟩
  -- Evaluating at the selected functionals embeds V into a finite product.
  let T : V →ₗ[K] (t → K) := LinearMap.pi fun φ : t ↦ φ.val.val
  obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective ht
  choose C hC using fun φ : t ↦ φ.val.property
  refine ⟨(∑ φ : t, ‖(f.comp g) (Pi.single φ 1)‖) * ∑ φ : t, C φ, fun y ↦ ?_⟩
  -- The products are nonnegative even when the individual constants are negative.
  have hT : ‖T y‖ ≤ (∑ φ : t, C φ) * N y := by
    rw [Finset.sum_mul]
    have hnonneg (φ : t) (_ : φ ∈ Finset.univ) : 0 ≤ C φ * N y :=
      (norm_nonneg _).trans (hC φ y)
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hnonneg)).mpr fun φ ↦
      (hC φ y).trans (Finset.single_le_sum hnonneg (Finset.mem_univ φ))
  have hy : g (T y) = y := LinearMap.congr_fun hg y
  rw [mul_assoc]
  simpa only [comp_apply, hy] using ((f.comp g).norm_pi_apply_le_sum (T y)).trans
    (mul_le_mul_of_nonneg_left hT (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

end LinearMap
