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
# Bounded linear functionals and coordinate norms

A map `f` is bounded by `N : V → ℝ` if `‖f y‖ ≤ C * N y` for all `y`, for some real constant
`C` of either sign. For example, the identity on `ℝ` is bounded by `y ↦ -|y|` with `C = -1`.

On a finite-dimensional vector space over a normed division ring, suppose the linear functionals
bounded by `N` separate points. Then every linear map into a seminormed module with bounded scalar
multiplication is bounded by `N` (`LinearMap.exists_bound_of_forall_exists_ne_zero`). Over any
seminormed ring, for a module with a finite basis `b`, every linear functional is bounded by `N`
if and only if the coordinate map `x ↦ ‖b.equivFun x‖` is bounded by `N`
(`Module.Basis.forall_exists_bound_dual_iff`). Neither result imposes a topology on the domain,
completeness on the scalars, or norm axioms on `N`, so both apply to spectral norms over
incomplete fields.

The scalar case over a normed field is Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*,
§2.3.1, Proposition 2. `LinearMap.exists_bound_of_forall_exists_ne_zero` generalizes William
Coram's `Module.Dual.exists_bound_of_forall_exists_ne_zero` in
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

namespace Module.Basis

/-- For a finite basis `b` of a module over a seminormed ring and any function `N : V → ℝ`, every
linear functional on `V` is bounded by `N` (with some real constant `C` of either sign) if and
only if the coordinate map `x ↦ ‖b.equivFun x‖` is bounded by `N`. No norm axioms or
nonnegativity assumption on `N` are required. -/
theorem forall_exists_bound_dual_iff {R V ι : Type*} [SeminormedRing R]
    [AddCommMonoid V] [Module R V] [Fintype ι] (b : Basis ι R V) (N : V → ℝ) :
    (∀ φ : Module.Dual R V, ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C * N x) ↔
      ∃ C : ℝ, ∀ x, ‖b.equivFun x‖ ≤ C * N x := by
  classical
  constructor
  · intro h
    choose C hC using fun i ↦ h (b.coord i)
    refine ⟨∑ i, C i, fun x ↦ ?_⟩
    rw [Finset.sum_mul]
    have hnonneg (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ C i * N x :=
      (norm_nonneg _).trans (hC i x)
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hnonneg)).mpr fun i ↦
      (hC i x).trans (Finset.single_le_sum hnonneg (Finset.mem_univ i))
  · rintro ⟨C, hC⟩ φ
    refine ⟨(∑ i, ‖φ (b i)‖) * C, fun x ↦ ?_⟩
    have hsingle (i : ι) : b.equivFun.symm (Pi.single i 1) = b i := by
      simp [Module.Basis.equivFun_symm_apply]
    have hφ : ‖φ x‖ ≤ (∑ i, ‖φ (b i)‖) * ‖b.equivFun x‖ := by
      simpa [hsingle] using
        (φ.comp b.equivFun.symm.toLinearMap).norm_pi_apply_le_sum (b.equivFun x)
    rw [mul_assoc]
    exact hφ.trans (mul_le_mul_of_nonneg_left (hC x) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

end Module.Basis
