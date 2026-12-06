/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Numerics.Interval.Expression
public import TauCeti.Numerics.Interval.Matrix

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Numerics.Interval.MeanValue

/-!
# Interval Newton test for systems

Let `f : ℝⁿ → ℝⁿ` be continuously differentiable on an open set containing a box `X`, let every
Jacobian entry `∂ⱼ fᵢ` on `X` lie in the interval `J i j`, let every real matrix of `J` be
nonsingular, and let `x ∈ X`. The interval Newton set `N = {x - M⁻¹ f x | M ∈ J}` encloses the
zeros of `f` in `X`:
* every zero of `f` in `X` lies in `N`;
* if `N ⊆ X`, then `f` has exactly one zero in `X`;
* if `N` is disjoint from `X`, then `f` has no zero in `X`.

The enclosure and the uniqueness follow from the interval mean value theorem
`TauCeti.exists_mem_intervalMatrix_eq_add_mulVec`. For existence, let `A` be the averaged Jacobian
of `TauCeti.exists_continuousOn_mem_intervalMatrix_eq_add_mulVec` with base point `x`, which is
continuous on `X` with values in `J`. If `N ⊆ X`, then `y ↦ x - (A y)⁻¹ f x` maps `X` into itself,
so Brouwer's fixed point theorem gives `y ∈ X` with `y - x = -(A y)⁻¹ f x`, that is,
`f y = f x + A y (y - x) = 0`.

## Main definitions

* `TauCeti.intervalNewtonSet`: the interval Newton set `{x - M⁻¹ f x | M ∈ J}`, with membership
  `TauCeti.mem_intervalNewtonSet`.

## Main results

* `TauCeti.intervalNewton`: zero enclosure, existence and uniqueness under inclusion in `X`, and
  zero exclusion under disjointness from `X`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 13.2, p. 374. The averaged Jacobian, and with it the
  assumption of continuous differentiability, replaces the differentiability assumed there.
-/

public section

open Matrix

namespace TauCeti

/-- The interval Newton set `{x - M⁻¹ f x | M ∈ intervalMatrix J}`. -/
noncomputable def intervalNewtonSet {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (J : Fin n → Fin n → NonemptyInterval ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  (fun M : Matrix (Fin n) (Fin n) ℝ ↦ x - M⁻¹ *ᵥ f x) '' intervalMatrix J

@[simp]
theorem mem_intervalNewtonSet {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {J : Fin n → Fin n → NonemptyInterval ℝ} {x y : Fin n → ℝ} :
    y ∈ intervalNewtonSet f J x ↔ ∃ M ∈ intervalMatrix J, x - M⁻¹ *ᵥ f x = y :=
  Iff.rfl

/-- **Interval Newton test.** Let `f` be continuously differentiable on an open set `U`
containing the box `X`, with every Jacobian entry `∂ⱼ fᵢ` on `X` in `J i j`, every matrix of
`intervalMatrix J` nonsingular, and `x ∈ X`. With `N = intervalNewtonSet f J x`: every zero of `f`
in `X` lies in `N`; if `N ⊆ X`, then `f` has a unique zero in `X`; and if `N` is disjoint from
`X`, then `f` has no zero in `X`. -/
theorem intervalNewton {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (X : Fin n → NonemptyInterval ℝ) (hXU : box X ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (J : Fin n → Fin n → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ intervalMatrix J, M.det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ box X) :
    {y ∈ box X | f y = 0} ⊆ intervalNewtonSet f J x ∧
      (intervalNewtonSet f J x ⊆ box X → ∃! y, y ∈ box X ∧ f y = 0) ∧
      (Disjoint (intervalNewtonSet f J x) (box X) → ∀ y ∈ box X, f y ≠ 0) := by
  have hsolve {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ intervalMatrix J) {v w : Fin n → ℝ}
      (h : M *ᵥ v = w) : v = M⁻¹ *ᵥ w := by
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hJdet M hM)), one_mulVec]
  have hmv {y y' : Fin n → ℝ} (hy : y ∈ box X) (hy' : y' ∈ box X) :=
    exists_mem_intervalMatrix_eq_add_mulVec f hU X hXU (hf.differentiableOn one_ne_zero) J hJ hy hy'
  have hzero : {y ∈ box X | f y = 0} ⊆ intervalNewtonSet f J x := by
    rintro y ⟨hy, hy0⟩
    obtain ⟨M, hM, h⟩ := hmv hy hx
    refine mem_intervalNewtonSet.mpr ⟨M, hM, ?_⟩
    have hyx := hsolve hM (eq_neg_of_add_eq_zero_right (h.symm.trans hy0))
    calc x - M⁻¹ *ᵥ f x = x + (y - x) := by rw [hyx, mulVec_neg, sub_eq_add_neg]
      _ = y := add_sub_cancel x y
  refine ⟨hzero, fun hN ↦ ?_, fun hdisj y hy hy0 ↦
    Set.disjoint_left.mp hdisj (hzero ⟨hy, hy0⟩) hy⟩
  obtain ⟨A, hAc, hA⟩ :=
    exists_continuousOn_mem_intervalMatrix_eq_add_mulVec f hU (convex_box X) hXU hf J hJ hx
  have hdetA {y : Fin n → ℝ} (hy : y ∈ box X) : (A y).det ≠ 0 := hJdet _ (hA y hy).1
  have hinv : ContinuousOn (fun y ↦ (A y)⁻¹) (box X) := fun y hy ↦
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdetA hy))).comp_continuousWithinAt
      (hAc y hy)
  have hmul : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ f x :=
    continuous_id.matrix_mulVec continuous_const
  obtain ⟨y, hy, hfix⟩ := brouwerFixedPoint_compactConvex_continuousOn (isCompact_box X)
    (convex_box X) ⟨x, hx⟩ (continuousOn_const.sub (hmul.comp_continuousOn hinv))
    fun y hy ↦ hN (mem_intervalNewtonSet.mpr ⟨A y, (hA y hy).1, rfl⟩)
  have hfix' : x - (A y)⁻¹ *ᵥ f x = y := hfix
  have hyx : y - x = -((A y)⁻¹ *ᵥ f x) :=
    calc y - x = (x - (A y)⁻¹ *ᵥ f x) - x := by rw [hfix']
      _ = -((A y)⁻¹ *ᵥ f x) := sub_sub_cancel_left _ _
  have hy0 : f y = 0 := by
    rw [(hA y hy).2, hyx, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdetA hy)), one_mulVec, add_neg_cancel]
  refine ⟨y, ⟨hy, hy0⟩, fun y' ⟨hy', hy'0⟩ ↦ ?_⟩
  obtain ⟨M, hM, h⟩ := hmv hy' hy
  rw [hy0, hy'0, zero_add] at h
  simpa [sub_eq_zero] using hsolve hM h.symm

end TauCeti
