/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.ShortestPair
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Euclidean transference in rank two

The product of two oppositely indexed successive minima of a planar lattice and its
inner-product dual is at most `2 / √3`. A shortest pair is an integral basis in this dimension;
its second vector has at least `√3 / 2` of its length perpendicular to the first. The dual basis
vector pairing to one with the second vector has length equal to the inverse of that height.

This is the classical reduction of a planar lattice basis (Cassels, *An Introduction to the
Geometry of Numbers*, Chapter II, §§1–2), used for the endpoint of Euclidean transference
(Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Theorem 2.1).
-/

public section

open Module Submodule
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a shortest pair `v, w` in a planar lattice, the reciprocal vector pairing to zero with
`v` and to one with `w` has norm at most `2 / (√3 * ‖w‖)`. -/
theorem IsShortestPair.exists_mem_dual_norm_mul_le {L : Submodule ℤ E} {v w : E}
    (h : IsShortestPair L v w) (hE : finrank ℝ E = 2) :
    ∃ u ∈ dual L, ⟪u, v⟫ = 0 ∧ ⟪u, w⟫ = 1 ∧ ‖w‖ * ‖u‖ ≤ 2 / √(3 : ℝ) := by
  let a := ⟪w, v⟫ / ‖v‖ ^ 2
  let z := w - a • v
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr h.left_ne_zero
  have ha : |a| ≤ 1 / 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖v‖), div_le_iff₀ (sq_pos_of_pos hv)]
    simpa only [one_div, inv_mul_eq_div] using h.abs_real_inner_le_half_norm_left_sq
  have hzv : ⟪z, v⟫ = 0 := by
    simp only [z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, a]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hv).ne', sub_self]
  have hw : w = z + a • v := (sub_add_cancel w _).symm
  have hzw : ⟪z, w⟫ = ‖z‖ ^ 2 := by
    rw [hw, inner_add_right, real_inner_smul_right, hzv, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  -- The component along `v` costs at most half the length of `w`.
  have hproj : ‖a • v‖ ≤ ‖w‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul ha h.norm_left_le_norm_right (norm_nonneg _) (by norm_num)
  have hpyth : ‖w‖ ^ 2 = ‖z‖ ^ 2 + ‖a • v‖ ^ 2 := by
    rw [hw, norm_add_sq_real, real_inner_smul_right, hzv]
    ring
  have hheight : √(3 : ℝ) * ‖w‖ ≤ 2 * ‖z‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith only [hpyth, pow_le_pow_left₀ (norm_nonneg _) hproj 2]
  have hz : 0 < ‖z‖ := by
    have hw₀ := norm_pos_iff.mpr h.right_ne_zero
    linarith only [hheight, mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hw₀]
  let u := (‖z‖ ^ 2)⁻¹ • z
  have huv : ⟪u, v⟫ = 0 := by simp [u, real_inner_smul_left, hzv]
  have huw : ⟪u, w⟫ = 1 := by
    simpa [u, real_inner_smul_left, hzw] using (inv_mul_cancel₀ (sq_pos_of_pos hz).ne')
  refine ⟨u, mem_dual.mpr ?_, huv, huw, ?_⟩
  · intro y hy
    rw [← h.span_eq hE] at hy
    obtain ⟨m, n, rfl⟩ := mem_span_pair.mp hy
    refine ⟨n, ?_⟩
    simp [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, real_inner_smul_right, huv, huw]
  · have hu : ‖u‖ = ‖z‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖))]
      field_simp [hz.ne']
    rw [hu, ← div_eq_mul_inv, div_le_div_iff₀ hz (Real.sqrt_pos.mpr (by norm_num))]
    simpa only [mul_comm ‖w‖ (√(3 : ℝ))] using hheight

/-- For a full planar lattice, the product of successive minima of the lattice and its
inner-product dual at opposite indices is at most `2 / √3`. Both minima use the Euclidean
closed unit ball. -/
theorem successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hE : finrank ℝ E = 2) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev ≤ 2 / √(3 : ℝ) := by
  have hend (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
      successiveMin M (ConvexBody.closedUnitBall E) ⟨1, by omega⟩ *
        successiveMin (dual M) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ 2 / √(3 : ℝ) := by
    obtain ⟨v, w, hp⟩ := exists_isShortestPair M (by omega)
    obtain ⟨u, hu, _, huw, hub⟩ := hp.exists_mem_dual_norm_mul_le hE
    have hu₀ : u ≠ 0 := fun he ↦ by simp [he] at huw
    rw [hp.successiveMin_one ConvexBody.coe_closedUnitBall (by omega)]
    exact (mul_le_mul_of_nonneg_left (firstMinimum_le_norm (dual M) (by omega) hu hu₀)
      (norm_nonneg w)).trans hub
  -- Dualizing interchanges the two endpoint inequalities.
  by_cases hi : i.val = 0
  · have hi₀ : i = ⟨0, by omega⟩ := Fin.ext hi
    have hir : i.rev = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.val_rev, hi, hE])
    rw [hir, hi₀, mul_comm]
    simpa only [dual_dual] using hend (dual L)
  · have hil := i.isLt
    have hval : i.val = 1 := by omega
    have hi₁ : i = ⟨1, by omega⟩ := Fin.ext hval
    have hir : i.rev = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.val_rev, hi₁, hE])
    rw [hir, hi₁]
    exact hend L

end ZLattice
