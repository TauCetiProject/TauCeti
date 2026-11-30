/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Euclidean transference in low dimension

For a full lattice and its reciprocal lattice, the product of two Euclidean successive minima
at opposite indices is at least one. Minkowski's second theorem on both
lattices bounds each paired product in terms of the volume of the unit ball. In dimensions one
and two this bound is at most the dimension.

For the dimension bound in general, see W. Banaszczyk, *New bounds in some transference
theorems in the geometry of numbers*, Math. Ann. 296 (1993), Theorem 2.1.
-/

public section

open Module Submodule MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Oppositely indexed Euclidean successive minima of a full lattice and its reciprocal
have product at least one. -/
theorem one_le_successiveMin_closedUnitBall_mul_dual
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin (finrank ℝ E)) :
    1 ≤ successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev := by
  let K := ConvexBody.closedUnitBall E
  let r := successiveMin L K i
  let s := successiveMin (dual L) K i.rev
  have hK := ConvexBody.coe_closedUnitBall (E := E)
  have hK₀ := ConvexBody.zero_mem_interior_of_coe_eq_closedBall hK
  have hr : 0 ≤ r := successiveMin_nonneg L K i
  have hs : 0 ≤ s := successiveMin_nonneg (dual L) K i.rev
  let U := span ℝ ((L : Set E) ∩ r • (K : Set E))
  let W := span ℝ ((dual L : Set E) ∩ s • (K : Set E))
  have hU : i.val + 1 ≤ finrank ℝ U := (successiveMin_le_iff_finrank L hK₀ hr).mp le_rfl
  have hW : i.rev.val + 1 ≤ finrank ℝ W :=
    (successiveMin_le_iff_finrank (dual L) hK₀ hs).mp le_rfl
  by_contra! hrs
  -- If the product is less than one, the integral pairings of the short vectors all vanish.
  have horth : W ⟂ U := by
    apply Submodule.isOrtho_span.mpr
    intro w hw u hu
    obtain ⟨m, hm⟩ := mem_dual.mp hw.1 u hu.1
    have hw' := (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall hK hs).mp hw.2
    have hu' := (ConvexBody.mem_smul_iff_norm_le_of_coe_eq_closedBall hK hr).mp hu.2
    have habs : |⟪w, u⟫| < 1 := (abs_real_inner_le_norm w u).trans_lt
      ((mul_le_mul hw' hu' (norm_nonneg _) hs).trans_lt (mul_comm r s ▸ hrs))
    rw [hm]
    by_contra hne
    have hm₀ : m ≠ 0 := by exact_mod_cast hne
    have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm₀
    exact (hm ▸ habs).not_ge hm₁
  have hd := finrank_mono (Submodule.isOrtho_iff_le.mp horth)
  have hdim := U.finrank_add_finrank_orthogonal
  rw [Fin.val_rev] at hW
  omega

/-- The product of oppositely indexed Euclidean minima, times the squared volume of the unit
ball, is at most `2 ^ (2 * dim E)`. This is the bound from Minkowski's second theorem and
reciprocal covolumes. -/
theorem successiveMin_closedUnitBall_mul_dual_mul_volume_sq_le
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin (finrank ℝ E)) :
    (successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev) *
        (volume.real (ConvexBody.closedUnitBall E : Set E)) ^ 2 ≤ (2 : ℝ) ^ (2 * finrank ℝ E) := by
  let K := ConvexBody.closedUnitBall E
  let V := volume.real (K : Set E)
  let p := fun j : Fin (finrank ℝ E) ↦ successiveMin L K j * successiveMin (dual L) K j.rev
  have hsym (x : E) (hx : x ∈ K) : -x ∈ K := by
    simpa only [K, ← SetLike.mem_coe, ConvexBody.coe_closedUnitBall,
      mem_closedBall_zero_iff, norm_neg] using hx
  have hp₁ (j : Fin (finrank ℝ E)) : 1 ≤ p j := one_le_successiveMin_closedUnitBall_mul_dual L j
  have hprod : p i ≤ ∏ j, p j := by
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_one_le₀ (f := p) (Finset.subset_univ {i})
        (fun j _ ↦ zero_le_one.trans (hp₁ j)) (fun j _ _ ↦ hp₁ j)
  have hL := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hsym
  have hD := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (dual L) volume hsym
  have hrev : (∏ j : Fin (finrank ℝ E), successiveMin (dual L) K j.rev) =
      ∏ j, successiveMin (dual L) K j :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  calc
    p i * V ^ 2 ≤ (∏ j, p j) * V ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    _ = ((∏ j, successiveMin L K j) * V) * ((∏ j, successiveMin (dual L) K j) * V) := by
      rw [Finset.prod_mul_distrib, hrev]
      ring
    _ ≤ (2 ^ finrank ℝ E * covolume L) * (2 ^ finrank ℝ E * covolume (dual L)) :=
      mul_le_mul hL hD
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ successiveMin_nonneg (dual L) K j)
          measureReal_nonneg)
        (mul_nonneg (by positivity) (covolume_nonneg L volume))
    _ = _ := by
      rw [covolume_dual, ← mul_mul_mul_comm, mul_inv_cancel₀
        (covolume_ne_zero L volume), mul_one, ← pow_add, two_mul]

/-- Euclidean transference in dimension at most two: the product of successive minima at
opposite indices for a full lattice and its reciprocal is at most the dimension. -/
theorem euclidean_dual_transference_upper_of_finrank_le_two
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin (finrank ℝ E))
    (hd : finrank ℝ E ≤ 2) :
    successiveMin L (ConvexBody.closedUnitBall E) i *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev ≤ (finrank ℝ E : ℝ) := by
  have hp : 0 < finrank ℝ E := Nat.zero_lt_of_lt i.isLt
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hp
  borelize E
  let p := successiveMin L (ConvexBody.closedUnitBall E) i *
    successiveMin (dual L) (ConvexBody.closedUnitBall E) i.rev
  have hbound : p * (volume.real (ConvexBody.closedUnitBall E : Set E)) ^ 2 ≤
      (2 : ℝ) ^ (2 * finrank ℝ E) := successiveMin_closedUnitBall_mul_dual_mul_volume_sq_le L i
  have hrank : finrank ℝ E = 1 ∨ finrank ℝ E = 2 := by omega
  rcases hrank with h₁ | h₂
  · have hV : volume.real (ConvexBody.closedUnitBall E : Set E) = 2 := by
      rw [measureReal_def, ConvexBody.coe_closedUnitBall,
        InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by omega : _ = 2 * 0 + 1), h₁]
      norm_num
    have hi : p ≤ 1 := by
      rw [hV, h₁] at hbound
      norm_num at hbound
      linarith only [hbound]
    exact hi.trans_eq (by simp [h₁])
  · have hV : volume.real (ConvexBody.closedUnitBall E : Set E) = Real.pi := by
      rw [measureReal_def, ConvexBody.coe_closedUnitBall,
        InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by omega : _ = 2 * 1), h₂]
      simp [Real.pi_nonneg]
    rw [hV, h₂] at hbound
    norm_num at hbound
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hp₀ : 0 ≤ p := zero_le_one.trans (one_le_successiveMin_closedUnitBall_mul_dual L i)
    have hmul := mul_le_mul_of_nonneg_left hpi hp₀
    have hi : p ≤ 2 := by linarith only [hbound, hmul]
    exact hi.trans_eq (by simp [h₂])

end ZLattice
