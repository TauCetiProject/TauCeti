/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Topology
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Euclidean transference in low dimension

For a full lattice and its reciprocal lattice, Minkowski's second theorem on both lattices
bounds the product of successive minima at opposite indices in terms of the volumes of two
symmetric bodies whose absolute pairings are bounded by one. For the Euclidean unit ball in
dimensions one and two, this bound is at most the dimension.

For the dimension bound in general, see W. Banaszczyk, *New bounds in some transference
theorems in the geometry of numbers*, Math. Ann. 296 (1993), Theorem 2.1.
-/

public section

open Module MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For symmetric convex bodies whose absolute pairings are bounded by one, the product of
oppositely indexed successive minima of a lattice and its reciprocal, times the product of the
body volumes, is at most `2 ^ (2 * dim E)`. -/
theorem successiveMin_mul_dual_mul_measureReal_mul_measureReal_le_two_pow
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K J : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) (hJs : ∀ y ∈ J, -y ∈ J)
    (hpair : ∀ x ∈ K, ∀ y ∈ J, |⟪y, x⟫| ≤ 1) (i : Fin (finrank ℝ E)) :
    (successiveMin L K i * successiveMin (dual L) J i.rev) *
      (volume.real (K : Set E) * volume.real (J : Set E)) ≤ (2 : ℝ) ^ (2 * finrank ℝ E) := by
  let V := volume.real (K : Set E)
  let W := volume.real (J : Set E)
  change _ * (V * W) ≤ _
  by_cases hV : V = 0
  · simp [hV]
  by_cases hW : W = 0
  · simp [hW]
  have h₀ (B : ConvexBody E) (hBs : ∀ x ∈ B, -x ∈ B) (hB : volume.real (B : Set E) ≠ 0) :
      0 ∈ interior (B : Set E) :=
    B.convex.zero_mem_interior_of_symmetric hBs <|
      (B.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp <|
        pos_iff_ne_zero.mpr fun h ↦ hB (by simp [measureReal_def, h])
  let p := fun j : Fin (finrank ℝ E) ↦ successiveMin L K j * successiveMin (dual L) J j.rev
  have hp₁ (j : Fin (finrank ℝ E)) : 1 ≤ p j :=
    one_le_successiveMin_mul_dual_of_abs_inner_le_one L (h₀ K hKs hV) (h₀ J hJs hW) hpair j
  have hprod : p i ≤ ∏ j, p j := by
    simpa only [max_eq_left (hp₁ _)] using Finset.le_prod_max_one (Finset.mem_univ i) p
  have hL := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hKs
  have hD := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (dual L) volume hJs
  have hrev : (∏ j : Fin (finrank ℝ E), successiveMin (dual L) J j.rev) =
      ∏ j, successiveMin (dual L) J j :=
    Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
  calc
    p i * (V * W) ≤ (∏ j, p j) * (V * W) :=
      mul_le_mul_of_nonneg_right hprod (mul_nonneg measureReal_nonneg measureReal_nonneg)
    _ = ((∏ j, successiveMin L K j) * V) * ((∏ j, successiveMin (dual L) J j) * W) := by
      rw [Finset.prod_mul_distrib, hrev]
      ring
    _ ≤ (2 ^ finrank ℝ E * covolume L) * (2 ^ finrank ℝ E * covolume (dual L)) :=
      mul_le_mul hL hD
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ successiveMin_nonneg (dual L) J j)
          measureReal_nonneg)
        (mul_nonneg (by positivity) (covolume_nonneg L volume))
    _ = (2 : ℝ) ^ finrank ℝ E * 2 ^ finrank ℝ E * (covolume L * (covolume L)⁻¹) := by
      rw [covolume_dual]
      ring
    _ = _ := by simp [covolume_ne_zero L volume, two_mul, pow_add]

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
  have hpair : ∀ x ∈ ConvexBody.closedUnitBall E, ∀ y ∈ ConvexBody.closedUnitBall E,
      |⟪y, x⟫| ≤ 1 := by
    intro x hx y hy
    simp only [← SetLike.mem_coe, ConvexBody.coe_closedUnitBall, mem_closedBall_zero_iff] at hx hy
    exact (abs_real_inner_le_norm y x).trans ((mul_le_of_le_one_left (norm_nonneg x) hy).trans hx)
  have hsym (x : E) (hx : x ∈ ConvexBody.closedUnitBall E) : -x ∈ ConvexBody.closedUnitBall E :=
    ConvexBody.neg_mem_closedUnitBall hx
  have hbound : p * (volume.real (ConvexBody.closedUnitBall E : Set E)) ^ 2 ≤
      (2 : ℝ) ^ (2 * finrank ℝ E) := by
    simpa only [pow_two] using
      successiveMin_mul_dual_mul_measureReal_mul_measureReal_le_two_pow L hsym hsym hpair i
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
