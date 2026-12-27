/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Summing Sobolev seminorms on simplicial meshes

For finite `p`, the `p`-th power of each Sobolev seminorm on the mesh domain is the sum of
the corresponding powers on the open cells. This lets us replace the cell diameters in a
summed interpolation estimate by the mesh size without losing a factor depending on the
number of cells.

`TauCeti.SimplicialMesh.norm_le_mul_of_norm_le_mul_of_sum_rpow_le` passes from bounds on the single
cells, with a summable right-hand side, to a bound on the whole domain.

`TauCeti.SimplicialMesh.norm_le_mul_meshSize_pow_of_sum_le` converts a summed local bound
into a global `Lᵖ` estimate. For the Scott–Zhang gradient estimate, apply it to
`W1p.gradient e` and use `W1p.gradient_restrictL_ae` to identify the cellwise gradients.
Only the function being approximated needs higher derivatives.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, Sections 4.8 and 5.4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {p : ℝ≥0∞}

/-- The `p`-th power of the norm of an `Lᵖ` function is the sum of the corresponding powers
for any family of local representatives agreeing with it almost everywhere on the open cells. -/
theorem norm_rpow_eq_sum_of_ae_eq {F : Type*} [NormedAddCommGroup F] (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖f‖ ^ p.toReal = ∑ i, ‖g i‖ ^ p.toReal := by
  refine Lp.norm_rpow_eq_sum_of_ae_eq ?_ hp₀ hp f g hg
  rw [M.restrict_domainOpens, M.restrict_domain]
  refine congrArg Measure.sum (funext fun i ↦ ?_)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]

/-- If the norm of an `Lᵖ` function over each open cell `K` is at most `C b_K`, and the `ℓᵖ` norm of
the family `b` is at most `B`, then its norm over the mesh domain is at most `C B`. -/
theorem norm_le_mul_of_norm_le_mul_of_sum_rpow_le {F : Type*} [NormedAddCommGroup F]
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {b : Fin M.numCells → ℝ}
    (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f)
    (hgb : ∀ i, ‖g i‖ ≤ C * b i) (hbB : ∑ i, b i ^ p.toReal ≤ B ^ p.toReal) :
    ‖f‖ ≤ C * B := by
  have hpos := ENNReal.toReal_pos hp₀ hp
  -- `norm_nonneg` is not available for `p < 1`, where `Lᵖ` is not a normed group.
  have hn {μ : Measure (EuclideanSpace ℝ (Fin d))} (h : Lp F p μ) : 0 ≤ ‖h‖ :=
    ENNReal.toReal_nonneg
  rw [← Real.rpow_le_rpow_iff (hn f) (mul_nonneg hC hB) hpos,
    M.norm_rpow_eq_sum_of_ae_eq hp₀ hp f g hg]
  obtain rfl | hC₀ := hC.eq_or_lt
  · have h (i : Fin M.numCells) : ‖g i‖ = 0 :=
      le_antisymm ((hgb i).trans_eq (zero_mul _)) (hn _)
    simp [h, Real.zero_rpow hpos.ne']
  have hb (i : Fin M.numCells) : 0 ≤ b i :=
    nonneg_of_mul_nonneg_right ((hn _).trans (hgb i)) hC₀
  calc ∑ i, ‖g i‖ ^ p.toReal ≤ ∑ i, (C * b i) ^ p.toReal :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hn _) (hgb i) hpos.le
    _ = C ^ p.toReal * ∑ i, b i ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow hC (hb i)
    _ ≤ (C * B) ^ p.toReal := by
        rw [Real.mul_rpow hC hB]
        gcongr

variable [Fact (1 ≤ p)]

/-- Each Sobolev seminorm raised to the power `p` is additive over the cells, including
the order-zero seminorm of the value. -/
theorem seminorm_rpow_eq_sum_restrictL (hp : p ≠ ∞) {j k : ℕ} (hj : j ≤ k)
    (u : Wkp volume M.domainOpens p k) :
    Wkp.seminorm k j hj u ^ p.toReal =
      ∑ i, Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u) ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  cases j with
  | zero =>
    simp only [Wkp.seminorm_zero_apply]
    exact M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) k u
  | succ j =>
    simp only [Wkp.seminorm_succ_apply]
    exact M.norm_rpow_eq_sum_of_ae_eq hp₀ hp _ _
      fun i ↦ Wkp.iteratedGradient_toOrderL_restrictL_ae (M.cellOpen_le_domainOpens i) hj u

/-- A sum of local Sobolev seminorms weighted by powers of the cell diameters is bounded
by the corresponding power of the global seminorm weighted by the mesh size. -/
theorem sum_cellDiam_pow_mul_seminorm_rpow_le (hp : p ≠ ∞) (s : ℕ) {j k : ℕ} (hj : j ≤ k)
    (u : Wkp volume M.domainOpens p k) :
    ∑ i, ((M.cell i).cellDiam ^ s *
      Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u)) ^ p.toReal ≤
      (M.meshSize ^ s * Wkp.seminorm k j hj u) ^ p.toReal := by
  rw [Real.mul_rpow (pow_nonneg M.meshSize_nonneg _) (apply_nonneg _ _),
    M.seminorm_rpow_eq_sum_restrictL hp hj u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.mul_rpow (pow_nonneg (M.cell i).cellDiam_nonneg _) (apply_nonneg _ _)]
  have hdiam : (M.cell i).cellDiam ≤ M.meshSize := by
    rw [Affine.Simplex.cellDiam_def]
    exact M.diam_le_meshSize i
  have hd := (M.cell i).cellDiam_nonneg
  gcongr

/-- A bound on the sum of the local `p`-th powers gives a global `Lᵖ` estimate of order `s`.
The constant in the sum enters the norm estimate through its `p`-th root. -/
theorem norm_le_mul_meshSize_pow_of_sum_le {F : Type*} [NormedAddCommGroup F]
    (hp : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C) {s j k : ℕ} {hj : j ≤ k}
    (u : Wkp volume M.domainOpens p k) (f : Lp F p (volume.restrict M.domainOpens))
    (g : ∀ i : Fin M.numCells, Lp F p (volume.restrict ((M.cell i).cellOpen : Set _)))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))] f)
    (he : ∑ i, ‖g i‖ ^ p.toReal ≤
      C * ∑ i, ((M.cell i).cellDiam ^ s *
        Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u)) ^ p.toReal) :
    ‖f‖ ≤ C ^ p.toReal⁻¹ * M.meshSize ^ s * Wkp.seminorm k j hj u := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos := ENNReal.toReal_pos hp₀ hp
  have hnonneg := mul_nonneg (pow_nonneg M.meshSize_nonneg s) (apply_nonneg (Wkp.seminorm k j hj) u)
  rw [mul_assoc, ← Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hC _) hnonneg) hpos,
    Real.mul_rpow (Real.rpow_nonneg hC _) hnonneg, Real.rpow_inv_rpow hC hpos.ne']
  rw [M.norm_rpow_eq_sum_of_ae_eq hp₀ hp f g hg]
  exact he.trans (mul_le_mul_of_nonneg_left (M.sum_cellDiam_pow_mul_seminorm_rpow_le hp s hj u) hC)

end TauCeti.SimplicialMesh
