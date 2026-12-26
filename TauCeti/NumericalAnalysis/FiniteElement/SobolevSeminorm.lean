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

In particular, `TauCeti.SimplicialMesh.norm_gradient_le_mul_meshSize_pow_of_sum_le` converts
the gradient estimate for Scott–Zhang interpolation into a global error bound. Only the
function being approximated needs higher derivatives. The error itself need only belong
to the first-order Sobolev space.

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

/-- A summed local error estimate with weights `h_K ^ s` gives a global gradient estimate
of order `s`. The constant in the power sum enters the norm estimate through its `p`-th root. -/
theorem norm_gradient_le_mul_meshSize_pow_of_sum_le (hp : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    {s j k : ℕ} {hj : j ≤ k} (u : Wkp volume M.domainOpens p k)
    (e : W1p volume M.domainOpens p)
    (he : ∑ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) e)‖ ^ p.toReal ≤
      C * ∑ i, ((M.cell i).cellDiam ^ s *
        Wkp.seminorm k j hj (Wkp.restrictL (M.cellOpen_le_domainOpens i) k u)) ^ p.toReal) :
    ‖W1p.gradient e‖ ≤ C ^ p.toReal⁻¹ * M.meshSize ^ s * Wkp.seminorm k j hj u :=
  M.norm_le_mul_meshSize_pow_of_sum_le hp hC u (W1p.gradient e)
    (fun i ↦ W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
    (fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) e) he

end TauCeti.SimplicialMesh
