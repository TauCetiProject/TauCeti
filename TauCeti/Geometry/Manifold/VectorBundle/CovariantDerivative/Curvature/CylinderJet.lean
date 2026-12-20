/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The scalar curvature of a cylinder jet

A metric of the form `g_t + dt²` on `M × ℝ`, for a path `t ↦ g_t` of metrics on `M`, reads in a
product chart with coordinates `(z, t)` as the block Gram matrix `fromBlocks A 0 0 1`: the time
direction is a unit vector orthogonal to the spatial directions, everywhere. Its coordinate jet
therefore has vanishing derivatives in every coefficient involving the time direction, and its
scalar curvature is a universal expression in the spatial jet and the first and second time
derivatives `A' = ∂ₜ A`, `A'' = ∂ₜ² A` of the spatial Gram matrix:

`Scal = Scal(A) - tr (A⁻¹ A'') + (3 / 4) tr ((A⁻¹ A')²) - (1 / 4) (tr (A⁻¹ A'))²`

(`TauCeti.Manifold.scalarCurvatureOfJet_fromBlocks_one`), where `Scal(A)` is the scalar curvature
of the spatial jet, that of the slice metric `g_t`. Writing `S = A⁻¹ A' / 2` for the shape operator
of the slices `t = const`, this is the classical identity
`Scal = Scal(g_t) - 2 tr S' - tr (S²) - (tr S)²`, obtained from the Gauss equation and the Riccati
equation of the slices. Here it is obtained from the Christoffel symbols of the block jet.

The time derivatives enter only through the second derivative `A''` linearly and through `A'`
quadratically, and no mixed space-time derivative survives. So reparametrising the time coordinate
by a function `φ` with `φ' = a` and `φ'' = b`, which turns `A'` into `a A'` and `A''` into
`a² A'' + b A'`, turns the scalar curvature `Scal` into
`(1 - a²) Scal(A) + a² Scal - b tr (A⁻¹ A')`.
On manifolds this is
`Bundle.ContMDiffRiemannianMetric.scalarCurvature_compTime_of_forall_inner_eq_cylinder`, the source
of the bending term in the Gromov–Lawson surgery construction.

## Main results

* `TauCeti.Manifold.scalarCurvatureOfJet_fromBlocks_one`: the scalar curvature of the jet of a
  cylinder metric `g_t + dt²`.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171 (2016), Chapter 3, §3.2 (the
  curvature of metrics `dr² + g_r`, the radial curvature equation and the tangential curvature
  equation).
* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.Manifold

variable {ι : Type*} [Fintype ι]

/-! ### Contraction of the curvature coefficients -/

/-- Contract the spatial and mixed curvature coefficients against the block inverse.
Here `B` is the inverse spatial metric and `P`, `Q` are the time derivatives. -/
private theorem sum_cylinder_eq {B P Q : Matrix ι ι ℝ} (R : ι → ι → ι → ι → ℝ)
    (hB : B.IsSymm) (hP : P.IsSymm) :
    ∑ j, ∑ k, B j k * ((∑ i, (R i j k i +
        1 / 4 * (P i k * (B * Pᵀ) i j - P j k * (B * Pᵀ) i i))) +
        (-(1 / 2) * Q j k + 1 / 4 * (P * (B * Pᵀ)) j k)) +
      ∑ i, (-(1 / 2) * (B * Qᵀ) i i + 1 / 4 * ((B * Pᵀ) * (B * Pᵀ)) i i) =
    ∑ j, ∑ k, B j k * ∑ i, R i j k i - (B * Q).trace + 3 / 4 * ((B * P) * (B * P)).trace -
      1 / 4 * (B * P).trace ^ 2 := by
  rw [hP.eq]
  let C := B * P
  have hspatial (j k : ι) :
      ∑ i, (R i j k i + 1 / 4 * (P i k * C i j - P j k * C i i)) =
        ∑ i, R i j k i + 1 / 4 * ((P * C) j k - P j k * C.trace) := by
    have hs : (P * C).IsSymm := by
      dsimp [C]
      rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, hB.eq, Matrix.mul_assoc]
    have hmul : ∑ i, P i k * C i j = (P * C) j k := by
      calc
        _ = (Pᵀ * C) k j := by simp only [Matrix.mul_apply, transpose_apply]
        _ = _ := by rw [hP.eq, hs.apply k j]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hmul]
    simp only [Matrix.trace, Matrix.diag_apply]
  -- Symmetry of B makes the contraction insensitive to transposing Q.
  have hQ : (B * Qᵀ).trace = (B * Q).trace := by
    simpa only [hB.eq] using trace_transpose_mul B Q
  have hpair (M : Matrix ι ι ℝ) : ∑ j, ∑ k, B j k * M j k = (B * M).trace := by
    rw [← trace_transpose_mul_eq_sum, hB.eq]
  -- First sum over the output index, then contract each matrix against B.
  dsimp only [C] at hspatial
  simp only [hspatial]
  simp only [mul_add, mul_sub, mul_left_comm _ (1 / 4 : ℝ),
    mul_left_comm _ (-(1 / 2) : ℝ), ← mul_assoc _ _ (B * P).trace, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hpair]
  have hdiag (M : Matrix ι ι ℝ) : ∑ i, M i i = M.trace := by simp only [Matrix.trace, diag_apply]
  rw [hdiag, hdiag, hQ, ← Matrix.mul_assoc B P]
  ring

/-! ### Curvature coefficients of a cylinder jet -/

variable [DecidableEq ι] {A : Matrix ι ι ℝ}
  {dg : ι ⊕ Unit → ι ⊕ Unit → ι ⊕ Unit → ℝ}
  {ddg : ι ⊕ Unit → ι ⊕ Unit → ι ⊕ Unit → ι ⊕ Unit → ℝ}

private theorem inv_cylinder (A : Matrix ι ι ℝ) :
    (fromBlocks A 0 0 (1 : Matrix Unit Unit ℝ))⁻¹ = fromBlocks A⁻¹ 0 0 1 ∨
      (fromBlocks A 0 0 (1 : Matrix Unit Unit ℝ))⁻¹ = 0 ∧ A⁻¹ = 0 := by
  by_cases hA : IsUnit A
  · left
    rw [inv_fromBlocks_zero₁₂_of_isUnit_iff A 0 1 (iff_of_true hA isUnit_one)]
    simp
  · right
    constructor <;> apply nonsing_inv_apply_not_isUnit <;>
      simp only [← Matrix.isUnit_iff_isUnit_det, isUnit_fromBlocks_zero₁₂, hA, false_and,
        not_false_eq_true]

-- Put products of Christoffel symbols in matrix multiplication order.
private theorem half_mul_half_swap (x y : ℝ) :
    2⁻¹ * x * (2⁻¹ * y) = 4⁻¹ * (y * x) := by ring

variable (hd₁ : ∀ k i, dg k (.inl i) (.inr ()) = 0)
  (hd₂ : ∀ k j, dg k (.inr ()) (.inl j) = 0)

include hd₁ hd₂

private theorem riemann_spatial (i j k l : ι) :
    let P := of fun i j ↦ dg (.inr ()) (.inl i) (.inl j)
    riemannOfJet (fromBlocks A 0 0 1) dg ddg (.inl i) (.inl j) (.inl k) (.inl l) =
      riemannOfJet A (fun k i j ↦ dg (.inl k) (.inl i) (.inl j))
          (fun m k i j ↦ ddg (.inl m) (.inl k) (.inl i) (.inl j)) i j k l +
        1 / 4 * (P i k * (A⁻¹ * Pᵀ) l j - P j k * (A⁻¹ * Pᵀ) l i) := by
  rcases inv_cylinder A with hinv | ⟨hzero, hA⟩
  · simp [riemannOfJet_def, christoffelDerivOfJet_def, christoffelOfJet_def, hinv,
      Fintype.sum_sum_type, hd₁, hd₂, Matrix.mul_apply]
    ring
  · simp [riemannOfJet_def, christoffelDerivOfJet_def, christoffelOfJet_def, hzero, hA]

-- In `ddg m k i j` the first two slots are differentiation indices.
-- Of the six patterns of `ddg` with two time slots, only the second time derivative of the
-- spatial block survives in the mixed curvature components.
variable (hd₃ : ∀ k, dg k (.inr ()) (.inr ()) = 0)
  (hdd_tijt : ∀ i j, ddg (.inr ()) (.inl i) (.inl j) (.inr ()) = 0)
  (hdd_ittj : ∀ i j, ddg (.inl i) (.inr ()) (.inr ()) (.inl j) = 0)
  (hdd_ijtt : ∀ i j, ddg (.inl i) (.inl j) (.inr ()) (.inr ()) = 0)
  (hdd_itjt : ∀ i j, ddg (.inl i) (.inr ()) (.inl j) (.inr ()) = 0)
  (hdd_titj : ∀ i j, ddg (.inr ()) (.inl i) (.inr ()) (.inl j) = 0)

include hd₃ hdd_tijt hdd_ittj hdd_ijtt

include hdd_itjt in
private theorem riemann_mixed
    (hinv : (fromBlocks A 0 0 (1 : Matrix Unit Unit ℝ))⁻¹ = fromBlocks A⁻¹ 0 0 1) (j k : ι) :
    let P := of fun i j ↦ dg (.inr ()) (.inl i) (.inl j)
    riemannOfJet (fromBlocks A 0 0 1) dg ddg (.inr ()) (.inl j) (.inl k) (.inr ()) =
      -(1 / 2) * ddg (.inr ()) (.inr ()) (.inl j) (.inl k) +
        1 / 4 * (P * (A⁻¹ * Pᵀ)) j k := by
  simp [riemannOfJet_def, christoffelDerivOfJet_def, christoffelOfJet_def, hinv,
    Fintype.sum_sum_type, hd₁, hd₂, hd₃, hdd_tijt, hdd_ittj, hdd_ijtt, hdd_itjt,
    Matrix.mul_apply, half_mul_half_swap, ← Finset.mul_sum, Function.swap]

include hdd_titj in
private theorem riemann_time (i l : ι) :
    let P := of fun i j ↦ dg (.inr ()) (.inl i) (.inl j)
    let Q := of fun i j ↦ ddg (.inr ()) (.inr ()) (.inl i) (.inl j)
    riemannOfJet (fromBlocks A 0 0 1) dg ddg (.inl i) (.inr ()) (.inr ()) (.inl l) =
      -(1 / 2) * (A⁻¹ * Qᵀ) l i + 1 / 4 * ((A⁻¹ * Pᵀ) * (A⁻¹ * Pᵀ)) l i := by
  rcases inv_cylinder A with hinv | ⟨hzero, hA⟩
  case inr => simp [riemannOfJet_def, christoffelDerivOfJet_def, christoffelOfJet_def, hzero, hA]
  intro P Q
  let C := A⁻¹ * Pᵀ
  calc
    _ = -(1 / 2) * (A⁻¹ * Qᵀ) l i + 1 / 2 * (A⁻¹ * (Pᵀ * C)) l i -
        1 / 4 * (C * C) l i := by
      simp [riemannOfJet_def, christoffelDerivOfJet_def, christoffelOfJet_def, hinv,
        Fintype.sum_sum_type, hd₁, hd₂, hd₃, hdd_tijt, hdd_ittj, hdd_ijtt, hdd_titj,
        C, P, Q, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, half_mul_half_swap,
        mul_left_comm (dg _ _ _) (2⁻¹ : ℝ), mul_left_comm (A⁻¹ _ _) (2⁻¹ : ℝ),
        ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [← Matrix.mul_assoc]
      dsimp [C]
      ring

/-! ### Scalar curvature -/

include hdd_itjt hdd_titj in
/-- **The scalar curvature of a cylinder jet.** Write `t` for the time index `Sum.inr ()`,
`i` and `j` for spatial indices, and `k` for any index. Assume the spatial Gram matrix `A` and
its first time derivative `A' i j = dg t i j` are symmetric.

As for `g_t + dt²` in a product chart, assume `dg k i t`, `dg k t i` and `dg k t t` vanish.
The five second derivatives assumed to vanish are `ddg t i j t`, `ddg i t t j`, `ddg i j t t`,
`ddg i t j t` and `ddg t i t j`. The remaining pattern with two time indices is the unrestricted
second time derivative `A'' i j = ddg t t i j` of the spatial block.

The identity extends to singular `A`, when both sides vanish. -/
theorem scalarCurvatureOfJet_fromBlocks_one (hAs : A.IsSymm)
    (hds : ∀ i j, dg (.inr ()) (.inl i) (.inl j) = dg (.inr ()) (.inl j) (.inl i)) :
    scalarCurvatureOfJet (fromBlocks A 0 0 1) dg ddg =
      scalarCurvatureOfJet A (fun k i j ↦ dg (.inl k) (.inl i) (.inl j))
          (fun m k i j ↦ ddg (.inl m) (.inl k) (.inl i) (.inl j)) -
        (A⁻¹ * of fun i j ↦ ddg (.inr ()) (.inr ()) (.inl i) (.inl j)).trace +
        3 / 4 * ((A⁻¹ * of fun i j ↦ dg (.inr ()) (.inl i) (.inl j)) *
          (A⁻¹ * of fun i j ↦ dg (.inr ()) (.inl i) (.inl j))).trace -
        1 / 4 * (A⁻¹ * of fun i j ↦ dg (.inr ()) (.inl i) (.inl j)).trace ^ 2 := by
  rcases inv_cylinder A with hinv | ⟨hzero, hA⟩
  · simp only [scalarCurvatureOfJet_def, hinv, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      riemann_spatial hd₁ hd₂,
      riemann_mixed hd₁ hd₂ hd₃ hdd_tijt hdd_ittj hdd_ijtt hdd_itjt hinv,
      riemann_time hd₁ hd₂ hd₃ hdd_tijt hdd_ittj hdd_ijtt hdd_titj,
      riemannOfJet_self, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      one_apply_eq, one_mul, Finset.univ_unique, Finset.sum_singleton]
    exact sum_cylinder_eq _ hAs.inv (IsSymm.ext fun i j ↦ hds j i)
  · simp [scalarCurvatureOfJet_def, hzero, hA]

end TauCeti.Manifold
