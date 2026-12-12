/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Block.FractionalLinear
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity and analyticity of block fractional linear maps

A square block matrix `G = [[A, B], [C, D]]` acts on square matrices by the fractional linear map
`G · z = (A z + B) (C z + D)⁻¹` (`Matrix.blockFractionalLinear`). The numerator `A z + B`
(`Matrix.blockNum`) and the automorphy factor `C z + D` (`Matrix.blockDenom`) are polynomial in the
entries of `G` and `z`, so they depend continuously and analytically on both. The fractional
linear map is continuous and analytic, jointly in `G` and `z`, wherever the automorphy factor is
invertible: there its inverse is the adjugate divided by the determinant.

These are the regularity properties of the actions of symplectic and unitary groups on Siegel
and hermitian upper half spaces: the action of a fixed group element is holomorphic, and the
action map is jointly continuous. Analyticity is stated entrywise, for families of matrices
whose entries are analytic, so that it applies whatever norm the matrix space carries.

## Main results

* `Continuous.matrix_blockNum`, `Continuous.matrix_blockDenom`: the numerator and the automorphy
  factor depend continuously on the block matrix and on the point.
* `ContinuousAt.matrix_blockFractionalLinear`: the fractional linear map is continuous wherever the
  automorphy factor is invertible.
* `AnalyticAt.matrix_blockNum_apply`, `AnalyticAt.matrix_blockDenom_apply`: the entries of the
  numerator and of the automorphy factor of analytic families are analytic.
* `AnalyticAt.matrix_blockFractionalLinear_apply`: the entries of the fractional linear map of
  analytic families are analytic wherever the automorphy factor is invertible.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n]

section Continuity

variable {X K : Type*} [TopologicalSpace X]

section Semiring

variable [Semiring K] [TopologicalSpace K] [IsTopologicalSemiring K]
  {G : X → Matrix (n ⊕ n) (n ⊕ n) K} {z : X → Matrix n n K}

/-- The numerator `A z + B` of a continuous family of block matrices at a continuous family of
points is continuous. -/
@[fun_prop]
theorem _root_.Continuous.matrix_blockNum (hG : Continuous G) (hz : Continuous z) :
    Continuous fun y ↦ blockNum (G y) (z y) := by
  simp only [blockNum_def]
  exact ((hG.matrix_submatrix Sum.inl Sum.inl).matrix_mul hz).add
    (hG.matrix_submatrix Sum.inl Sum.inr)

/-- The automorphy factor `C z + D` of a continuous family of block matrices at a continuous family
of points is continuous. -/
@[fun_prop]
theorem _root_.Continuous.matrix_blockDenom (hG : Continuous G) (hz : Continuous z) :
    Continuous fun y ↦ blockDenom (G y) (z y) := by
  simp only [blockDenom_def]
  exact ((hG.matrix_submatrix Sum.inr Sum.inl).matrix_mul hz).add
    (hG.matrix_submatrix Sum.inr Sum.inr)

end Semiring

variable [DecidableEq n] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  {G : X → Matrix (n ⊕ n) (n ⊕ n) K} {z : X → Matrix n n K} {x : X}

/-- The fractional linear map `(A z + B) (C z + D)⁻¹` of block matrices and points depending
continuously on a parameter is continuous at every parameter where the automorphy factor `C z + D`
is invertible. -/
theorem _root_.ContinuousAt.matrix_blockFractionalLinear (hG : ContinuousAt G x)
    (hz : ContinuousAt z x) (hdet : (blockDenom (G x) (z x)).det ≠ 0) :
    ContinuousAt (fun y ↦ blockFractionalLinear (G y) (z y)) x := by
  simp only [blockFractionalLinear_def]
  have hpair : ContinuousAt (fun y ↦ (G y, z y)) x := hG.prodMk hz
  have hnum : ContinuousAt (fun y ↦ blockNum (G y) (z y)) x :=
    (continuous_fst.matrix_blockNum continuous_snd).continuousAt.comp hpair
  have hdenom : ContinuousAt (fun y ↦ blockDenom (G y) (z y)) x :=
    (continuous_fst.matrix_blockDenom continuous_snd).continuousAt.comp hpair
  exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (hnum.prodMk (hdenom.matrix_inv hdet))

end Continuity

section Analytic

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {x : E}

section NormedRing

variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  {G : E → Matrix (n ⊕ n) (n ⊕ n) R} {z : E → Matrix n n R}

/-- If the entries of a family of block matrices `G` and of a family of points `z` are analytic at
`x`, then so are the entries of the numerator `A z + B`. -/
theorem _root_.AnalyticAt.matrix_blockNum_apply
    (hG : ∀ i j, AnalyticAt 𝕜 (fun y ↦ G y i j) x) (hz : ∀ i j, AnalyticAt 𝕜 (fun y ↦ z y i j) x)
    (i j : n) :
    AnalyticAt 𝕜 (fun y ↦ blockNum (G y) (z y) i j) x := by
  simp only [blockNum_def]
  exact (AnalyticAt.matrix_mul_apply (fun _ _ ↦ hG _ _) hz i j).add (hG _ _)

/-- If the entries of a family of block matrices `G` and of a family of points `z` are analytic at
`x`, then so are the entries of the automorphy factor `C z + D`. -/
theorem _root_.AnalyticAt.matrix_blockDenom_apply
    (hG : ∀ i j, AnalyticAt 𝕜 (fun y ↦ G y i j) x) (hz : ∀ i j, AnalyticAt 𝕜 (fun y ↦ z y i j) x)
    (i j : n) :
    AnalyticAt 𝕜 (fun y ↦ blockDenom (G y) (z y) i j) x := by
  simp only [blockDenom_def]
  exact (AnalyticAt.matrix_mul_apply (fun _ _ ↦ hG _ _) hz i j).add (hG _ _)

end NormedRing

variable [DecidableEq n] {𝕝 : Type*} [NormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
  {G : E → Matrix (n ⊕ n) (n ⊕ n) 𝕝} {z : E → Matrix n n 𝕝}

/-- If the entries of a family of block matrices `G` and of a family of points `z` are analytic at
`x`, and the automorphy factor `C z + D` is invertible at `x`, then the entries of the fractional
linear map `(A z + B) (C z + D)⁻¹` are analytic at `x`. -/
theorem _root_.AnalyticAt.matrix_blockFractionalLinear_apply
    (hG : ∀ i j, AnalyticAt 𝕜 (fun y ↦ G y i j) x) (hz : ∀ i j, AnalyticAt 𝕜 (fun y ↦ z y i j) x)
    (hdet : (blockDenom (G x) (z x)).det ≠ 0) (i j : n) :
    AnalyticAt 𝕜 (fun y ↦ blockFractionalLinear (G y) (z y) i j) x := by
  simp only [blockFractionalLinear_def]
  exact AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_blockNum_apply hG hz)
    (AnalyticAt.matrix_inv_apply (AnalyticAt.matrix_blockDenom_apply hG hz) hdet) i j

end Analytic

end Matrix
