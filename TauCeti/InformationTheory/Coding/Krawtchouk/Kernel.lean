/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

/-!
# Positivity of the Krawtchouk kernel on Hamming space

The one-coordinate factor in `TauCeti.krawtchouk_hammingDist_eq_sum` is the Laplacian of the
complete graph on the alphabet. By `SimpleGraph.orientedIncMatrix_mul_transpose` it has an
integral Gram factorization. `Matrix.kroneckerPi_mul` gives a Gram factorization for the
product over each `k`-subset of coordinates. Pulling back along word restriction gives the
summands of the kernel, even for an empty alphabet.

For the projection decomposition see C. Godsil, *Generalized Hamming Schemes*
(arXiv:1011.1044), §4, equation (4.2). For `q ≥ 2`, scaling the one-coordinate projections
`J/q` and `I - J/q` by `q` gives the all-ones matrix and the complete-graph Laplacian.
-/

public section

namespace TauCeti

open Finset Matrix

/-- The Krawtchouk kernel on Hamming space is positive semidefinite in every degree
over any star-ordered ring, in particular over the integers. -/
theorem posSemidef_krawtchouk_hammingDist (ι α F : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    [Ring F] [PartialOrder F] [StarRing F] [StarOrderedRing F] (k : ℕ) :
    Matrix.PosSemidef (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) := by
  classical
  let O : DoubledQuiver.Orientation (⊤ : SimpleGraph α) := by
    let : LinearOrder α := (Fintype.equivFin α).linearOrder
    exact DoubledQuiver.Orientation.ofLinearOrder ⊤
  let : Fintype O.carrier := Fintype.ofFinite _
  -- Take the Kronecker product over ℤ before casting, since F need not be commutative.
  let L (s : Finset ι) :=
    (kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).lapMatrix ℤ).map ((↑) : ℤ → F)
  have hL (s : Finset ι) : (L s).PosSemidef := by
    let T := kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).orientedIncMatrix O ℤ
    have hT : T * Tᵀ = kroneckerPi fun _ : s ↦ (⊤ : SimpleGraph α).lapMatrix ℤ := by
      rw [transpose_kroneckerPi, ← kroneckerPi_mul]
      simp only [SimpleGraph.orientedIncMatrix_mul_transpose]
    unfold L
    rw [← hT, Matrix.map_mul_intCast]
    rw [transpose_map, ← conjTranspose_map_intCast]
    exact posSemidef_self_mul_conjTranspose _
  suffices (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) =
      ∑ s ∈ univ.powersetCard k, (L s).submatrix s.restrict s.restrict by
    rw [this]
    exact posSemidef_sum _ fun s _ ↦ (hL s).submatrix (s.restrict (π := fun _ ↦ α))
  ext x y
  rw [Matrix.of_apply, krawtchouk_hammingDist_eq_sum, Int.cast_sum, Matrix.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← s.prod_coe_sort, submatrix_apply]
  simp only [L, Matrix.map_apply, kroneckerPi_apply]
  apply congrArg (Int.cast : ℤ → F)
  refine prod_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.lapMatrix_top]
  by_cases h : x i = y i <;> simp [Matrix.natCast_apply, h]

end TauCeti
