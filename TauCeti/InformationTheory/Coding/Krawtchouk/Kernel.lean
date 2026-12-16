/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Krawtchouk.Basic
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented

/-!
# Positivity of the Krawtchouk kernel on Hamming space

The one-coordinate factor in `TauCeti.krawtchouk_hammingDist_eq_sum` is the Laplacian of the
complete graph on the alphabet. By `SimpleGraph.orientedIncMatrix_mul_transpose` it has an
integral Gram factorization. Taking products of incidence entries over each `k`-subset of
coordinates gives Gram factors for the summands of the kernel, even for an empty alphabet.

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
  let B := (⊤ : SimpleGraph α).orientedIncMatrix O ℤ
  have hB (a b : α) : (if a = b then (Fintype.card α : ℤ) - 1 else -1) =
      ∑ e, B a e * B b e := by
    calc
      _ = (⊤ : SimpleGraph α).lapMatrix ℤ a b := by
        rw [SimpleGraph.lapMatrix_top]
        by_cases h : a = b <;> simp [Matrix.natCast_apply, h]
      _ = _ := by
        rw [← SimpleGraph.orientedIncMatrix_mul_transpose (O := O)]
        simp [B, Matrix.mul_apply]
  -- Each column chooses one oriented edge at each selected coordinate.
  let V (s : Finset ι) := Matrix.of fun (x : ι → α) (e : s → O.carrier) ↦
    ((∏ i : s, B (x i) (e i) : ℤ) : F)
  suffices (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) =
      ∑ s ∈ univ.powersetCard k, V s * (V s)ᴴ by
    rw [this]
    exact posSemidef_sum _ fun s _ ↦ posSemidef_self_mul_conjTranspose (V s)
  ext x y
  rw [Matrix.of_apply, krawtchouk_hammingDist_eq_sum, Int.cast_sum, Matrix.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← s.prod_coe_sort]
  simp_rw [hB, Fintype.prod_sum, prod_mul_distrib]
  simp [V, Matrix.mul_apply]

end TauCeti
