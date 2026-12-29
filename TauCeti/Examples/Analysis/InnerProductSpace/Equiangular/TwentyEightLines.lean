/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph

import TauCeti.Analysis.InnerProductSpace.Equiangular.AbsoluteBound
import TauCeti.Analysis.InnerProductSpace.Equiangular.Neumann
import TauCeti.Analysis.InnerProductSpace.Equiangular.RelativeBound
import TauCeti.Analysis.InnerProductSpace.Projection.Constant
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.TwoGraph
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

/-!
# The 28 equiangular lines in dimension seven

For a two-element subset `s` of `{0, …, 7}`, let `v s` be the vector of `ℝ⁸` with coordinates `3`
on `s` and `-1` off `s`. These 28 vectors lie in the hyperplane of coordinate sum zero, of
dimension `7`; they have squared norm `24`, and two of them have inner product `16 k - 8`, where
`k ≤ 1` is the number of common points of their subsets. Normalised, they are 28 unit vectors with
mutual inner products `±1/3` (`TauCeti.Examples.isEquiangular_twentyEightLines`), and the sign
graph joins two subsets exactly when they are disjoint: it is the Kneser graph `KG(8, 2)`
(`TauCeti.Examples.signGraph_twentyEightLines`).

This is the largest equiangular system in dimension seven, and it illustrates the whole theory:

* `2 · 28 = 7 · 8`, so the absolute bound is attained, and `(d + 2) α² = 9 / 9 = 1`;
* `28 (1 - 7 / 9) = 7 (1 - 1 / 9)`, so the relative bound is attained;
* the Seidel matrix `S` of the sign graph satisfies `(S - 9 I) (S + 3 I) = 0`, its eigenvalues `9`
  and `-3` have multiplicities `7` and `21`, and `S² = 27 I + 6 S`, so the two-graph is regular of
  degree `10`;
* `28 > 2 · 7`, and, as Neumann's theorem requires, `1/α = 3` is an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1, Theorem 10.6.1,
  Propositions 10.6.3 and 10.6.4, and Theorem 10.6.4a.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Finset Matrix Module SimpleGraph
open scoped InnerProductSpace

namespace TauCeti.Examples

/-- The vector of `ℝ⁸` with coordinates `3` on `s` and `-1` off `s`. -/
def pairVector (s : Finset (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k => if k ∈ s then 3 else -1

/-- The coordinates of `pairVector s` are `3` on `s` and `-1` off `s`. -/
@[simp]
theorem pairVector_apply (s : Finset (Fin 8)) (k : Fin 8) :
    pairVector s k = if k ∈ s then 3 else -1 :=
  (rfl)

/-- The coordinates of `pairVector s` add up to `4 |s| - 8`. -/
theorem sum_pairVector (s : Finset (Fin 8)) : ∑ k, pairVector s k = 4 * #s - 8 := by
  have h (k : Fin 8) : pairVector s k = (if k ∈ s then 4 else 0) - 1 := by
    rw [pairVector_apply]
    split_ifs <;> norm_num
  rw [sum_congr rfl fun k _ => h k, sum_sub_distrib]
  simp [mul_comm]

/-- The inner product of `pairVector s` and `pairVector t` is `16 |s ∩ t| - 4 |s| - 4 |t| + 8`. -/
theorem inner_pairVector (s t : Finset (Fin 8)) :
    ⟪pairVector s, pairVector t⟫_ℝ = 16 * #(s ∩ t) - 4 * #s - 4 * #t + 8 := by
  have h (k : Fin 8) : ⟪pairVector s k, pairVector t k⟫_ℝ =
      4 * pairVector (s ∩ t) k - pairVector s k - pairVector t k + 3 := by
    by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs, ht] <;> norm_num
  simp only [PiLp.inner_apply, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_pairVector,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The hyperplane of `ℝ⁸` of the vectors with coordinate sum zero, the orthogonal complement of
the all-one vector. -/
noncomputable abbrev sumZeroHyperplane : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) :=
  (ℝ ∙ WithLp.toLp 2 (fun _ => (1 : ℝ)))ᗮ

/-- The hyperplane of coordinate sum zero in `ℝ⁸` has dimension `7`. -/
@[simp]
theorem finrank_sumZeroHyperplane : finrank ℝ sumZeroHyperplane = 7 := by
  rw [EuclideanSpace.finrank_orthogonal_span_const, Fintype.card_fin]

/-- For a two-element subset `s`, the coordinates of `pairVector s` add up to `0`. -/
theorem pairVector_mem_sumZeroHyperplane {s : Finset (Fin 8)} (hs : #s = 2) :
    pairVector s ∈ sumZeroHyperplane := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_const_one_left, sum_pairVector, hs]
  norm_num

/-- The 28 lines: for each two-element subset `s` of `{0, …, 7}`, the unit vector
`pairVector s / √24` of the hyperplane of coordinate sum zero in `ℝ⁸`. -/
noncomputable def twentyEightLines (s : {s : Finset (Fin 8) | #s = 2}) : sumZeroHyperplane :=
  ⟨(√24)⁻¹ • pairVector s,
    sumZeroHyperplane.smul_mem _ (pairVector_mem_sumZeroHyperplane s.property)⟩

/-- The vector of `ℝ⁸` underlying the unit vector `twentyEightLines s` is `pairVector s / √24`. -/
@[simp]
theorem coe_twentyEightLines (s : {s : Finset (Fin 8) | #s = 2}) :
    (twentyEightLines s : EuclideanSpace ℝ (Fin 8)) = (√24)⁻¹ • pairVector s :=
  (rfl)

/-- There are `28` two-element subsets of `{0, …, 7}`. -/
private theorem card_twoSubsets : Fintype.card {s : Finset (Fin 8) | #s = 2} = 28 := by
  simp [Nat.choose_two_right]

/-- Two of the 28 vectors have inner product `(2 |s ∩ t| - 1) / 3`. -/
theorem inner_twentyEightLines (s t : {s : Finset (Fin 8) | #s = 2}) :
    ⟪twentyEightLines s, twentyEightLines t⟫_ℝ = (2 * #((s : Finset (Fin 8)) ∩ t) - 1) / 3 := by
  have h24 : (√24)⁻¹ * (√24)⁻¹ = (24 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [Submodule.coe_inner, coe_twentyEightLines, coe_twentyEightLines, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, h24, inner_pairVector, s.property, t.property]
  ring

/-- Two distinct of the 28 vectors have inner product `-1/3` when their subsets are disjoint, and
`1/3` otherwise. -/
theorem inner_twentyEightLines_of_ne {s t : {s : Finset (Fin 8) | #s = 2}} (hst : s ≠ t) :
    ⟪twentyEightLines s, twentyEightLines t⟫_ℝ =
      if Disjoint (s : Finset (Fin 8)) t then -1 / 3 else 1 / 3 := by
  have hlt : #((s : Finset (Fin 8)) ∩ t) < 2 := Set.powersetCard.card_inter_lt_of_ne hst
  rw [inner_twentyEightLines]
  split_ifs with h
  · rw [disjoint_iff_inter_eq_empty.1 h, card_empty]
    norm_num
  · rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] at h
    rw [show #((s : Finset (Fin 8)) ∩ t) = 1 by omega]
    norm_num

/-- The 28 lines are equiangular with angle `1/3`. -/
theorem isEquiangular_twentyEightLines : IsEquiangular ℝ twentyEightLines (1 / 3) := by
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      inner_twentyEightLines, inter_self, s.property]
    norm_num
  · rw [inner_twentyEightLines_of_ne hst, Real.norm_eq_abs]
    split_ifs <;> norm_num

/-- The sign graph of the 28 lines is the Kneser graph `KG(8, 2)`: two subsets are joined when
they are disjoint. -/
theorem signGraph_twentyEightLines : signGraph twentyEightLines = kneserGraph (Fin 8) 2 := by
  ext s t
  rw [signGraph_adj, kneserGraph_adj]
  refine and_congr_right fun hst => ?_
  rw [inner_twentyEightLines_of_ne hst]
  split_ifs with h <;> norm_num [h]

/-! ### The absolute bound and Neumann's theorem -/

/-- The 28 lines attain the absolute bound: `2 n = d (d + 1)` for `n = 28` and `d = 7`. -/
example : 2 * Fintype.card {s : Finset (Fin 8) | #s = 2} =
    finrank ℝ sumZeroHyperplane * (finrank ℝ sumZeroHyperplane + 1) := by
  rw [card_twoSubsets, finrank_sumZeroHyperplane]

/-- As equality in the absolute bound in dimension `d = 7` requires, `(d + 2) α² = 1`. -/
example : ((finrank ℝ sumZeroHyperplane : ℝ) + 2) * (1 / 3) ^ 2 = 1 :=
  isEquiangular_twentyEightLines.add_two_mul_sq_eq_one (by norm_num)
    (by rw [finrank_sumZeroHyperplane]; norm_num)
    (by rw [card_twoSubsets, finrank_sumZeroHyperplane])

/-- The 28 lines in dimension `7` satisfy `n > 2 d`, and, as Neumann's theorem requires,
`1/α = 3` is an odd integer. -/
example : 2 * finrank ℝ sumZeroHyperplane < Fintype.card {s : Finset (Fin 8) | #s = 2} ∧
    ∃ m : ℕ, Odd m ∧ m * (1 / 3 : ℝ) = 1 := by
  have hn : 2 * finrank ℝ sumZeroHyperplane < Fintype.card {s : Finset (Fin 8) | #s = 2} := by
    rw [card_twoSubsets, finrank_sumZeroHyperplane]
    norm_num
  exact ⟨hn, isEquiangular_twentyEightLines.exists_odd_mul_eq_one hn⟩

/-! ### The relative bound and the Seidel matrix -/

/-- The 28 lines attain the relative bound: `n (1 - d α²) = d (1 - α²)` for `n = 28`, `d = 7` and
`α = 1/3`, which follows from equality in the absolute bound. -/
private theorem card_mul_eq_twentyEightLines :
    (Fintype.card {s : Finset (Fin 8) | #s = 2} : ℝ) *
        (1 - finrank ℝ sumZeroHyperplane * (1 / 3) ^ 2) =
      finrank ℝ sumZeroHyperplane * (1 - (1 / 3) ^ 2) :=
  isEquiangular_twentyEightLines.card_mul_eq_of_finrank_mul_le_two_mul_card (by norm_num)
    (by rw [card_twoSubsets, finrank_sumZeroHyperplane])

/-- The number `ρ = (n - d) / (α d)` of the equality case of the relative bound is `9` for the
28 lines. -/
private theorem card_sub_finrank_div_twentyEightLines :
    ((Fintype.card {s : Finset (Fin 8) | #s = 2} : ℝ) - finrank ℝ sumZeroHyperplane) /
      (1 / 3 * finrank ℝ sumZeroHyperplane) = 9 := by
  rw [card_twoSubsets, finrank_sumZeroHyperplane]
  norm_num

/-- The Seidel matrix `S` of the sign graph of the 28 lines satisfies `(S - 9 I) (S + 3 I) = 0`. -/
theorem seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_twentyEightLines :
    ((signGraph twentyEightLines).seidelMatrix ℝ - (9 : ℝ) • 1) *
      ((signGraph twentyEightLines).seidelMatrix ℝ - (-3 : ℝ) • 1) = 0 := by
  have h := isEquiangular_twentyEightLines.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq
    (by norm_num) card_mul_eq_twentyEightLines
  rwa [card_sub_finrank_div_twentyEightLines, one_div, inv_inv] at h

/-- The Seidel eigenvalues of the sign graph of the 28 lines are `9` and `-3`. -/
example (θ : ℝ) :
    End.HasEigenvalue ((signGraph twentyEightLines).seidelMatrix ℝ).mulVecLin θ ↔
      θ = 9 ∨ θ = -3 :=
  hasEigenvalue_mulVecLin_seidelMatrix_iff (by rw [card_twoSubsets]; norm_num)
    seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_twentyEightLines

/-- The Seidel eigenvalue `9` of the 28 lines has multiplicity `d = 7`. -/
example : finrank ℝ (End.eigenspace ((signGraph twentyEightLines).seidelMatrix ℝ).mulVecLin 9) =
    7 := by
  have h := isEquiangular_twentyEightLines.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq
    (by norm_num) (by rw [finrank_sumZeroHyperplane]; norm_num) card_mul_eq_twentyEightLines
  rwa [card_sub_finrank_div_twentyEightLines, finrank_sumZeroHyperplane] at h

/-- The Seidel eigenvalue `-3 = -1/α` of the 28 lines has multiplicity `n - d = 21`. -/
example : finrank ℝ (End.eigenspace ((signGraph twentyEightLines).seidelMatrix ℝ).mulVecLin
    (-3)) = 21 := by
  have h :=
    isEquiangular_twentyEightLines.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq
      (by norm_num) card_mul_eq_twentyEightLines
  rwa [one_div, inv_inv, card_twoSubsets, finrank_sumZeroHyperplane] at h

/-- At equality in the relative bound with `d + 1 < n` and `n ≠ 2 d`, the Seidel eigenvalues
`ρ = 9` and `-1/α = -3` of the 28 lines are odd integers, as
`TauCeti.IsEquiangular.exists_odd_intCast_eq_of_card_mul_eq` asserts. -/
example : finrank ℝ sumZeroHyperplane + 1 < Fintype.card {s : Finset (Fin 8) | #s = 2} ∧
    Fintype.card {s : Finset (Fin 8) | #s = 2} ≠ 2 * finrank ℝ sumZeroHyperplane ∧
    (∃ k : ℤ, Odd k ∧ (9 : ℝ) = k) ∧ ∃ k : ℤ, Odd k ∧ (-3 : ℝ) = k := by
  have hdn : finrank ℝ sumZeroHyperplane + 1 < Fintype.card {s : Finset (Fin 8) | #s = 2} := by
    rw [card_twoSubsets, finrank_sumZeroHyperplane]
    norm_num
  have h2d : Fintype.card {s : Finset (Fin 8) | #s = 2} ≠ 2 * finrank ℝ sumZeroHyperplane := by
    rw [card_twoSubsets, finrank_sumZeroHyperplane]
    norm_num
  have h := isEquiangular_twentyEightLines.exists_odd_intCast_eq_of_card_mul_eq
    (by rw [finrank_sumZeroHyperplane]; norm_num) card_mul_eq_twentyEightLines hdn h2d
  rw [card_sub_finrank_div_twentyEightLines, one_div, inv_inv] at h
  exact ⟨hdn, h2d, h⟩

/-! ### The two-graph -/

/-- The Seidel matrix `S` of the sign graph of the 28 lines satisfies `S² = 27 I + 6 S`. -/
theorem seidelMatrix_mul_self_signGraph_twentyEightLines :
    (signGraph twentyEightLines).seidelMatrix ℝ * (signGraph twentyEightLines).seidelMatrix ℝ =
      (27 : ℝ) • 1 + (6 : ℝ) • (signGraph twentyEightLines).seidelMatrix ℝ := by
  rw [sub_smul_one_mul_sub_smul_one_eq_zero_iff.1
    seidelMatrix_sub_smul_one_mul_eq_zero_signGraph_twentyEightLines]
  module

/-- The two-graph of the 28 lines is regular of degree `10`:
`S² = 27 I + 6 S = (n - 1) I + (n - 2 - 2 a) S` for `n = 28` and `a = 10`. -/
example : IsRegularTwoGraph (signGraph twentyEightLines).oddTripleSet 10 := by
  rw [isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq (R := ℝ),
    seidelMatrix_mul_self_signGraph_twentyEightLines, card_twoSubsets]
  norm_num

/-- The two-graph of the Kneser graph `KG(8, 2)` is regular of degree `10`. -/
example : IsRegularTwoGraph (kneserGraph (Fin 8) 2).oddTripleSet 10 := by
  rw [← signGraph_twentyEightLines, isRegularTwoGraph_oddTripleSet_iff_seidelMatrix_mul_self_eq
    (R := ℝ), seidelMatrix_mul_self_signGraph_twentyEightLines, card_twoSubsets]
  norm_num

end TauCeti.Examples
