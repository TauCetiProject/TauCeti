/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard
import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dimension bounds from the squared norms of inner products

For a finite family `x` of `n` vectors, consider the real matrix `(‖⟪x i, x j⟫‖ ^ 2)`. If its rows
are linearly independent, the family lives in a space of dimension `d` with `2 n ≤ d (d + 1)`
over `ℝ` and `n ≤ d ^ 2` over `ℂ`.

Over `ℝ` the matrix is the entrywise square `G ⊙ G` of the Gram matrix `G`, which has rank at
most `d` (`Matrix.rank_gram_le`), and an entrywise square of a matrix of rank `r` has rank at most
`r (r + 1) / 2` (`Matrix.two_mul_rank_hadamard_self_le`). Over `ℂ` its image in `ℂ`
is the entrywise product `G ⊙ conj G`, of rank at most `d ^ 2` (`Matrix.rank_hadamard_le`).

These are the linear-algebraic halves of the absolute bounds for equiangular lines.

In the case of equality over `ℝ`, `2 n = d (d + 1)`, the `n` functions `⟪x i, ·⟫ ^ 2` are
linearly independent in the space of quadratic forms on the space, of dimension `d (d + 1) / 2`, so
they span it: the squared norm is a linear combination `∑ i, c i ⟪x i, ·⟫ ^ 2`. This is the input
of the equality case of the absolute bound.

## Main results

* `TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq`: over `ℝ`, `2 n ≤ d (d + 1)`.
* `TauCeti.exists_sum_mul_inner_sq_eq_norm_sq_of_linearIndependent_norm_inner_sq`: over `ℝ`,
  when `2 n = d (d + 1)`, `‖y‖ ^ 2 = ∑ i, c i ⟪x i, y⟫ ^ 2` for some coefficients `c`.
* `TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq`: over `ℂ`, `n ≤ d ^ 2`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2.
-/

public section

open Matrix Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*} [Fintype ι]

section Real

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E}

/-- If the rows of the matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a real inner
product space of dimension `d` are linearly independent, then `2 n ≤ d (d + 1)`. -/
theorem two_mul_card_le_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) := by
  classical
  have hG : gram ℝ x ⊙ gram ℝ x = of fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2 := by
    ext i j
    rw [hadamard_apply, gram_apply, of_apply, Real.norm_eq_abs, sq_abs, sq]
  have hu : IsUnit (gram ℝ x ⊙ gram ℝ x) := by
    rw [hG]
    exact linearIndependent_row_iff_isUnit.1 (by rwa [row_of])
  have hd : (gram ℝ x).rank ≤ finrank ℝ E :=
    (rank_gram_le (𝕜 := ℝ) x).trans (Submodule.finrank_le _)
  have h := two_mul_rank_hadamard_self_le (gram ℝ x)
  rw [rank_of_isUnit _ hu] at h
  exact h.trans (Nat.mul_le_mul hd (Nat.add_le_add_right hd 1))

end Real

section Span

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E}

/-- **The case of equality in the real dimension bound.** If the rows of the matrix
`(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a real inner product space of dimension `d`
are linearly independent and `d (d + 1) ≤ 2 n`, so that `2 n = d (d + 1)` by
`TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq`, then the squared norm is a linear
combination of the squares `⟪x i, ·⟫ ^ 2`. In other words, the quadratic form of the identity
operator is a linear combination of those of the orthogonal projections onto the lines spanned by
unit vectors `x i`. -/
theorem exists_sum_mul_inner_sq_eq_norm_sq_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2)
    (hcard : finrank ℝ E * (finrank ℝ E + 1) ≤ 2 * Fintype.card ι) :
    ∃ c : ι → ℝ, ∀ y, ∑ i, c i * ⟪x i, y⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
  classical
  set d := finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  -- The quadratic monomials `y ↦ ⟪b a, y⟫ ⟪b a', y⟫` in the coordinates of `y`, for `a ≤ a'`,
  -- span a space `Q` of dimension at most `d (d + 1) / 2 ≤ n`.
  let mono : Fin d ⊕ FinStrictUpper d → E → ℝ :=
    Sum.elim (fun a y => ⟪b a, y⟫_ℝ ^ 2) fun p y => ⟪b p.val.1, y⟫_ℝ * ⟪b p.val.2, y⟫_ℝ
  have hQ : finrank ℝ (Submodule.span ℝ (Set.range mono)) ≤ Fintype.card ι := by
    refine (finrank_range_le_card mono).trans ?_
    have h2 := Nat.add_one_mul_choose_eq d 1
    rw [Nat.choose_succ_succ, Nat.choose_one_right] at h2
    rw [Fintype.card_sum, card_finStrictUpper, Fintype.card_fin]
    nlinarith
  -- The functions `⟪x i, ·⟫ ^ 2` lie in `Q` ...
  let q : ι → E → ℝ := fun i y => ⟪x i, y⟫_ℝ ^ 2
  have hq (i : ι) : q i ∈ Submodule.span ℝ (Set.range mono) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Sum.elim (fun a => ⟪x i, b a⟫_ℝ ^ 2)
      fun p => 2 * (⟪x i, b p.val.1⟫_ℝ * ⟪x i, b p.val.2⟫_ℝ), ?_⟩
    ext y
    have h := sum_symmetric_pairs
      (fun a a' => ⟪x i, b a⟫_ℝ * ⟪b a, y⟫_ℝ * (⟪x i, b a'⟫_ℝ * ⟪b a', y⟫_ℝ)) fun _ _ => by ring
    simp only [q, mono, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    rw [← b.sum_inner_mul_inner (x i) y, sq, Finset.sum_mul_sum, h, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  -- ... and are linearly independent, as their values at the `x j` are the rows of the matrix.
  have hli : LinearIndependent ℝ q := by
    refine LinearIndependent.of_comp (LinearMap.pi fun j => LinearMap.proj (x j)) ?_
    convert hx using 1
    ext i j
    simp [q, Real.norm_eq_abs, sq_abs]
  -- So they span `Q`, which contains the squared norm.
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range mono)
  have hspan : Submodule.span ℝ (Set.range q) = Submodule.span ℝ (Set.range mono) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 hq))
      (by rwa [finrank_span_eq_card hli])
  have hnorm : (fun y : E => ‖y‖ ^ 2) ∈ Submodule.span ℝ (Set.range q) := by
    rw [hspan, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Sum.elim 1 0, ?_⟩
    ext y
    simp [mono, Fintype.sum_sum_type, OrthonormalBasis.sum_sq_inner_right]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hnorm
  exact ⟨c, fun y => by simpa [q] using congrFun hc y⟩

end Span

section Complex

variable [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {x : ι → E}

/-- If the rows of the real matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a complex
inner product space of dimension `d` are linearly independent, then `n ≤ d ^ 2`. -/
theorem card_le_sq_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℂ‖ ^ 2) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 := by
  classical
  set N : Matrix ι ι ℝ := of fun i j => ‖⟪x i, x j⟫_ℂ‖ ^ 2
  have hmap : N.map (algebraMap ℝ ℂ) = gram ℂ x ⊙ (gram ℂ x).map (starRingEnd ℂ) := by
    ext i j
    simp only [N, map_apply, of_apply, hadamard_apply, gram_apply, Complex.coe_algebraMap,
      Complex.ofReal_pow, Complex.mul_conj']
  have hG : (gram ℂ x).rank ≤ finrank ℂ E :=
    (rank_gram_le (𝕜 := ℂ) x).trans (Submodule.finrank_le _)
  have hN : IsUnit N := linearIndependent_row_iff_isUnit.1 (by simpa only [N, row_of] using hx)
  calc Fintype.card ι = N.rank := (rank_of_isUnit N hN).symm
    _ = (N.map (algebraMap ℝ ℂ)).rank := (rank_map N _).symm
    _ ≤ (gram ℂ x).rank * ((gram ℂ x).map (starRingEnd ℂ)).rank := by
      rw [hmap]
      exact rank_hadamard_le _ _
    _ = (gram ℂ x).rank * (gram ℂ x).rank := by rw [rank_map]
    _ ≤ finrank ℂ E ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hG hG

end Complex

end TauCeti
