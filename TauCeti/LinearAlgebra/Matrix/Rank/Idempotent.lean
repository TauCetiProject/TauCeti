/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Ranks of idempotent matrices

Square matrices `p` and `q` over a commutative semiring with the strong rank condition with
`p q = q` and `q p = p` have the same rank (`Matrix.rank_eq_of_mul_eq_of_mul_eq`). For
idempotents these equations say that `p` and `q` have the same image.

The rank of the coordinate projector `diagonal (s.indicator 1)` is the number of indices in `s`
(`Matrix.rank_diagonal_indicator_one`). Over a field, every `k` with `0 < k < card ι` is the
rank of the coordinate projector of a non-empty proper set of indices
(`Matrix.exists_rank_diagonal_indicator_eq`).

Over a field, an idempotent `p` factors through a selection of its columns: `p = U Φ` and `Φ U = 1`,
where the columns of `U` are some of the columns of `p`
(`Matrix.exists_submatrix_mul_eq_of_isIdempotentElem`).

## References

* `Matrix.rank_eq_of_mul_eq_of_mul_eq` follows the rank comparison in
  `New.exists_mem_iwasawaSet_semiconjBy` in `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of
  the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
  descended from grh-lean, https://github.com/lsernau/grh-lean).
-/

public section

universe v

namespace Matrix

/-- Two square matrices `p` and `q` with `p q = q` and `q p = p` (for idempotents, the same image)
have the same rank. -/
theorem rank_eq_of_mul_eq_of_mul_eq {n R : Type*} [Fintype n] [CommSemiring R]
    [StrongRankCondition R] {p q : Matrix n n R} (hpq : p * q = q) (hqp : q * p = p) :
    p.rank = q.rank :=
  le_antisymm (by simpa only [hqp] using rank_mul_le_left q p)
    (by simpa only [hpq] using rank_mul_le_left p q)

/-- The rank of the coordinate projector `diagonal (s.indicator 1)` is the number of indices
in `s`. -/
theorem rank_diagonal_indicator_one {K ι : Type*} [CommSemiring K]
    [StrongRankCondition K] [Finite ι] [DecidableEq ι] (s : Set ι) [Fintype s] :
    (diagonal (s.indicator 1) : Matrix ι ι K).rank = Fintype.card s := by
  classical
  have := Fintype.ofFinite ι
  -- the projector is `P * Pᵀ`, where the columns of `P` are the basis vectors with index in `s`
  let P : Matrix ι s K := of fun i j ↦ if i = j then 1 else 0
  have h₁ : (diagonal (s.indicator 1) : Matrix ι ι K) = P * Pᵀ := by
    ext i j
    by_cases hi : i ∈ s
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, hi⟩ (fun a _ ha ↦ ?_) (by simp)]
      · simp [P, diagonal_apply, hi, eq_comm]
      · simp [P, show i ≠ a from fun h ↦ ha (Subtype.ext h.symm)]
    · have (a : s) : i ≠ a := fun h ↦ hi (h ▸ a.property)
      simp [P, Matrix.mul_apply, diagonal_apply, hi, this]
  have h₂ : Pᵀ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i : ι)] <;>
      simp +contextual [P, Subtype.ext_iff]
  refine le_antisymm (h₁ ▸ (rank_mul_le_left _ _).trans (rank_le_card_width P)) ?_
  calc Fintype.card s = (Pᵀ * (P * Pᵀ) * P).rank := by
        rw [← Matrix.mul_assoc, h₂, Matrix.one_mul, h₂, rank_one]
    _ ≤ (P * Pᵀ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = _ := by rw [h₁]

/-- For `0 < k < card ι` there is a non-empty proper set `s` of indices whose coordinate projector
`diagonal (s.indicator 1)` has rank `k`. -/
theorem exists_rank_diagonal_indicator_eq (K : Type*) {ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card ι) :
    ∃ s : Set ι, s.Nonempty ∧ s ≠ Set.univ ∧
      (diagonal (s.indicator 1) : Matrix ι ι K).rank = k := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := k) (by rw [Finset.card_univ]; exact hk'.le)
  refine ⟨T, Finset.coe_nonempty.2 (Finset.card_pos.1 (hT ▸ hk)), fun h ↦ ?_, ?_⟩
  · rw [Finset.coe_eq_univ] at h
    rw [h, Finset.card_univ] at hT
    exact hk'.ne' hT
  · rw [rank_diagonal_indicator_one, ← hT]
    exact Fintype.card_coe T

/-- An idempotent matrix `p` over a field factors through a selection `a` of its columns: the
matrix `U` of these columns has a left inverse `Φ` with `U * Φ = p`. -/
theorem exists_submatrix_mul_eq_of_isIdempotentElem {K : Type*} {n : Type v} [Field K] [Fintype n]
    {p : Matrix n n K} (hp : IsIdempotentElem p) :
    ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → n) (Φ : Matrix κ n K),
      p.submatrix id a * Φ = p ∧ Φ * p.submatrix id a = 1 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K p.col
  have : Finite κ := .of_injective a ha
  have := Fintype.ofFinite κ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix κ n K, p.submatrix id a * Φ = p :=
    exists_mul_eq_of_range_le fun z ↦ by
      rw [range_mulVecLin]
      exact hspan ▸ Submodule.subset_span ⟨z, rfl⟩
  refine ⟨κ, inferInstance, inferInstance, a, Φ, hΦ, ?_⟩
  -- `U (Φ U) = p U = U`, and the columns of `U` are linearly independent
  have hinj : Function.Injective (p.submatrix id a).mulVec := mulVec_injective_iff.2 hli
  refine mul_left_cancel_of_mulVec_injective hinj ?_
  rw [← Matrix.mul_assoc, hΦ, Matrix.mul_one]
  exact (submatrix_mul p p id id a Function.bijective_id).symm.trans (by rw [hp.eq])

end Matrix
