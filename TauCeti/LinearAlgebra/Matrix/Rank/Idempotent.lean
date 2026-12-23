/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of idempotent matrices

Square matrices `p` and `q` over a commutative semiring with the strong rank condition with
`p q = q` and `q p = p` have the same rank (`Matrix.rank_eq_of_mul_eq_of_mul_eq`). For
idempotents these equations say that `p` and `q` have the same image.

Over a field, the rank of the coordinate projector `diagonal (s.indicator 1)` is the number of
indices in `s` (`Matrix.rank_diagonal_indicator_one`), and every `k` with `0 < k < card ι` is the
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
theorem rank_diagonal_indicator_one {K ι : Type*} [Field K] [Finite ι] [DecidableEq ι]
    (s : Set ι) [Fintype s] :
    (diagonal (s.indicator 1) : Matrix ι ι K).rank = Fintype.card s := by
  classical
  have := Fintype.ofFinite ι
  rw [rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)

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
  have h (z : n) : ∃ c : κ → K, ∑ i, c i • p.col (a i) = p.col z :=
    (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ Submodule.subset_span ⟨z, rfl⟩ :
      p.col z ∈ Submodule.span K (Set.range (p.col ∘ a)))
  choose c hc using h
  have h1 : p.submatrix id a * of (fun i z ↦ c z i) = p := by
    ext x z
    simpa [Matrix.mul_apply, mul_comm (p _ _)] using congr_fun (hc z) x
  refine ⟨κ, inferInstance, inferInstance, a, of fun i z ↦ c z i, h1, ?_⟩
  -- `U (Φ U) = p U = U`, and the columns of `U` are linearly independent
  have hinj : Function.Injective (p.submatrix id a).mulVec := mulVec_injective_iff.2 hli
  refine ext_of_mulVec_single fun i ↦ hinj ?_
  rw [mulVec_mulVec, ← Matrix.mul_assoc, h1, one_mulVec]
  exact congrArg (· *ᵥ _)
    ((submatrix_mul p p id id a Function.bijective_id).symm.trans (by rw [hp.eq]))

end Matrix
