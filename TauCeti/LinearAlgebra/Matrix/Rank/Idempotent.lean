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
(`Matrix.exists_submatrix_mul_eq_of_isIdempotentElem`). Applied to the projection along the span of
some vectors with given dual linear forms, this completes them to a basis and its dual basis, with
homogeneous vectors and linear forms if the coordinates have degrees and the given vectors and
linear forms are homogeneous (`Matrix.exists_homogeneous_complement_of_mul_eq_one`).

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

/-- Let the coordinates have degrees `d`. Homogeneous vectors `V`, the columns of a matrix, with
dual homogeneous linear forms `Ψ`, `Ψ * V = 1`, can be completed by homogeneous vectors `U` and
homogeneous linear forms `Φ` to a basis and its dual basis. -/
theorem exists_homogeneous_complement_of_mul_eq_one {K X ι : Type*} {n : Type v} [Field K]
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {d : n → X} {d₀ : ι → X}
    {V : Matrix n ι K} {Ψ : Matrix ι n K} (hV : ∀ z s, d z ≠ d₀ s → V z s = 0)
    (hΨ : ∀ s z, d z ≠ d₀ s → Ψ s z = 0) (hΨV : Ψ * V = 1) :
    ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (d₁ : κ → X) (U : Matrix n κ K)
      (Φ : Matrix κ n K), (∀ z w, d z ≠ d₁ w → U z w = 0) ∧ (∀ w z, d z ≠ d₁ w → Φ w z = 0) ∧
        Ψ * U = 0 ∧ Φ * V = 0 ∧ Φ * U = 1 ∧ V * Ψ + U * Φ = 1 := by
  classical
  -- the projection `Q = 1 - V Ψ` along the span of `V` is homogeneous
  let Q : Matrix n n K := 1 - V * Ψ
  have hQ (a b : n) (hab : d a ≠ d b) : Q a b = 0 := by
    simp only [Q, Matrix.sub_apply]
    rw [one_apply_ne fun h ↦ hab (congrArg d h), zero_sub, neg_eq_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases ha : d a = d₀ s
    · rw [hΨ s b fun hb ↦ hab (ha.trans hb.symm), mul_zero]
    · rw [hV a s ha, zero_mul]
  have hΨQ : Ψ * Q = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQV : Q * V = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQQ : IsIdempotentElem Q := .one_sub <| by
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Ψ, hΨV, Matrix.one_mul]
  obtain ⟨κ, _, _, a, Φ, hUΦ, hΦU⟩ := exists_submatrix_mul_eq_of_isIdempotentElem hQQ
  have hUQ : Q.submatrix id a = Q * Q.submatrix id a := by
    rw [← congrArg (· * Q.submatrix id a) hUΦ, Matrix.mul_assoc, hΦU, Matrix.mul_one]
  have hΦQ : Φ = Φ * Q := by rw [← hUΦ, ← Matrix.mul_assoc, hΦU, Matrix.one_mul]
  -- the entries of the `z`th column of `Φ` in the wrong degrees are the coefficients of a linear
  -- relation between the columns of `Q`, as this column expresses the homogeneous vector `Q z`
  have hΦ (w : κ) (z : n) (h : d z ≠ d (a w)) : Φ w z = 0 := by
    let c : κ → K := fun w ↦ if d z = d (a w) then 0 else Φ w z
    have hc : Q.submatrix id a *ᵥ c = 0 := by
      ext b
      by_cases hb : d b = d z
      · refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : d z = d (a w)
        · simp [c, hw]
        · simp [hQ b (a w) (hb ▸ hw)]
      · rw [Pi.zero_apply, ← hQ b z hb, ← congr_fun₂ hUΦ b z, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : d z = d (a w)
        · simp [hQ b (a w) (hw ▸ hb)]
        · simp [c, hw]
    simpa [mulVec_mulVec, hΦU, c, h] using congr_fun (congrArg (Φ *ᵥ ·) hc) w
  refine ⟨κ, inferInstance, inferInstance, d ∘ a, Q.submatrix id a, Φ, fun z w ↦ hQ z (a w), hΦ,
    ?_, ?_, hΦU, ?_⟩
  · rw [hUQ, ← Matrix.mul_assoc, hΨQ, Matrix.zero_mul]
  · rw [hΦQ, Matrix.mul_assoc, hQV, Matrix.mul_zero]
  · rw [hUΦ, add_sub_cancel]

end Matrix
