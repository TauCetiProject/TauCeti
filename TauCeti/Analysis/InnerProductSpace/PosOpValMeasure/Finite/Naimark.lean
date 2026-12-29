/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Finite.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.Idempotent.Sum

/-!
# Finite-dimensional Naimark dilation

This file proves the finite-dimensional Naimark dilation theorem for `M : FinitePOVM ι Ω` on `ℂ^ι`:
every such POVM is the compression `M.effect i = Vᴴ * Q i * V` of a finite projection-valued
measure `Q` on `ℂᵐ` by an isometry `V : Matrix (Fin m) ι ℂ` (`Vᴴ * V = 1`).

The minimal dilation has dimension `m = ∑ i, (M.effect i).rank`
(`FinitePOVM.exists_minimal_dilation`), which is sharp: every finite projection dilation on `ℂ^κ`
satisfies `∑ i, (M.effect i).rank ≤ Fintype.card κ` (`FinitePOVM.sum_rank_le_card_of_dilation`).
Since `∑ i, (M.effect i).rank ≤ Fintype.card ι * Fintype.card Ω`, this yields
`naimark_dilation_finite`.

The minimal construction applies the rank-sized Gram factorization
`Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le` to obtain
`B i : Matrix (Fin (M.effect i).rank) ι ℂ` with `(B i)ᴴ * B i = M.effect i` and full row rank
(hence surjective `mulVec`), stacks the factors vertically into `V`, and takes `Q i` to be the
diagonal coordinate projector onto the `i`-th block.

## Main declarations

* `FinitePOVM.sum_rank_le_card_of_dilation`: lower bound `∑ i, (M.effect i).rank ≤ Fintype.card κ`
  for every finite projection dilation of `M` on `ℂ^κ`.
* `FinitePOVM.exists_minimal_dilation`: minimal-rank Naimark dilation of dimension
  `∑ i, (M.effect i).rank` with pairwise orthogonal projections and spanning minimality.
* `TauCeti.naimark_dilation_finite`: every `FinitePOVM ι Ω` dilates to a finite PVM on `ℂᵐ` with
  `m ≤ Fintype.card ι * Fintype.card Ω`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix

namespace TauCeti

namespace FinitePOVM

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Dimension lower bound for finite Naimark dilations**: any projection dilation
`M.effect i = Vᴴ * Q i * V` with `Q i` star projections summing to `1` on `ℂ^κ` satisfies
`∑ i, (M.effect i).rank ≤ Fintype.card κ`. -/
theorem sum_rank_le_card_of_dilation (M : FinitePOVM ι Ω)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (Q : Ω → Matrix κ κ ℂ)
    (hQstar : ∀ i, IsStarProjection (Q i)) (hQsum : ∑ i, Q i = 1)
    (hcomp : ∀ i, M.effect i = Vᴴ * Q i * V) :
    ∑ i, (M.effect i).rank ≤ Fintype.card κ := by
  have hrank_le (i : Ω) : (M.effect i).rank ≤ (Q i).rank := by
    rw [hcomp i]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hsum_Q : ∑ i, (Q i).rank = Fintype.card κ := by
    have h := ((Matrix.tfae_orthogonalIdempotents_of_isIdempotentElem_sum Q
      (by rw [hQsum]; exact IsIdempotentElem.one)).out 1 3).mp
      (fun i => (hQstar i).isIdempotentElem)
    rw [hQsum, Matrix.rank_one] at h
    exact h.symm
  exact (Finset.sum_le_sum fun i _ => hrank_le i).trans_eq hsum_Q

private theorem exists_diagonal_indicator_one_mul_sigmaStack_mulVec_eq_single_of_surjective
    {R Ω κ ι : Type*} [NonAssocSemiring R] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Ω → Type*} (B : ∀ i : Ω, Matrix (S i) ι R)
    (hsurj : ∀ i, Function.Surjective (B i).mulVec) (e : (Σ i, S i) ≃ κ) (r : κ) :
    ∃ (i : Ω) (ξ : ι → R),
      (Matrix.diagonal (((fun t => (e.symm t).fst) ⁻¹' {i}).indicator 1) *
        Matrix.sigmaStack B e).mulVec ξ = Pi.single r 1 := by
  classical
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p, e p = r := ⟨e.symm r, e.apply_symm_apply r⟩
  obtain ⟨ξ, hξ⟩ := hsurj i (Pi.single j 1)
  refine ⟨i, ξ, ?_⟩
  rw [Matrix.diagonal_indicator_one_mul_sigmaStack, Matrix.sigmaStack_mulVec]
  ext s
  simp only [Pi.single_apply, ← e.symm_apply_eq]
  rcases e.symm s with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst hi
    simp [congrFun hξ j', Pi.single_apply]
  · simp [hi]

/-- **Minimal-rank finite Naimark dilation**: every `M : FinitePOVM ι Ω` is the compression
`M.effect i = Vᴴ * Q i * V` of a pairwise orthogonal finite PVM `Q` on `ℂᵐ` with
`m = ∑ i, (M.effect i).rank` by an isometry `V : Matrix (Fin m) ι ℂ`, and the ranges of
`Q i * V` span `ℂᵐ`. -/
theorem exists_minimal_dilation (M : FinitePOVM ι Ω) :
    ∃ (V : Matrix (Fin (∑ i, (M.effect i).rank)) ι ℂ)
      (Q : Ω → Matrix (Fin (∑ i, (M.effect i).rank)) (Fin (∑ i, (M.effect i).rank)) ℂ),
      Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1 ∧
      (∀ i, M.effect i = Vᴴ * Q i * V) ∧
      Submodule.span ℂ {v : Fin (∑ i, (M.effect i).rank) → ℂ | ∃ (i : Ω) (ξ : ι → ℂ),
        v = (Q i * V).mulVec ξ} = ⊤ := by
  classical
  choose B hB using fun i =>
    (M.positive i).exists_eq_conjTranspose_mul_self_of_rank_le
      (m := Fin (M.effect i).rank) (by simp)
  have hcard : Fintype.card (Σ i : Ω, Fin (M.effect i).rank) = ∑ i, (M.effect i).rank := by
    simp [Fintype.card_sigma]
  let e := Fintype.equivFinOfCardEq hcard
  let V := Matrix.sigmaStack B e
  let Q : Ω → Matrix (Fin (∑ i, (M.effect i).rank)) (Fin (∑ i, (M.effect i).rank)) ℂ :=
    fun i => Matrix.diagonal (((fun r => (e.symm r).fst) ⁻¹' {i}).indicator 1)
  have hcomp (i : Ω) : Vᴴ * Q i * V = M.effect i :=
    (Matrix.conjTranspose_sigmaStack_mul_diagonal_indicator_one_mul_sigmaStack B e i).trans
      (hB i).symm
  have hQsum : ∑ i, Q i = 1 :=
    Matrix.sum_diagonal_indicator_one_preimage_singleton fun r => (e.symm r).fst
  have hViso : Vᴴ * V = 1 := by
    rw [Matrix.conjTranspose_sigmaStack_mul_sigmaStack]
    simpa only [← hB] using M.complete
  have hsurj (i : Ω) : Function.Surjective (B i).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (by rw [Fintype.card_fin, ← Matrix.rank_conjTranspose_mul_self (B i), ← hB i])
  have hspan : Submodule.span ℂ {v : Fin (∑ i, (M.effect i).rank) → ℂ | ∃ (i : Ω) (ξ : ι → ℂ),
      v = (Q i * V).mulVec ξ} = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin (∑ i, (M.effect i).rank))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨r, rfl⟩
    rw [Pi.basisFun_apply]
    obtain ⟨i, ξ, hξ⟩ :=
      exists_diagonal_indicator_one_mul_sigmaStack_mulVec_eq_single_of_surjective
        B hsurj e r
    exact ⟨i, ξ, hξ.symm⟩
  exact ⟨V, Q, hViso, fun _ => Matrix.isStarProjection_diagonal_indicator_one _,
    fun _ _ hij => Matrix.diagonal_indicator_one_mul_eq_zero_of_disjoint
      (Set.disjoint_singleton.mpr hij |>.preimage _),
    hQsum, fun i => (hcomp i).symm, hspan⟩

end FinitePOVM

/-- **Finite Naimark dilation**: every finite-outcome POVM on `ℂ^ι` with outcomes in `Ω` is the
compression of a finite PVM on `ℂᵐ` by an isometry, with `m ≤ Fintype.card ι * Fintype.card Ω`. -/
theorem naimark_dilation_finite {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (M : FinitePOVM ι Ω) :
    ∃ (m : ℕ) (V : Matrix (Fin m) ι ℂ) (Q : Ω → Matrix (Fin m) (Fin m) ℂ),
      m ≤ Fintype.card ι * Fintype.card Ω ∧ Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧
        ∑ i, Q i = 1 ∧ ∀ i, M.effect i = Vᴴ * Q i * V := by
  obtain ⟨V, Q, hViso, hQstar, _, hQsum, hcomp, _⟩ := M.exists_minimal_dilation
  exact ⟨∑ i, (M.effect i).rank, V, Q, M.sum_rank_le, hViso, hQstar, hQsum, hcomp⟩

end TauCeti
