/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Positive definite completion of one unspecified entry

Let `M` be a square matrix whose entries at the two symmetric positions `(u, v)` and `(v, u)`,
`u ≠ v`, are unknown, and suppose that the two principal submatrices avoiding `u` and avoiding `v`
are positive definite. Then the unknown entry can be chosen so that the whole matrix is positive
definite (`Matrix.exists_posDef_completion_of_posDef_submatrix_ne`).

Write `S` for the indices other than `u` and `v`, `C` for the positive definite block of `M` on
`S`, and `B` for the block with rows `u`, `v` and columns `S`. By the Schur complement criterion
`Matrix.posDef_fromBlocks₂₂_iff`, a completion is positive definite exactly when the `2 × 2`
matrix `M_{\{u,v\}} - B C⁻¹ Bᴴ` is. Its diagonal entries are the Schur complements of `C` in the
two principal submatrices on `S ∪ {u}` and `S ∪ {v}`, which are positive by hypothesis, and its
off-diagonal entry vanishes for the choice `x = (B C⁻¹ Bᴴ)_{uv}` of the unknown entry. That
choice is the central completion of the band.

This is the step by which positive definite completions are built on chordal patterns: adding
one edge at a time to a chordal graph specifies one more entry, and only the principal
submatrix on the unique new maximal clique has to be completed.

## Main results

* `Matrix.exists_posDef_completion_of_posDef_submatrix_ne`: if the principal submatrices of `M`
  avoiding `u` and avoiding `v` are positive definite, then some positive definite matrix agrees
  with `M` at every position other than `(u, v)` and `(v, u)`.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Section 2.1 (Theorem 2.1.4) and the proof of Theorem 2.2.4.
* R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
-/

public section

namespace Matrix

variable {K ι : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- The entries of a matrix whose principal submatrices avoiding `u` and avoiding `v` are
Hermitian are conjugate-symmetric away from the positions `(u, v)` and `(v, u)`. -/
private theorem star_apply_eq_of_isHermitian_submatrix_ne {R : Type*} [Star R]
    {M : Matrix ι ι R} {u v : ι}
    (huv : u ≠ v)
    (hu : (M.submatrix (Subtype.val : {i // i ≠ u} → ι) Subtype.val).IsHermitian)
    (hv : (M.submatrix (Subtype.val : {i // i ≠ v} → ι) Subtype.val).IsHermitian)
    {i j : ι} (hij : s(i, j) ≠ s(u, v)) : star (M i j) = M j i := by
  rcases eq_or_ne i u with rfl | hiu
  · rcases eq_or_ne j v with rfl | hjv
    · exact absurd rfl hij
    exact hv.apply ⟨j, hjv⟩ ⟨i, huv⟩
  rcases eq_or_ne j u with rfl | hju
  · rcases eq_or_ne i v with rfl | hiv
    · exact absurd Sym2.eq_swap hij
    exact hv.apply ⟨j, huv⟩ ⟨i, hiv⟩
  exact hu.apply ⟨j, hju⟩ ⟨i, hiu⟩

/-- Let `S = {i // ¬q i}` and `t` with `q t`. If the principal submatrix of `M` avoiding some
`w ∉ S ∪ {t}` is positive definite, then so is the one on `S ∪ {t}`, and the Schur complement of
its block on `S` is the positive number `M t t - (B C⁻¹ Bᴴ) t t`, where `B` is the block of `M`
with rows `{i // q i}` and columns `S` and `C` is its block on `S`. -/
private theorem sub_pos_of_posDef_submatrix_ne [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (q : ι → Prop) [DecidablePred q] {t w : ι}
    (ht : q t) (htw : t ≠ w) (hq : ∀ i, ¬q i → i ≠ w)
    (hw : (M.submatrix (Subtype.val : {i // i ≠ w} → ι) Subtype.val).PosDef) :
    0 < M t t - (M.submatrix (Subtype.val : {i // q i} → ι) (Subtype.val : {i // ¬q i} → ι) *
      (M.submatrix (Subtype.val : {i // ¬q i} → ι) Subtype.val)⁻¹ *
      (M.submatrix (Subtype.val : {i // q i} → ι) (Subtype.val : {i // ¬q i} → ι))ᴴ :
        Matrix {i // q i} {i // q i} K) ⟨t, ht⟩ ⟨t, ht⟩ := by
  -- the principal submatrix on `{t} ∪ S`, indexed by `Unit ⊕ S`
  let g : Unit ⊕ {i // ¬q i} → {i // i ≠ w} :=
    Sum.elim (fun _ ↦ ⟨t, htw⟩) fun s ↦ ⟨s.val, hq _ s.property⟩
  have hg : Function.Injective g := by
    refine Function.Injective.sumElim (fun _ _ _ ↦ rfl)
      (fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)) fun _ s h ↦ s.property ?_
    have : t = s.val := congrArg Subtype.val h
    exact this ▸ ht
  have hblock : (M.submatrix (Subtype.val : {i // i ≠ w} → ι) Subtype.val).submatrix g g =
      fromBlocks (of fun _ _ : Unit ↦ M t t) (of fun _ (s : {i // ¬q i}) ↦ M t s)
        (of fun _ (s : {i // ¬q i}) ↦ M t s)ᴴ (M.submatrix Subtype.val Subtype.val) := by
    ext (_ | i) (_ | j)
    · rfl
    · rfl
    · simpa [g] using (hw.isHermitian.apply ⟨i.val, hq _ i.property⟩ ⟨t, htw⟩).symm
    · rfl
  have hP := hw.submatrix hg
  rw [hblock] at hP
  -- The entry at `()` of the Schur complement `M t t - b C⁻¹ bᴴ` of this block matrix is the
  -- claimed number: its row `b = of fun _ s ↦ M t s` is, by definition, the row of `B` at `t`.
  exact hP.schur_complement₂₂.diag_pos (i := ())

variable [Finite ι]

/-- **Positive definite completion of one entry.** If the principal submatrices of `M` avoiding
`u` and avoiding `v` are positive definite, `u ≠ v`, then some positive definite matrix agrees
with `M` at every position other than `(u, v)` and `(v, u)`. -/
theorem exists_posDef_completion_of_posDef_submatrix_ne {M : Matrix ι ι K} {u v : ι}
    (huv : u ≠ v) (hu : (M.submatrix (Subtype.val : {i // i ≠ u} → ι) Subtype.val).PosDef)
    (hv : (M.submatrix (Subtype.val : {i // i ≠ v} → ι) Subtype.val).PosDef) :
    ∃ N : Matrix ι ι K, N.PosDef ∧ ∀ i j, s(i, j) ≠ s(u, v) → N i j = M i j := by
  classical
  have := Fintype.ofFinite ι
  have hherm {i j : ι} (hij : s(i, j) ≠ s(u, v)) : star (M i j) = M j i :=
    star_apply_eq_of_isHermitian_submatrix_ne huv hu.isHermitian hv.isHermitian hij
  -- Split the indices into `T = {u, v}` and the rest `S`.
  let p : ι → Prop := fun i ↦ i = u ∨ i = v
  have hS {s : ι} (hs : ¬p s) {i : ι} : s(i, s) ≠ s(u, v) := by
    simp only [p, not_or] at hs
    simp [hs.1, hs.2]
  let C : Matrix {i // ¬p i} {i // ¬p i} K := M.submatrix Subtype.val Subtype.val
  have hC : C.PosDef := hu.submatrix
    (e := fun s : {i // ¬p i} ↦ (⟨s.val, fun h ↦ s.property (Or.inl h)⟩ : {i // i ≠ u}))
    fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  let B : Matrix {i // p i} {i // ¬p i} K := M.submatrix Subtype.val Subtype.val
  let X : Matrix {i // p i} {i // p i} K := B * C⁻¹ * Bᴴ
  -- Complete the entry `(u, v)` by `X u v`, which makes the Schur complement of `C` diagonal.
  let N : Matrix ι ι K := of fun i j ↦
    if h : p i ∧ p j ∧ i ≠ j then X ⟨i, h.1⟩ ⟨j, h.2.1⟩ else M i j
  have hN {i j : ι} (hij : s(i, j) ≠ s(u, v)) : N i j = M i j := by
    refine dite_eq_right ?_
    rintro ⟨hi | hi, hj | hj, hne⟩ <;> subst hi hj <;> simp_all [Sym2.eq_swap]
  refine ⟨N, ?_, fun i j ↦ hN⟩
  let e := Equiv.sumCompl p
  have h₁₂ : (N.submatrix e e).toBlocks₁₂ = B := by
    ext t s
    exact hN (hS s.property)
  have h₂₂ : (N.submatrix e e).toBlocks₂₂ = C := by
    ext s s'
    exact hN (hS s'.property)
  have h₂₁ : (N.submatrix e e).toBlocks₂₁ = Bᴴ := by
    ext s t
    have hst : s(s.val, t.val) ≠ s(u, v) := by
      rw [Sym2.eq_swap]
      exact hS s.property
    simpa [toBlocks₂₁, e, hN hst, B] using (hherm (i := t) (j := s) (hS s.property)).symm
  -- the Schur complement of `C` is diagonal, with the positive diagonal entries `M t t - X t t`
  have hschur : (N.submatrix e e).toBlocks₁₁ - X =
      diagonal fun t : {i // p i} ↦ M t t - X t t := by
    ext t t'
    by_cases htt : t = t'
    · subst htt
      simp [toBlocks₁₁, N, e]
    · have : (t : ι) ≠ t' := fun h ↦ htt (Subtype.ext h)
      simp [toBlocks₁₁, N, e, htt, this, t.property, t'.property]
  have := hC.isUnit.invertible
  rw [← posDef_submatrix_equiv e, ← fromBlocks_toBlocks (N.submatrix e e), h₁₂, h₂₁, h₂₂,
    posDef_fromBlocks₂₂_iff _ _ hC, hschur, posDef_diagonal_iff]
  rintro ⟨t, ht | ht⟩
  · exact sub_pos_of_posDef_submatrix_ne M p (Or.inl ht) (ht ▸ huv)
      (fun s hs h ↦ hs (Or.inr h)) hv
  · exact sub_pos_of_posDef_submatrix_ne M p (Or.inr ht) (ht ▸ huv.symm)
      (fun s hs h ↦ hs (Or.inl h)) hu

end Matrix
