/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Positive definite completion of one unspecified entry

Let `M` be a square matrix with finite index type over a partially ordered star field in which
addition is monotone (`AddLeftMono`). Suppose that its entries at the two symmetric positions
`(u, v)` and `(v, u)`, `u ≠ v`, are unknown, and that the two principal submatrices avoiding `u` and
avoiding `v` are positive definite. Then the unknown entry can be chosen so that the whole matrix
is positive definite (`Matrix.exists_posDef_completion_of_posDef_submatrix_ne`).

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

* `Matrix.exists_posDef_completion_of_posDef_submatrix_ne`: if `u ≠ v` and the principal
  submatrices of a matrix `M` with finite index type over a partially ordered star field with
  `AddLeftMono` avoiding `u` and avoiding `v` are positive definite, then some positive definite
  matrix agrees with `M` at every position other than `(u, v)` and `(v, u)`.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Section 2.1 (Theorem 2.1.4) and the proof of Theorem 2.2.4.
* R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
-/

public section

namespace Matrix

variable {ι : Type*}

/-- If `N` agrees with `M` away from the positions `(u, v)` and `(v, u)`, and the principal
submatrix of `M` avoiding `w ∈ {u, v}` is positive definite, then so is every principal submatrix
of `N` along an injective family avoiding `w`. -/
private theorem posDef_submatrix_of_apply_eq {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M N : Matrix ι ι R} {u v w : ι}
    (hN : ∀ i j, s(i, j) ≠ s(u, v) → N i j = M i j) (hw : w = u ∨ w = v)
    (hMw : (M.submatrix (Subtype.val : {i // i ≠ w} → ι) Subtype.val).PosDef) {α : Type*}
    {k : α → ι} (hk : Function.Injective k) (hkw : ∀ a, k a ≠ w) : (N.submatrix k k).PosDef := by
  have : N.submatrix k k = (M.submatrix (Subtype.val : {i // i ≠ w} → ι) Subtype.val).submatrix
      (fun a ↦ (⟨k a, hkw a⟩ : {i // i ≠ w})) fun a ↦ (⟨k a, hkw a⟩ : {i // i ≠ w}) := by
    ext a b
    refine hN _ _ fun h ↦ ?_
    have : w ∈ s(k a, k b) := h ▸ by rcases hw with rfl | rfl <;> simp
    rcases Sym2.mem_iff.1 this with h' | h' <;> exact hkw _ h'.symm
  rw [this]
  exact hMw.submatrix (Subtype.coind_injective (p := (· ≠ w)) hkw hk)

/-- **Positive definite completion of one entry.** Let `M` be a matrix with finite index type over
a partially ordered star field with `AddLeftMono`. If the principal submatrices of `M` avoiding
`u` and avoiding `v` are positive definite, `u ≠ v`, then some positive definite matrix agrees
with `M` at every position other than `(u, v)` and `(v, u)`. -/
theorem exists_posDef_completion_of_posDef_submatrix_ne {K : Type*} [Field K] [PartialOrder K]
    [StarRing K] [AddLeftMono K] [Finite ι] {M : Matrix ι ι K} {u v : ι}
    (huv : u ≠ v) (hu : (M.submatrix (Subtype.val : {i // i ≠ u} → ι) Subtype.val).PosDef)
    (hv : (M.submatrix (Subtype.val : {i // i ≠ v} → ι) Subtype.val).PosDef) :
    ∃ N : Matrix ι ι K, N.PosDef ∧ ∀ i j, s(i, j) ≠ s(u, v) → N i j = M i j := by
  classical
  have := Fintype.ofFinite ι
  -- Split the indices into `T = {u, v}` and the rest `S`.
  let p : ι → Prop := fun i ↦ i = u ∨ i = v
  have hS {s : ι} (hs : ¬p s) {i : ι} : s(i, s) ≠ s(u, v) := by
    simp only [p, not_or] at hs
    simp [hs.1, hs.2]
  let C : Matrix {i // ¬p i} {i // ¬p i} K := M.submatrix Subtype.val Subtype.val
  have hC : C.PosDef := hu.submatrix
    (e := fun s : {i // ¬p i} ↦ (⟨s.val, fun h ↦ s.property (Or.inl h)⟩ : {i // i ≠ u}))
    (Subtype.coind_injective _ Subtype.val_injective)
  let B : Matrix {i // p i} {i // ¬p i} K := M.submatrix Subtype.val Subtype.val
  let X : Matrix {i // p i} {i // p i} K := B * C⁻¹ * Bᴴ
  -- Complete the entry `(u, v)` by `X u v`, which makes the Schur complement of `C` diagonal.
  let N : Matrix ι ι K := of fun i j ↦
    if h : p i ∧ p j ∧ i ≠ j then X ⟨i, h.1⟩ ⟨j, h.2.1⟩ else M i j
  have hN (i j : ι) (hij : s(i, j) ≠ s(u, v)) : N i j = M i j := by
    refine dite_eq_right ?_
    rintro ⟨hi | hi, hj | hj, hne⟩ <;> subst hi hj <;> simp_all [Sym2.eq_swap]
  refine ⟨N, ?_, hN⟩
  let e := Equiv.sumCompl p
  let T : Matrix {i // p i} {i // p i} K := (N.submatrix e e).toBlocks₁₁
  have hNe : N.submatrix e e = fromBlocks T B Bᴴ C := by
    refine (fromBlocks_toBlocks _).symm.trans ?_
    congr 1 <;> ext a b
    · simpa [toBlocks₁₂, e, B] using hN _ _ (hS b.property)
    · simpa [toBlocks₂₁, e, B, hN _ _ (Sym2.eq_swap.trans_ne (hS a.property))] using
        (star_apply_eq_of_isHermitian_submatrix_ne huv hu.isHermitian hv.isHermitian
          (hS a.property)).symm
    · simpa [toBlocks₂₂, e, C] using hN _ _ (hS b.property)
  -- the Schur complement `T - X` of `C` is diagonal
  have hoff (t t' : {i // p i}) (htt : id t ≠ id t') : (T - X) t t' = 0 := by
    have : (t : ι) ≠ t' := fun h ↦ htt (Subtype.ext h)
    simp [T, toBlocks₁₁, N, e, this, t.property, t'.property]
  have := hC.isUnit.invertible
  rw [← posDef_submatrix_equiv e, hNe, posDef_fromBlocks₂₂_iff _ _ hC,
    posDef_iff_forall_fiber id hoff]
  -- the diagonal entry at `t` is the Schur complement of `C` in the block of `N` on `{t} ∪ S`,
  -- which avoids the other index `w` of `{u, v}`
  intro t
  refine PosDef.schur_complement₂₂_submatrix ?_
  rw [← hNe, submatrix_submatrix]
  obtain ⟨w, hw, htw, hMw⟩ : ∃ w, p w ∧ (t : ι) ≠ w ∧
      (M.submatrix (Subtype.val : {i // i ≠ w} → ι) Subtype.val).PosDef := by
    rcases t.property with ht | ht
    exacts [⟨v, Or.inr rfl, ht ▸ huv, hv⟩, ⟨u, Or.inl rfl, ht ▸ huv.symm, hu⟩]
  refine posDef_submatrix_of_apply_eq hN hw hMw
    (e.injective.comp (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩)) ?_
  rintro (a | ⟨s, hs⟩) h <;>
    simp only [e, Function.comp_apply, Sum.map_inl, Sum.map_inr, id_eq,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at h
  exacts [htw ((congrArg Subtype.val a.property).symm.trans h), hs (h ▸ hw)]

end Matrix
