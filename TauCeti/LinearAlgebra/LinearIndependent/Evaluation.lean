/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.SeparatingRows

/-!
# Evaluation determinants and linear independence of functions

Over a nontrivial commutative ring, a finite family of independent rows has a nonzero
maximal minor (`LinearIndependent.exists_det_submatrix_ne_zero`). Over a field, a finite
family of functions on an arbitrary set is linearly independent exactly when some square
evaluation matrix is invertible.

Consequently linear independence of functions passes between fields through a common ring of
values: if `v i : X → R` and `f : R →+* k`, `f' : R →+* L` are ring homomorphisms to fields with
`ker f' ≤ ker f`, then independence of the `f ∘ v i` over `k` gives independence of the `f' ∘ v i`
over `L` (`LinearIndependent.map_of_ker_le`). This is how linear independence of characters in
positive characteristic lifts to linear independence of Brauer characters in characteristic zero.

## Provenance

`TauCeti.det_eval_eq_zero_iff_not_linearIndependent` adapts
`New.det_eval_eq_zero_iff_not_linearIndependent` in
`src/Lib/General/LinearAlgebra/MatrixPolynomials.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

This is the usual dual spanning criterion, applied to the determinant.
-/

public section

open Matrix Function

/-- Over a nontrivial commutative ring, a finite family of independent rows has a nonzero
maximal minor, even if the set of columns is infinite. -/
theorem LinearIndependent.exists_det_submatrix_ne_zero {m n R : Type*} [Fintype m]
    [DecidableEq m] [CommRing R] [Nontrivial R] {A : Matrix m n R}
    (h : LinearIndependent R A.row) : ∃ e : m ↪ n, (A.submatrix id e).det ≠ 0 := by
  obtain ⟨N, hN, hcol⟩ := exists_det_ne_zero_cols_of_forall_dotProduct_eq_zero
    (Set.range A.col) fun t ht ↦ by
      apply vecMul_injective_iff.mpr h
      simp only [zero_vecMul]
      exact funext fun j ↦ ht _ ⟨j, rfl⟩
  choose g hg using hcol
  have he : A.submatrix id g = N := by
    ext i j
    exact congrFun (hg j) i
  rw [← he] at hN
  exact ⟨⟨g, injective_col_indices_of_det_submatrix_ne_zero hN⟩, hN⟩

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- Functions `v j : X → k` to a field, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
theorem TauCeti.det_eval_eq_zero_iff_not_linearIndependent {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  refine ⟨fun h_det h_indep ↦ ?_, fun h_dep x ↦ ?_⟩
  · obtain ⟨e, he⟩ := h_indep.exists_det_submatrix_ne_zero (A := of v)
    exact he ((det_transpose (of (flip v ∘ e))).trans (h_det e))
  · -- A relation among the `v i` is a relation among the columns.
    exact det_eq_zero_of_not_linearIndependent_cols fun h_cols ↦
      h_dep (.of_comp (LinearMap.funLeft k k x) h_cols)

/-- **Linear independence descends along ring homomorphisms with nested kernels.** Let
`v i : X → R` be functions to a commutative ring and `f : R →+* k`, `f' : R →+* L` ring
homomorphisms to fields, with every element killed by `f'` also killed by `f`. If the reductions
`f ∘ v i` are linearly independent over `k`, then the images `f' ∘ v i` are linearly independent
over `L`. -/
theorem LinearIndependent.map_of_ker_le {R L ι X : Type*} [CommRing R] [Field L]
    {f : R →+* k} {f' : R →+* L} (hker : RingHom.ker f' ≤ RingHom.ker f) {v : ι → X → R}
    (hv : LinearIndependent k fun i x ↦ f (v i x)) :
    LinearIndependent L fun i x ↦ f' (v i x) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset] at hv ⊢
  intro s
  -- The independent reductions have a square evaluation matrix with nonzero determinant, the
  -- image under `f` of a determinant over `R`; that one is then not killed by `f'` either.
  obtain ⟨x, hx⟩ := not_forall.mp fun H ↦
    TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mp H (hv s)
  let A : Matrix s s R := of fun a b ↦ v b (x a)
  have hfA : f.mapMatrix A = of (flip ((fun i x ↦ f (v i x)) ∘ Subtype.val) ∘ x) := by
    ext; simp [A, flip]
  have hf'A : f'.mapMatrix A = of (flip ((fun i x ↦ f' (v i x)) ∘ Subtype.val) ∘ x) := by
    ext; simp [A, flip]
  have hf : f A.det ≠ 0 := by rwa [RingHom.map_det, hfA]
  have hf' : f' A.det ≠ 0 := fun h ↦ hf (hker h)
  by_contra hdep
  have hx' := TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mpr hdep x
  exact hf' (by rwa [RingHom.map_det, hf'A])
