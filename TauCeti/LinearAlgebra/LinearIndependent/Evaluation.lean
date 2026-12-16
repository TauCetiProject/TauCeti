/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Evaluation determinants and linear independence of functions

Over a field, a finite family of functions on an arbitrary set is linearly independent
exactly when some square evaluation matrix is invertible. The forward implication uses
`LinearIndependent.exists_det_submatrix_ne_zero` on the matrix with the functions as rows.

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

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- Functions `v j : X → k` to a field, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
theorem TauCeti.det_eval_eq_zero_iff_not_linearIndependent {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  refine ⟨fun h_det h_indep ↦ ?_, fun h_dep x ↦ ?_⟩
  · have hrow : LinearIndependent k (of v).row := by rwa [row_of]
    obtain ⟨e, he⟩ := hrow.exists_det_submatrix_ne_zero
    have heval : (of v).submatrix id e = (of (flip v ∘ e))ᵀ := by ext; simp [flip]
    rw [heval, det_transpose] at he
    exact he (h_det e)
  · have hcol : (of (flip v ∘ x)).col = LinearMap.funLeft k k x ∘ v := by ext; simp [flip]
    apply det_eq_zero_of_not_linearIndependent_cols
    rw [hcol]
    exact fun h ↦ h_dep (.of_comp (LinearMap.funLeft k k x) h)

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
