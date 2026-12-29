/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Evaluation determinants and linear independence of functions

A finite family of functions on an arbitrary set is linearly independent exactly when some
square evaluation matrix is invertible. The domain need not be finite.

Linear independence of functions passes between rings through a common ring of values: if
`v i : X → R` and `f : R →+* k`, `f' : R →+* L` are homomorphisms to a nontrivial commutative ring
and to a domain with `ker f' ≤ ker f`, then independence of the `f ∘ v i` over `k` gives
independence of the `f' ∘ v i` over `L` (`LinearIndependent.map_of_ker_le`). This is how linear
independence of characters in positive characteristic lifts to linear independence of Brauer
characters in characteristic zero.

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

/-- Functions `v j : X → k` to a field, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
theorem TauCeti.det_eval_eq_zero_iff_not_linearIndependent {k n : Type*} [Field k] [Fintype n]
    [DecidableEq n] {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  refine ⟨fun h_det h_indep ↦ ?_, fun h_dep x ↦ ?_⟩
  · -- If `v` is independent, the vectors `(v i x)_i` span `n → k`, so the determinant, which is
    -- multilinear in the rows and vanishes on all families of them, would be zero.
    have h_span : Submodule.span k (Set.range (flip v)) = ⊤ :=
      span_flip_eq_top_iff_linearIndependent.2 h_indep
    have h_zero : (detRowAlternating (n := n) (R := k)).toMultilinearMap = 0 :=
      MultilinearMap.ext_of_span_eq_top (fun _ ↦ h_span) h_det
    have h_one : det (1 : Matrix n n k) = 0 := DFunLike.congr_fun h_zero (1 : Matrix n n k)
    simp at h_one
  · -- A relation among the `v i` is a relation among the columns.
    exact det_eq_zero_of_not_linearIndependent_cols fun h_cols ↦
      h_dep (.of_comp (LinearMap.funLeft k k x) h_cols)

/-- **Linear independence descends along ring homomorphisms with nested kernels.** Let
`v i : X → R` be functions to a commutative ring, `f : R →+* k` a homomorphism to a nontrivial
commutative ring and `f' : R →+* L` one to a domain, with every element killed by `f'` also killed
by `f`. If the reductions `f ∘ v i` are linearly independent over `k`, then the images `f' ∘ v i`
are linearly independent over `L`. -/
theorem LinearIndependent.map_of_ker_le {R k L ι X : Type*} [CommRing R] [CommRing k] [Nontrivial k]
    [CommRing L] [IsDomain L] {f : R →+* k} {f' : R →+* L} (hker : RingHom.ker f' ≤ RingHom.ker f)
    {v : ι → X → R} (hv : LinearIndependent k fun i x ↦ f (v i x)) :
    LinearIndependent L fun i x ↦ f' (v i x) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset] at hv ⊢
  intro s
  -- Finitely many independent reductions have a nonzero maximal minor, the image under `f` of a
  -- determinant over `R`; that one is then not killed by `f'` either.
  obtain ⟨e, he⟩ := (hv s).linearIndependent.exists_det_submatrix_ne_zero
    (A := (of fun (i : s) x ↦ v i x).map f)
  rw [← f.map_det_submatrix] at he
  have he' : f' ((of fun (i : s) x ↦ v i x).submatrix id e).det ≠ 0 := fun h ↦ he (hker h)
  rw [f'.map_det_submatrix] at he'
  exact .of_comp (LinearMap.funLeft L L e) (linearIndependent_rows_of_det_ne_zero he')
