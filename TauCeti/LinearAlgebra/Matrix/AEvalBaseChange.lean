/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Polynomial evaluation modules of square matrices

A square matrix `A` over a commutative semiring `R` makes the space of column vectors a module over
`R[X]`, with `X` acting as `A`. Two matrices are conjugate exactly when these modules are isomorphic
(`TauCeti.isConj_matrix_iff_nonempty_linearEquiv`).

For a finite field extension `k₀ ⊆ k'` and a square matrix `M : Matrix n n k₀`, restricting scalars
of the `k'[X]`-module `Module.AEval' (M.map (algebraMap k₀ k')).mulVecLin` to `k₀[X]` yields
`Module.finrank k₀ k'` copies of `Module.AEval' M.mulVecLin`
(`Matrix.nonempty_aeval_map_linearEquiv_fun`).

## Main results

* `TauCeti.isConj_matrix_iff_nonempty_linearEquiv`: over a commutative semiring `R`, two
  matrices are conjugate exactly when their `R[X]`-modules are isomorphic.
* `Matrix.nonempty_aeval_map_linearEquiv_fun`: scalar restriction of `Module.AEval'` of a mapped
  square matrix decomposes into `[k' : k₀]` copies of the base evaluation module.
-/

public section

open Matrix Module Polynomial

/-- Two square matrices over a commutative semiring `R` are conjugate if and only if the
`R[X]`-modules on which `X` acts by these matrices are isomorphic. -/
theorem TauCeti.isConj_matrix_iff_nonempty_linearEquiv {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι R} :
    IsConj A B ↔ Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[R[X]] AEval' (Matrix.toLin' B)) := by
  rw [AEval'.nonempty_linearEquiv_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).toMonoidHom.map_isConj h
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, LinearMap.congr_fun hu.eq⟩
  · rintro ⟨e, he⟩
    have hu : IsConj (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext he⟩
    simpa using (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).symm.toMonoidHom.map_isConj hu

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k'] [Module.Finite k₀ k']
  [Fintype n]

/-- Restricting scalars of the polynomial evaluation module of `M.map (algebraMap k₀ k')` from
`k'[X]` to `k₀[X]` yields `Module.finrank k₀ k'` copies of `AEval' M.mulVecLin`. -/
theorem nonempty_aeval_map_linearEquiv_fun (M : Matrix n n k₀) :
    Nonempty (AEval' ((M.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀)
      ≃ₗ[k₀[X]] (Fin (Module.finrank k₀ k') → AEval' M.mulVecLin)) := by
  let b := Module.finBasis k₀ k'
  let d := Module.finrank k₀ k'
  let coordEquiv : (n → k') ≃ₗ[k₀] (Fin d → n → k₀) :=
    (LinearEquiv.piCongrRight fun _ : n ↦ b.equivFun).trans
      (Matrix.transposeLinearEquiv n (Fin d) k₀ k₀)
  -- Defeq across `piCongrRight`, `transposeLinearEquiv`, and `Matrix` = `· → · → ·`.
  have hcoord_apply (v : n → k') (j : Fin d) (i : n) : coordEquiv v j i = b.equivFun (v i) j := rfl
  have hcoord (w : n → k') (j : Fin d) :
      coordEquiv ((M.map (algebraMap k₀ k')).mulVecLin w) j = M.mulVecLin (coordEquiv w j) := by
    ext i
    simp [hcoord_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, ← Algebra.smul_def]
  let ψ : (n → k') ≃ₗ[k₀] (Fin d → AEval' M.mulVecLin) :=
    coordEquiv.trans (LinearEquiv.piCongrRight fun _ : Fin d ↦ AEval'.of M.mulVecLin)
  refine ⟨LinearEquiv.ofAEval ((M.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀) ψ
    fun w ↦ ?_⟩
  ext j
  simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    Pi.smul_apply, AEval'.X_smul_of]
  exact congrArg (AEval'.of M.mulVecLin) (hcoord w j)

end Matrix
