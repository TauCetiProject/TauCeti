/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Similarity and conjugacy descent over finite field extensions (Noether–Deuring theorem)

Two square matrices over a field `k₀` that become similar over a finite field extension `k₀ ⊆ k'`
are already similar over `k₀` (the matrix case of the **Noether–Deuring theorem**); in particular,
two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` are already conjugate in `GL_n(k₀)`.

The proof restricts scalars of the associated `k'[X]`-module `Module.AEval'` to `k₀[X]`,
identifies it with `[k' : k₀]` copies of the base evaluation module
(`Matrix.nonempty_aeval_map_linearEquiv_fun`), and cancels the direct-power factor by
Krull–Schmidt (`LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv`).

## Main results

* `Matrix.nonempty_aeval_map_linearEquiv_fun`: restriction of scalars of `Module.AEval'` of a
  square matrix along a finite field extension `k₀ ⊆ k'` decomposes into `[k' : k₀]` copies of the
  base evaluation module.
* `Matrix.exists_gl_mul_eq_mul_of_map`: similarity descent for square matrices over a finite field
  extension `k₀ ⊆ k'` (Noether–Deuring).
* `Matrix.GeneralLinearGroup.isConj_of_isConj_map`: conjugacy in `GL_n(k')` implies conjugacy in
  `GL_n(k₀)` for a finite field extension `k₀ ⊆ k'`.
* `Matrix.GeneralLinearGroup.isConj_map_iff`: two elements of `GL_n(k₀)` are conjugate in
  `GL_n(k')` if and only if they are conjugate in `GL_n(k₀)`.

## References

* C. W. Curtis, I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open Matrix Module Polynomial TauCeti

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

variable [DecidableEq n]

/-- **Noether–Deuring similarity descent for square matrices.** If `A, B : Matrix n n k₀` are
intertwined by an invertible matrix over a finite field extension `k₀ ⊆ k'`, then they are
already intertwined by an invertible matrix over `k₀`. -/
theorem exists_gl_mul_eq_mul_of_map {A B : Matrix n n k₀}
    (h : ∃ P : GL n k', (P : Matrix n n k') * A.map (algebraMap k₀ k') =
      B.map (algebraMap k₀ k') * (P : Matrix n n k')) :
    ∃ Q : GL n k₀, (Q : Matrix n n k₀) * A = B * (Q : Matrix n n k₀) := by
  classical
  obtain ⟨P, hPmul⟩ := h
  let eP : (n → k') ≃ₗ[k₀] (n → k') :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k' (n → k')
      (Matrix.GeneralLinearGroup.toLin P)).restrictScalars k₀
  have heP (w : n → k') : eP w = (P : Matrix n n k') *ᵥ w := by
    simp [eP]
  obtain ⟨eG⟩ := AEval'.nonempty_linearEquiv_iff
    (f := (A.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀)
    (g := (B.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀)
    |>.mpr ⟨eP, fun v ↦ by
      simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, heP,
        Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ v) hPmul⟩
  obtain ⟨e₁⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') A
  obtain ⟨e₂⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') B
  have : FiniteDimensional k₀ (AEval' A.mulVecLin) := (AEval'.of A.mulVecLin).finiteDimensional
  have : IsNoetherian k₀[X] (AEval' A.mulVecLin) :=
    isNoetherian_of_tower k₀ (inferInstance : IsNoetherian k₀ (AEval' A.mulVecLin))
  have : IsArtinian k₀[X] (AEval' A.mulVecLin) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' A.mulVecLin))
  have : Nonempty (Fin (Module.finrank k₀ k')) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := AEval'.nonempty_linearEquiv_iff.mp
    (e₁.symm.trans (eG.trans e₂)).nonempty_linearEquiv_of_fun_linearEquiv
  let Q : GL n k₀ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e₀)
  have hQ : (Q : Matrix n n k₀).mulVecLin = e₀.toLinearMap :=
    congrArg Units.val
      (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e₀))
  refine ⟨Q, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hQ]
  exact he₀ v

namespace GeneralLinearGroup

/-- Two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` for a finite field extension
`k₀ ⊆ k'` are already conjugate in `GL_n(k₀)`. -/
theorem isConj_of_isConj_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  have hPmul : (P : Matrix n n k') * (γ₁ : Matrix n n k₀).map (algebraMap k₀ k') =
      (γ₂ : Matrix n n k₀).map (algebraMap k₀ k') * (P : Matrix n n k') := by
    have h' := congrArg (fun u : GL n k' ↦ (u : Matrix n n k')) (eq_mul_inv_iff_mul_eq.mp hP.symm)
    simpa [mul_assoc] using h'.symm
  obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_mul_of_map ⟨P, hPmul⟩
  exact isConj_iff.mpr ⟨Q, mul_inv_eq_iff_eq_mul.mpr (Units.ext hQ)⟩

/-- Two elements of `GL_n(k₀)` are conjugate in `GL_n(k')` for a finite field extension `k₀ ⊆ k'`
if and only if they are already conjugate in `GL_n(k₀)`. -/
theorem isConj_map_iff {γ₁ γ₂ : GL n k₀} :
    IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k')) ↔ IsConj γ₁ γ₂ :=
  ⟨isConj_of_isConj_map, fun h ↦ (GeneralLinearGroup.map (algebraMap k₀ k')).map_isConj h⟩

end GeneralLinearGroup

end Matrix
