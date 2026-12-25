/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.LinearAlgebra.Matrix.AEvalBaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Similarity and conjugacy descent over field extensions (Noether–Deuring theorem)

Two square matrices over a field `k₀` that become similar over a finite field extension `k₀ ⊆ k'`
are already similar over `k₀` (the matrix case of the **Noether–Deuring theorem**); in particular,
two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` are already conjugate in `GL_n(k₀)`.
For the general linear group this holds for each field extension. The entries of a conjugating
matrix and of its inverse generate an algebra of finite type over `k₀`, and the residue field of a
maximal ideal of this algebra is a finite extension of `k₀` over which the two elements are
conjugate.

The proof restricts scalars of the associated `k'[X]`-module `Module.AEval'` to `k₀[X]`,
identifies it with `[k' : k₀]` copies of the base evaluation module
(`Matrix.nonempty_aeval_map_linearEquiv_fun`), and cancels the direct-power factor by
Krull–Schmidt (`LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv`).

## Main results

* `Matrix.exists_gl_mul_eq_mul_of_map`: similarity descent for square matrices over a finite field
  extension `k₀ ⊆ k'` (Noether–Deuring).
* `Matrix.GeneralLinearGroup.isConj_of_isConj_map`: conjugacy in `GL_n(k')` implies conjugacy in
  `GL_n(k₀)` for each field extension `k₀ ⊆ k'`.
* `Matrix.GeneralLinearGroup.isConj_map_iff`: two elements of `GL_n(k₀)` are conjugate in
  `GL_n(k')` if and only if they are conjugate in `GL_n(k₀)`.

## References

* C. W. Curtis, I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open Matrix Module Polynomial TauCeti

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k'] [Fintype n] [DecidableEq n]

/-- **Noether–Deuring similarity descent for square matrices.** If `A, B : Matrix n n k₀` are
intertwined by an invertible matrix over a finite field extension `k₀ ⊆ k'`, then they are
already intertwined by an invertible matrix over `k₀`. -/
theorem exists_gl_mul_eq_mul_of_map [Module.Finite k₀ k'] {A B : Matrix n n k₀}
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
  have hQ : (Q : Matrix n n k₀).mulVecLin = e₀.toLinearMap := by
    rw [← Matrix.GeneralLinearGroup.coe_toLin,
      Matrix.GeneralLinearGroup.toLin.apply_symm_apply]
    exact LinearMap.ext fun v ↦ by simp [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv]
  refine ⟨Q, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hQ]
  exact he₀ v

namespace GeneralLinearGroup

/-- Two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` for a field extension `k₀ ⊆ k'`
are already conjugate in `GL_n(k₀)`. -/
theorem isConj_of_isConj_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  -- The matrix `P` is defined over a subalgebra `A` of finite type.
  obtain ⟨A, hA, hle⟩ := exists_fg_le_range_map_val (R := k₀)
    ((Subgroup.fg_iff _).mpr ⟨{P}, (Subgroup.zpowers_eq_closure P).symm, Set.finite_singleton P⟩)
  obtain ⟨P', hPA⟩ : ∃ P' : GL n A, P'.map (algebraMap A k') = P :=
    hle (Subgroup.mem_zpowers P)
  have : Algebra.FiniteType k₀ A := A.fg_iff_finiteType.mp hA
  have hPmul : (P' : Matrix n n A) * (γ₁ : Matrix n n k₀).map (algebraMap k₀ A) =
      (γ₂ : Matrix n n k₀).map (algebraMap k₀ A) * (P' : Matrix n n A) := by
    refine Matrix.map_injective (f := algebraMap A k') Subtype.val_injective ?_
    rw [← hPA] at hP
    have h' := congrArg (fun u : GL n k' ↦ (u : Matrix n n k')) (eq_mul_inv_iff_mul_eq.mp hP.symm)
    simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using h'.symm
  -- Specialize the conjugating matrix at a maximal ideal of `A`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite k₀ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k₀ (A ⧸ m)
  have hPm : (P'.map (algebraMap A (A ⧸ m)) : Matrix n n (A ⧸ m)) *
      (γ₁ : Matrix n n k₀).map (algebraMap k₀ (A ⧸ m)) =
        (γ₂ : Matrix n n k₀).map (algebraMap k₀ (A ⧸ m)) * (P'.map (algebraMap A (A ⧸ m))).val := by
    simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using
      congrArg (fun M : Matrix n n A ↦ M.map (algebraMap A (A ⧸ m))) hPmul
  obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_mul_of_map ⟨_, hPm⟩
  exact isConj_iff.mpr ⟨Q, mul_inv_eq_iff_eq_mul.mpr (Units.ext hQ)⟩

/-- Two elements of `GL_n(k₀)` are conjugate in `GL_n(k')` for a field extension `k₀ ⊆ k'`
if and only if they are already conjugate in `GL_n(k₀)`. -/
theorem isConj_map_iff {γ₁ γ₂ : GL n k₀} :
    IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k')) ↔ IsConj γ₁ γ₂ :=
  ⟨isConj_of_isConj_map, fun h ↦ (GeneralLinearGroup.map (algebraMap k₀ k')).map_isConj h⟩

end GeneralLinearGroup

end Matrix
