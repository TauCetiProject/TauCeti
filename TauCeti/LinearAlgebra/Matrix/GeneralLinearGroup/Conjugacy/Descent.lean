/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.AEval.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Similarity and conjugacy descent over a field (Noether–Deuring theorem)

Two square matrices over a field `k₀` that become similar over a nonzero commutative `k₀`-algebra
`k'`, for example over a field extension, are already similar over `k₀` (the matrix case of the
**Noether–Deuring theorem**); in particular, two elements of `GL_n(k₀)` that are conjugate in
`GL_n(k')` are already conjugate in `GL_n(k₀)`.

For a finite field extension the proof restricts scalars of the associated `k'[X]`-module
`Module.AEval'` to `k₀[X]`, identifies it with `[k' : k₀]` copies of the base evaluation module
(`Matrix.nonempty_aeval_map_linearEquiv_fun`), and cancels the direct-power factor by
Krull–Schmidt (`LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv`).

The general case reduces to this one. The entries of an intertwining invertible matrix and of
its inverse generate an algebra of finite type over `k₀`, and the residue field of a maximal ideal
of this algebra is a finite extension of `k₀` over which the two matrices are similar.

## Main results

* `Matrix.exists_gl_mul_eq_mul_of_map`: similarity descent for square matrices from a nonzero
  commutative `k₀`-algebra `k'` (Noether–Deuring).
* `Matrix.GeneralLinearGroup.isConj_of_isConj_map`: conjugacy in `GL_n(k')` implies conjugacy in
  `GL_n(k₀)` for each nonzero commutative `k₀`-algebra `k'`.
* `Matrix.GeneralLinearGroup.isConj_map_iff`: two elements of `GL_n(k₀)` are conjugate in
  `GL_n(k')` if and only if they are conjugate in `GL_n(k₀)`.
* `Matrix.GeneralLinearGroup.exists_isConj_map_iff`: an invertible matrix is conjugate to an
  invertible matrix over a smaller field exactly when it is conjugate to some matrix over it.

## References

* C. W. Curtis, I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open Matrix Module Polynomial TauCeti

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Fintype n] [DecidableEq n]

/-- The case of a finite field extension in `Matrix.exists_gl_mul_eq_mul_of_map`. -/
private theorem exists_gl_mul_eq_mul_of_map_of_finite [Field k'] [Algebra k₀ k']
    [Module.Finite k₀ k'] {A B : Matrix n n k₀}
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

variable [CommRing k'] [Nontrivial k'] [Algebra k₀ k']

/-- **Noether–Deuring similarity descent for square matrices.** If `A, B : Matrix n n k₀` are
intertwined by an invertible matrix over a nonzero commutative `k₀`-algebra `k'`, then they are
already intertwined by an invertible matrix over `k₀`. For example, `k'` can be any field extension
of `k₀`, not necessarily algebraic. -/
theorem exists_gl_mul_eq_mul_of_map {A B : Matrix n n k₀}
    (h : ∃ P : GL n k', (P : Matrix n n k') * A.map (algebraMap k₀ k') =
      B.map (algebraMap k₀ k') * (P : Matrix n n k')) :
    ∃ Q : GL n k₀, (Q : Matrix n n k₀) * A = B * (Q : Matrix n n k₀) := by
  obtain ⟨P, hP⟩ := h
  -- The matrix `P` is defined over a subalgebra `S` of finite type.
  obtain ⟨S, hS, hle⟩ := GeneralLinearGroup.exists_fg_le_range_map_val (R := k₀)
    (inferInstance : (Subgroup.zpowers P).FG)
  have hval : (S.val : S →+* k') = algebraMap S k' := by
    rw [Subalgebra.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_comp]
  rw [hval] at hle
  obtain ⟨P', rfl⟩ := hle (Subgroup.mem_zpowers P)
  have : Algebra.FiniteType k₀ S := S.fg_iff_finiteType.mp hS
  have hP' : P'.val * A.map (algebraMap k₀ S) = B.map (algebraMap k₀ S) * P'.val := by
    refine Matrix.map_injective (f := algebraMap S k')
      (FaithfulSMul.algebraMap_injective S k') ?_
    simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using hP
  -- Specialize the intertwining matrix at a maximal ideal of `S`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  have : Module.Finite k₀ (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k₀ (S ⧸ m)
  refine exists_gl_mul_eq_mul_of_map_of_finite ⟨P'.map (algebraMap S (S ⧸ m)), ?_⟩
  simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using
    congrArg (fun M : Matrix n n S ↦ M.map (algebraMap S (S ⧸ m))) hP'

namespace GeneralLinearGroup

/-- Two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` for a nonzero commutative
`k₀`-algebra `k'` are already conjugate in `GL_n(k₀)`. -/
theorem isConj_of_isConj_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_mul_of_map (A := γ₁.val) (B := γ₂.val) ⟨P, by
    simpa only [Units.val_mul, val_map_apply] using
      congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hP)⟩
  exact isConj_iff.mpr ⟨Q, mul_inv_eq_iff_eq_mul.mpr
    (Units.ext (by simpa only [Units.val_mul] using hQ))⟩

/-- Two elements of `GL_n(k₀)` are conjugate in `GL_n(k')` for a nonzero commutative `k₀`-algebra
`k'` if and only if they are already conjugate in `GL_n(k₀)`. -/
theorem isConj_map_iff {γ₁ γ₂ : GL n k₀} :
    IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k')) ↔ IsConj γ₁ γ₂ :=
  ⟨isConj_of_isConj_map, fun h ↦ (GeneralLinearGroup.map (algebraMap k₀ k')).map_isConj h⟩

omit [Nontrivial k'] [Algebra k₀ k'] in
/-- Let `f : k₀ →+* k'` be a homomorphism from a field. An invertible matrix over `k'` is conjugate
to the image of an invertible matrix over `k₀` exactly when it is conjugate to the image of some
square matrix over `k₀`. -/
theorem exists_isConj_map_iff {f : k₀ →+* k'} {u : GL n k'} :
    (∃ v : GL n k₀, IsConj (v.map f) u) ↔ ∃ C : Matrix n n k₀, IsConj (C.map f) u.val := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v.val, IsConj.units_val_iff.mpr hv⟩, fun ⟨C, c, hc⟩ ↦ ?_⟩
  have hw : (c⁻¹ * u * c).val = C.map f := by
    rw [mul_assoc, Units.val_mul, Units.val_mul, ← hc.eq, Units.inv_mul_cancel_left]
  obtain ⟨v, hv⟩ : c⁻¹ * u * c ∈ (map f).range :=
    mem_range_map_iff.mpr fun i j ↦ ⟨C i j, by rw [hw, Matrix.map_apply]⟩
  exact ⟨v, hv ▸ isConj_iff.mpr ⟨c, by group⟩⟩

end GeneralLinearGroup

end Matrix
