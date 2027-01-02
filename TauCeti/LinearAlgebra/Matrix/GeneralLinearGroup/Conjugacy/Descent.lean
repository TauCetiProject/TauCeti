/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MatrixAlgebra
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.TensorProduct.ConjugacyDescent

/-!
# Similarity and conjugacy descent over a field (Noether–Deuring theorem)

Two square matrices over a field `k₀` that become similar over a nonzero commutative `k₀`-algebra
`k'`, for example over a field extension, are already similar over `k₀` (the matrix case of the
**Noether–Deuring theorem**); in particular, two elements of `GL_n(k₀)` that are conjugate in
`GL_n(k')` are already conjugate in `GL_n(k₀)`.

This is the case of one element of a matrix algebra in the descent of simultaneous conjugacy in a
finite-dimensional algebra, `TauCeti.exists_units_forall_mul_eq_mul_of_baseChange`.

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

open Matrix TauCeti

open scoped TensorProduct

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Fintype n] [DecidableEq n]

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
  have hmap (M : Matrix n n k₀) :
      matrixEquivTensor n k₀ k' (M.map (algebraMap k₀ k')) = 1 ⊗ₜ M := by
    rw [← AlgEquiv.eq_symm_apply]
    simp
  obtain ⟨Q, hQ⟩ := exists_units_forall_mul_eq_mul_of_baseChange k'
    (a := fun _ : Unit ↦ A) (b := fun _ ↦ B)
    ⟨Units.map (N := k' ⊗[k₀] Matrix n n k₀) (matrixEquivTensor n k₀ k') P, fun _ ↦ by
      simpa [hmap, -matrixEquivTensor_apply] using congrArg (matrixEquivTensor n k₀ k') hP⟩
  exact ⟨Q, hQ ()⟩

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
