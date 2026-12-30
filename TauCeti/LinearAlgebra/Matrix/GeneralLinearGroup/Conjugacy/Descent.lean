/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring

/-!
# Similarity and conjugacy descent over a field (Noether–Deuring theorem)

Two square matrices over a field `k₀` that become similar over a nonzero commutative `k₀`-algebra
`k'`, for example over a field extension, are already similar over `k₀` (the matrix case of the
**Noether–Deuring theorem**); in particular, two elements of `GL_n(k₀)` that are conjugate in
`GL_n(k')` are already conjugate in `GL_n(k₀)`.

A square matrix `A` over `k₀` is a representation of the monoid `ℕ`, by the powers of `A`, and two
matrices are similar exactly when these representations are equivalent. So this is the
Noether–Deuring theorem for representations of a monoid,
`Representation.nonempty_equiv_of_nonempty_equiv_baseChange`.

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

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Fintype n] [DecidableEq n]

/-- Let `A` and `B` act as representations of the free monoid on one generator, by their powers.
These representations become equivalent over `K` exactly when an invertible matrix over `K`
intertwines `A` and `B`. -/
private theorem nonempty_equiv_powersHom_baseChange_iff (K : Type*) [CommRing K] [Algebra k₀ K]
    (A B : Matrix n n k₀) :
    Nonempty ((Representation.baseChange K (powersHom _ A.mulVecLin)).Equiv
        (Representation.baseChange K (powersHom _ B.mulVecLin))) ↔
      ∃ P : GL n K, P.val * A.map (algebraMap k₀ K) = B.map (algebraMap k₀ K) * P.val := by
  have hpow (M : Matrix n n k₀) (g : Multiplicative ℕ) :
      LinearMap.toMatrix (Pi.basisFun k₀ n) (Pi.basisFun k₀ n) (powersHom _ M.mulVecLin g) =
        M ^ g.toAdd := by
    rw [powersHom_apply, ← Matrix.mulVecLin_pow, LinearMap.toMatrix_eq_toMatrix',
      Matrix.toMatrix'_mulVecLin]
  rw [Representation.nonempty_equiv_baseChange_iff_exists_matrix (Pi.basisFun k₀ n)
    (Pi.basisFun k₀ n)]
  simp only [hpow, Matrix.map_pow]
  exact exists_congr fun P ↦ ⟨fun h ↦ by simpa using h (.ofAdd 1),
    fun h g ↦ SemiconjBy.pow_right h g.toAdd⟩

variable [CommRing k'] [Nontrivial k'] [Algebra k₀ k']

/-- **Noether–Deuring similarity descent for square matrices.** If `A, B : Matrix n n k₀` are
intertwined by an invertible matrix over a nonzero commutative `k₀`-algebra `k'`, then they are
already intertwined by an invertible matrix over `k₀`. For example, `k'` can be any field extension
of `k₀`, not necessarily algebraic. -/
theorem exists_gl_mul_eq_mul_of_map {A B : Matrix n n k₀}
    (h : ∃ P : GL n k', (P : Matrix n n k') * A.map (algebraMap k₀ k') =
      B.map (algebraMap k₀ k') * (P : Matrix n n k')) :
    ∃ Q : GL n k₀, (Q : Matrix n n k₀) * A = B * (Q : Matrix n n k₀) := by
  have h₀ := (nonempty_equiv_powersHom_baseChange_iff k₀ A B).1 <|
    (Representation.nonempty_equiv_baseChange_iff _ _).2 <|
      Representation.nonempty_equiv_of_nonempty_equiv_baseChange _ _
        ((nonempty_equiv_powersHom_baseChange_iff k' A B).2 h)
  simpa using h₀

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
