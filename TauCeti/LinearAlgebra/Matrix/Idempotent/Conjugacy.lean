/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Conjugacy of idempotent matrices of equal rank

Two idempotent square matrices over a field with the same rank are conjugate by an invertible
matrix (`Matrix.exists_semiconjBy_of_isIdempotentElem`). This is the matrix form of
`Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem`, transported along the action of
matrices on column vectors.

Over a commutative local ring, an idempotent `2 × 2` matrix `p` of trace one is conjugate to
`diag(1, 0)` (`Matrix.exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one`). Writing
`p = !![a, b; c, 1 - a]`, idempotence says `b c = a (1 - a)`; one of `a` and `1 - a` is a unit,
and the columns `p v` and `(1 - p) w` for a suitable basis vector pair `v, w` form a basis of
eigenvectors, with determinant `a` or `-(1 - a)`.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Two idempotent matrices of the same rank are conjugate: `g * q = p * g` for some invertible
`g`. -/
theorem exists_semiconjBy_of_isIdempotentElem {p q : Matrix n n K} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : q.rank = p.rank) :
    ∃ g : GL n K, SemiconjBy (g : Matrix n n K) q p := by
  have hidem {e : Matrix n n K} (he : IsIdempotentElem e) : IsIdempotentElem e.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← mulVecLin_mul, he.eq]
  obtain ⟨e, he⟩ := Module.End.exists_linearEquiv_semiconjBy_of_isIdempotentElem (hidem hp)
    (hidem hq) (by rw [finrank_range_mulVecLin, finrank_range_mulVecLin, h])
  set g : GL n K := TauCeti.matrixLinearEquiv.symm e
  -- The matrix `g` acts on column vectors by `e`.
  have hg : (g : Matrix n n K).mulVecLin = e := LinearMap.ext fun x ↦ by
    have := TauCeti.matrixGeneralLinearEquiv_apply g x
    rw [← MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at this
    rw [mulVecLin_apply, ← this, LinearEquiv.coe_toLinearMap]
  refine ⟨g, toLin'.injective ?_⟩
  rw [toLin'_apply', toLin'_apply', mulVecLin_mul, mulVecLin_mul, hg]
  exact he

end Matrix

namespace Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Over a commutative local ring, an idempotent `2 × 2` matrix `p` of trace one is conjugate to
`diag(1, 0)`: `g * p = diag(1, 0) * g` for some invertible `g`. -/
theorem exists_semiconjBy_of_isIdempotentElem_of_trace_eq_one {p : Matrix (Fin 2) (Fin 2) R}
    (hp : IsIdempotentElem p) (h : p.trace = 1) :
    ∃ g : GL (Fin 2) R, SemiconjBy (g : Matrix (Fin 2) (Fin 2) R) p !![1, 0; 0, 0] := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : R, p = !![a, b; c, d] := ⟨_, _, _, _, p.eta_fin_two⟩
  rw [trace_fin_two_of] at h
  have hp' := hp.eq
  rw [mul_fin_two] at hp'
  have h₀₀ : a * a + b * c = a := by simpa using congrFun (congrFun hp' 0) 0
  have h₀₁ : a * b + b * d = b := by simpa using congrFun (congrFun hp' 0) 1
  have h₁₀ : c * a + d * c = c := by simpa using congrFun (congrFun hp' 1) 0
  have h₁₁ : c * b + d * d = d := by simpa using congrFun (congrFun hp' 1) 1
  -- It suffices to find an invertible `G` with `G * diag(1, 0) = p * G`, and take `g = G⁻¹`.
  suffices ∃ G : GL (Fin 2) R,
      SemiconjBy (G : Matrix (Fin 2) (Fin 2) R) !![1, 0; 0, 0] !![a, b; c, d] by
    obtain ⟨G, hG⟩ := this
    exact ⟨G⁻¹, hG.units_inv_symm_left⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | ha
  · -- The columns `p e₀ = (a, c)` and `(1 - p) e₁ = (-b, a)`.
    have hdet : IsUnit (!![a, -b; c, a] : Matrix (Fin 2) (Fin 2) R).det := by
      rw [det_fin_two_of]
      convert ha using 1
      linear_combination h₀₀
    refine ⟨GeneralLinearGroup.mk'' _ hdet, ?_⟩
    rw [SemiconjBy, GeneralLinearGroup.val_mk'', mul_fin_two, mul_fin_two]
    simp only [EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true]
    exact ⟨⟨by linear_combination -h₀₀, by ring⟩, by linear_combination -h₁₀,
      by linear_combination h₀₀ - a * h⟩
  · -- The columns `p e₁ = (b, d)` and `(1 - p) e₀ = (d, -c)`, where `d = 1 - a`.
    have hdet : IsUnit (!![b, d; d, -c] : Matrix (Fin 2) (Fin 2) R).det := by
      rw [det_fin_two_of]
      convert ha.neg using 1
      linear_combination -h₁₁ - h
    refine ⟨GeneralLinearGroup.mk'' _ hdet, ?_⟩
    rw [SemiconjBy, GeneralLinearGroup.val_mk'', mul_fin_two, mul_fin_two]
    simp only [EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true]
    exact ⟨⟨by linear_combination -h₀₁, by linear_combination h₀₀ - a * h⟩,
      by linear_combination -h₁₁, by ring⟩

end Matrix
