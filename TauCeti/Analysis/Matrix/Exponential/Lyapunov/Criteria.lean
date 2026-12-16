/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Lyapunov stability criteria for real matrices

A real matrix `A` is Hurwitz if and only if the Lyapunov equation `Aᵀ P + P A = -Q` has a
positive definite solution `P` for a fixed positive definite `Q`
(`Matrix.isHurwitz_iff_exists_posDef_lyapunov`). Equivalently:

* Every positive definite `Q` admits a positive definite solution
  (`Matrix.isHurwitz_iff_forall_posDef_exists_posDef`).
* Some positive definite `P` makes `-(Aᵀ P + P A)` positive definite
  (`Matrix.isHurwitz_iff_exists_posDef_and_neg_lyapunov_posDef`).

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Theorem 18, p. 231.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}

/-- For a fixed positive definite forcing matrix `Q`, stability is equivalent to
solvability of the Lyapunov equation with a positive definite solution. -/
theorem isHurwitz_iff_exists_posDef_lyapunov (A : Matrix n n ℝ) (hQ : Q.PosDef) :
    A.IsHurwitz ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q := by
  constructor
  · intro hA
    refine ⟨_, ?_, (TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose]
    have ht := isHurwitz_iff.mp ((isHurwitz_transpose A).mpr hA)
    rw [Complex.coe_algebraMap] at ht
    exact hQ.map_ofReal.lyapunovIntegral ht
  · rintro ⟨P, hP, h⟩
    rw [isHurwitz_iff, Complex.coe_algebraMap]
    intro μ hμ
    obtain ⟨v, hv, hev⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    rw [← RCLike.re_eq_complex_re]
    apply hP.map_ofReal.posSemidef.re_neg_of_lyapunov hev
    have he := add_eq_zero_iff_eq_neg.mp (TauCeti.Matrix.map_ofReal_lyapunov_iff.mpr h)
    rw [he, neg_mulVec, dotProduct_neg, map_neg]
    exact neg_neg_of_pos (Complex.pos_iff.mp (hQ.map_ofReal.dotProduct_mulVec_pos hv)).1

/-- **Lyapunov's theorem.** Every positive definite forcing has a positive definite
solution exactly when the real matrix is stable. -/
theorem isHurwitz_iff_forall_posDef_exists_posDef (A : Matrix n n ℝ) :
    A.IsHurwitz ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q :=
  ⟨fun h _ hQ => (isHurwitz_iff_exists_posDef_lyapunov A hQ).mp h,
    fun h => (isHurwitz_iff_exists_posDef_lyapunov A PosDef.one).mpr (h 1 PosDef.one)⟩

/-- Stability is equivalent to strict decrease of some positive definite quadratic form. -/
theorem isHurwitz_iff_exists_posDef_and_neg_lyapunov_posDef (A : Matrix n n ℝ) :
    A.IsHurwitz ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  constructor
  · intro hA
    obtain ⟨P, hP, he⟩ := (isHurwitz_iff_forall_posDef_exists_posDef A).mp hA 1 PosDef.one
    exact ⟨P, hP, by rw [he, neg_neg]; exact PosDef.one⟩
  · rintro ⟨P, hP, hQ⟩
    exact (isHurwitz_iff_exists_posDef_lyapunov A hQ).mpr ⟨P, hP, (neg_neg _).symm⟩

end Matrix
