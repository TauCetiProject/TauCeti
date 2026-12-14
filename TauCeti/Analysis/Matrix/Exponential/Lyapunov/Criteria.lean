/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian
public import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Lyapunov stability criteria for real matrices

For a real matrix `A`, the Lyapunov equation is `Aᵀ P + P A = -Q`.

* `Matrix.isHurwitz_iff_exists_posDef_lyapunov` tests stability with one prescribed
  positive definite `Q`. Equivalently every positive definite `Q` must admit a positive
  definite solution `P`, or some positive definite form must decrease strictly.
  The forward proof applies `Matrix.PosDef.lyapunovIntegral` to the real solution from
  `TauCeti.Matrix.lyapunov_eq_iff`, which uses `Matrix.lyapunovIntegral_spec`.
* `Matrix.IsObservable.isHurwitz_iff_exists_posDef` allows the singular weight `Q = Cᵀ C`.
  The proof uses `TauCeti.Matrix.isObservable_map_ofReal_iff` to complexify the pair,
  `Matrix.isObservable_iff_isControllable_transpose` for duality, and
  `Matrix.posDef_reachabilityGramian_iff` for positivity. In the reverse direction
  `Matrix.IsObservable.eq_zero_of_mulVec_eq_smul` excludes invisible eigenvectors.
  Even a semidefinite solution of the inequality suffices in that direction.

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Exercise 5.7.9 and Theorem 18.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] {A Q : Matrix n n ℝ}

/-- For an observable pair over `ℝ` or `ℂ`, a positive semidefinite certificate for
`Dᴴ X + X D ≤ -Cᴴ C` forces every eigenvalue over the same field to have negative real part. -/
theorem IsObservable.re_neg_of_lyapunov {𝕜 : Type*} [RCLike 𝕜] [Fintype p]
    {D X : Matrix n n 𝕜} {C : Matrix p n 𝕜}
    (hC : IsObservable D C) (hX : X.PosSemidef)
    (h : (-(Dᴴ * X + X * D + Cᴴ * C)).PosSemidef) :
    ∀ μ ∈ spectrum 𝕜 D, RCLike.re μ < 0 := by
  intro μ hμ
  obtain ⟨v, hv, hDv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hCv : C *ᵥ v ≠ 0 := fun he => hv (hC.eq_zero_of_mulVec_eq_smul hDv he)
  apply hX.re_neg_of_lyapunov hDv
  have hle := (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  generalize Dᴴ * X + X * D = W at hle ⊢
  simp only [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    star_dotProduct_conjTranspose_mul_mulVec, map_neg, map_add] at hle
  have hpos := (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hCv)).1
  linarith

/-- **Lyapunov criterion with an observable output.** For an observable pair, one may
use the possibly singular forcing matrix `Q = Cᵀ C` in `Aᵀ P + P A = -Q`. -/
theorem IsObservable.isHurwitz_iff_exists_posDef [Fintype p] {C : Matrix p n ℝ}
    (hC : IsObservable A C) :
    A.IsHurwitz ↔ ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -(Cᵀ * C) := by
  have ho := TauCeti.Matrix.isObservable_map_ofReal_iff.mpr hC
  constructor
  · intro hA
    refine ⟨_, ?_, (TauCeti.Matrix.lyapunov_eq_iff hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose,
      map_ofReal_mul]
    have h := (posDef_reachabilityGramian_iff (A := Aᵀ.map ((↑) : ℝ → ℂ))
      (isHurwitz_iff.mp ((isHurwitz_transpose A).mpr hA)) (Cᵀ.map ((↑) : ℝ → ℂ))).mpr
        ((isObservable_iff_isControllable_transpose _ _).mp ho)
    simpa only [reachabilityGramian_def, conjTranspose_map_ofReal_transpose] using h
  · rintro ⟨P, hP, he⟩
    apply isHurwitz_iff.mpr
    apply ho.re_neg_of_lyapunov hP.map_ofReal.posSemidef
    rw [TauCeti.Matrix.map_ofReal_lyapunov_iff, map_ofReal_mul, transpose_map,
      ← conjTranspose_map_ofReal] at he
    rw [he, neg_zero]
    exact PosSemidef.zero

/-- For a fixed positive definite forcing matrix `Q`, stability is equivalent to
solvability of the Lyapunov equation with a positive definite solution. -/
theorem isHurwitz_iff_exists_posDef_lyapunov (A : Matrix n n ℝ) (hQ : Q.PosDef) :
    A.IsHurwitz ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q := by
  constructor
  · intro hA
    refine ⟨_, ?_, (TauCeti.Matrix.lyapunov_eq_iff hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose]
    exact hQ.map_ofReal.lyapunovIntegral (isHurwitz_iff.mp ((isHurwitz_transpose A).mpr hA))
  · rintro ⟨P, hP, h⟩
    apply isHurwitz_iff.mpr
    intro μ hμ
    simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal] at hμ
    obtain ⟨v, hv, hev⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    apply hP.map_ofReal.posSemidef.re_neg_of_lyapunov hev
    have he := add_eq_zero_iff_eq_neg.mp (TauCeti.Matrix.map_ofReal_lyapunov_iff.mp h)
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
theorem isHurwitz_iff_exists_posDef (A : Matrix n n ℝ) :
    A.IsHurwitz ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  constructor
  · intro hA
    obtain ⟨P, hP, he⟩ := (isHurwitz_iff_forall_posDef_exists_posDef A).mp hA 1 PosDef.one
    exact ⟨P, hP, by rw [he, neg_neg]; exact PosDef.one⟩
  · rintro ⟨P, hP, hQ⟩
    exact (isHurwitz_iff_exists_posDef_lyapunov A hQ).mpr ⟨P, hP, (neg_neg _).symm⟩

end Matrix
