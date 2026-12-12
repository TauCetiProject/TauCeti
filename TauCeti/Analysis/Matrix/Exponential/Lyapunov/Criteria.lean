/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Exponential.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Control.Hautus
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Lyapunov stability criteria for real matrices

For a real matrix `A` we use the equation `Aᵀ P + P A = -Q`. The spectrum is that of
the complexification, so conjugate pairs of nonreal eigenvalues are included.

* `Matrix.lyapunov_eq_iff` identifies the unique solution for stable `A` by an entrywise
  integral. It applies to arbitrary real `Q`.
* `Matrix.forall_re_neg_iff_exists_posDef_lyapunov` tests stability with one prescribed
  positive definite `Q`. Equivalently one may require solvability for every such `Q`,
  or strict decrease of some positive definite quadratic form.
* `Matrix.IsObservable.forall_re_neg_iff_exists_posDef` allows `Q = Cᵀ C` for an observable
  output. The forward implication uses the reachability Gramian of the transpose pair.
  In the reverse direction even a positive semidefinite certificate of the Lyapunov
  inequality suffices, by `Matrix.IsObservable.re_neg_of_lyapunov` over the complex numbers.

## References

* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Exercise 5.7.9, Lemma 5.7.18
  and Theorem 18.
-/

public section

open MeasureTheory NormedSpace Set
open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- Complexifying the entrywise real Lyapunov integral gives the complex Lyapunov
integral for the transpose. This identity does not require stability. -/
theorem lyapunovIntegral_map_ofReal_transpose (A Q : Matrix n n ℝ) :
    lyapunovIntegral (Aᵀ.map ((↑) : ℝ → ℂ)) (Q.map ((↑) : ℝ → ℂ)) =
      (Matrix.of fun i j =>
        ∫ t in Ioi (0 : ℝ), (exp (t • Aᵀ) * Q * exp (t • A)) i j).map ((↑) : ℝ → ℂ) := by
  have he (M : Matrix n n ℝ) (t : ℝ) :
      exp ((t : ℂ) • M.map ((↑) : ℝ → ℂ)) = (exp (t • M)).map ((↑) : ℝ → ℂ) := by
    rw [← exp_map_ofReal]
    congr 1
    ext i j : 1
    simp
  ext i j : 1
  rw [lyapunovIntegral_apply, map_apply, of_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [conjTranspose_map_ofReal, ← transpose_map, transpose_transpose, he, he,
    ← map_ofReal_mul, ← map_ofReal_mul, map_apply]

variable {A P Q : Matrix n n ℝ}

private theorem re_neg_transpose_map_ofReal
    (hA : ∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0) :
    ∀ μ ∈ spectrum ℂ (Aᵀ.map ((↑) : ℝ → ℂ)), μ.re < 0 := by
  rwa [transpose_map, spectrum_transpose]

omit [DecidableEq n] in
private theorem map_ofReal_lyapunov_iff :
    Aᵀ * P + P * A = -Q ↔
      Aᵀ.map ((↑) : ℝ → ℂ) * P.map ((↑) : ℝ → ℂ) +
        P.map ((↑) : ℝ → ℂ) * (Aᵀ.map ((↑) : ℝ → ℂ))ᴴ + Q.map ((↑) : ℝ → ℂ) = 0 := by
  rw [← add_eq_zero_iff_eq_neg]
  have hinj : Function.Injective (fun M : Matrix n n ℝ => M.map ((↑) : ℝ → ℂ)) :=
    map_injective Complex.ofReal_injective
  rw [← hinj.eq_iff]
  simp only [Matrix.map_add _ Complex.ofReal_add, Matrix.map_zero _ Complex.ofReal_zero,
    map_ofReal_mul, conjTranspose_map_ofReal, ← transpose_map, transpose_transpose]

/-- For a stable real matrix the Lyapunov equation has a unique solution, given by
integration. The forcing matrix `Q` need not be symmetric. -/
theorem lyapunov_eq_iff (hA : ∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0)
    (P Q : Matrix n n ℝ) :
    Aᵀ * P + P * A = -Q ↔
      P = Matrix.of fun i j =>
        ∫ t in Ioi (0 : ℝ), (exp (t • Aᵀ) * Q * exp (t • A)) i j := by
  have h := (lyapunovIntegral_spec (re_neg_transpose_map_ofReal hA) (Q.map ((↑) : ℝ → ℂ))).2
  rw [map_ofReal_lyapunov_iff]
  constructor
  · intro he
    apply map_injective Complex.ofReal_injective
    exact (h.2 _ he).trans (lyapunovIntegral_map_ofReal_transpose A Q)
  · rintro rfl
    rw [← lyapunovIntegral_map_ofReal_transpose]
    exact h.1

omit [DecidableEq n] in
/-- A semidefinite storage form that decreases strictly on an eigenvector forces
its eigenvalue into the open left half-plane. -/
theorem PosSemidef.re_neg_of_lyapunov {D X : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hX : X.PosSemidef) (hv : D *ᵥ v = μ • v)
    (h : (star v ⬝ᵥ (Dᴴ * X + X * D) *ᵥ v).re < 0) : μ.re < 0 := by
  have he : Dᴴ * X + X * D = X * D + (X * D)ᴴ := by
    rw [conjTranspose_mul, hX.isHermitian.eq, add_comm]
  obtain ⟨hle, him⟩ := Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)
  rw [he, star_dotProduct_add_conjTranspose_mulVec, ← mulVec_mulVec, hv, mulVec_smul,
    dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.add_re, Complex.conj_re,
    Complex.mul_re, ← him] at h
  by_contra! hμ
  nlinarith [mul_nonneg hμ hle]

/-- The Lyapunov inequality `Aᴴ P + P A ≤ -Cᴴ C` implies stability for an observable
output. A positive semidefinite certificate suffices. -/
theorem IsObservable.re_neg_of_lyapunov [Fintype p] {D X : Matrix n n ℂ} {C : Matrix p n ℂ}
    (hC : IsObservable D C) (hX : X.PosSemidef)
    (h : (-(Dᴴ * X + X * D + Cᴴ * C)).PosSemidef) :
    ∀ μ ∈ spectrum ℂ D, μ.re < 0 := by
  intro μ hμ
  obtain ⟨v, hv, hDv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hCv : C *ᵥ v ≠ 0 := fun he => hv (hC.eq_zero_of_mulVec_eq_smul hDv he)
  apply hX.re_neg_of_lyapunov hDv
  have hle := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  rw [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
    star_dotProduct_conjTranspose_mul_mulVec, Complex.neg_re, Complex.add_re] at hle
  have hpos := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hCv)).1
  linarith

/-- Observability over the reals is equivalent to observability after complexification. -/
theorem isObservable_map_ofReal_iff [Finite p] {C : Matrix p n ℝ} :
    IsObservable (A.map ((↑) : ℝ → ℂ)) (C.map ((↑) : ℝ → ℂ)) ↔ IsObservable A C := by
  rw [isObservable_iff_forall_rank_fromRows_of_isAlgClosed,
    isObservable_iff_forall_rank_fromRows (L := ℂ)]
  rfl

/-- **Lyapunov criterion with an observable output.** For an observable pair, one may
use the possibly singular form `Cᵀ C` as the right-hand side. -/
theorem IsObservable.forall_re_neg_iff_exists_posDef [Fintype p] {C : Matrix p n ℝ}
    (hC : IsObservable A C) :
    (∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -(Cᵀ * C) := by
  have ho := isObservable_map_ofReal_iff.mpr hC
  constructor
  · intro hA
    refine ⟨_, ?_, (lyapunov_eq_iff hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose,
      map_ofReal_mul]
    have h := (posDef_reachabilityGramian_iff (re_neg_transpose_map_ofReal hA)
      ((C.map ((↑) : ℝ → ℂ))ᵀ)).mpr
        ((isObservable_iff_isControllable_transpose _ _).mp ho)
    simpa only [reachabilityGramian_def, ← transpose_map, conjTranspose_map_ofReal,
      transpose_transpose] using h
  · rintro ⟨P, hP, he⟩
    apply ho.re_neg_of_lyapunov hP.map_ofReal.posSemidef
    rw [map_ofReal_lyapunov_iff, map_ofReal_mul] at he
    rw [conjTranspose_map_ofReal, ← transpose_map, transpose_transpose] at he
    rw [conjTranspose_map_ofReal, conjTranspose_map_ofReal, ← transpose_map, ← transpose_map,
      he, neg_zero]
    exact PosSemidef.zero

/-- For a fixed positive definite forcing matrix `Q`, stability is equivalent to
solvability of the Lyapunov equation with a positive definite solution. -/
theorem forall_re_neg_iff_exists_posDef_lyapunov (A : Matrix n n ℝ) (hQ : Q.PosDef) :
    (∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q := by
  constructor
  · intro hA
    refine ⟨_, ?_, (lyapunov_eq_iff hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose]
    exact hQ.map_ofReal.lyapunovIntegral (re_neg_transpose_map_ofReal hA)
  · rintro ⟨P, hP, h⟩ μ hμ
    obtain ⟨v, hv, hev⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    apply hP.map_ofReal.posSemidef.re_neg_of_lyapunov hev
    have he := map_ofReal_lyapunov_iff.mp h
    rw [conjTranspose_map_ofReal, ← transpose_map, transpose_transpose,
      add_eq_zero_iff_eq_neg] at he
    rw [conjTranspose_map_ofReal, ← transpose_map, he, neg_mulVec, dotProduct_neg, Complex.neg_re]
    exact neg_neg_of_pos (Complex.pos_iff.mp (hQ.map_ofReal.dotProduct_mulVec_pos hv)).1

/-- **Lyapunov's theorem.** Every positive definite forcing has a positive definite
solution exactly when the real matrix is stable. -/
theorem forall_re_neg_iff_forall_posDef_exists_posDef (A : Matrix n n ℝ) :
    (∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0) ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q :=
  ⟨fun h _ hQ => (forall_re_neg_iff_exists_posDef_lyapunov A hQ).mp h,
    fun h => (forall_re_neg_iff_exists_posDef_lyapunov A PosDef.one).mpr (h 1 PosDef.one)⟩

/-- Stability is equivalent to strict decrease of some positive definite quadratic form. -/
theorem forall_re_neg_iff_exists_posDef (A : Matrix n n ℝ) :
    (∀ μ ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), μ.re < 0) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  constructor
  · intro hA
    obtain ⟨P, hP, he⟩ := (forall_re_neg_iff_forall_posDef_exists_posDef A).mp hA 1 PosDef.one
    exact ⟨P, hP, by rw [he, neg_neg]; exact PosDef.one⟩
  · rintro ⟨P, hP, hQ⟩
    exact (forall_re_neg_iff_exists_posDef_lyapunov A hQ).mpr ⟨P, hP, (neg_neg _).symm⟩

end Matrix
