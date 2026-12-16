/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!

# Commutator and Robertson–Schrödinger uncertainty relations, and canonical eigenvector exclusion

## i. Overview

This file proves the commutator uncertainty inequality on exact operator domains via `LinearPMap`
and `LinearPMap.IsFormalAdjoint`, and eigenvector exclusion for canonical pairs `[P, Q] ψ = i ψ`
on a complex inner-product space. The exclusion uses
`LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul` from
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`.

It also defines expectation, centered image and standard deviation for partial linear operators
on unit vectors (`‖ψ‖ = 1`),
and proves the form uncertainty inequality on `D(A) ∩ D(B)` and the Robertson–Schrödinger
inequality with covariance term on `D(AB) ∩ D(BA)`, both for all real shifts.

## ii. Key results

- `LinearPMap.IsFormalAdjoint.commutator_uncertainty` :
  `(1 / 2) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` on `D(AB) ∩ D(BA)`
  for formally self-adjoint `A, B`.
- `LinearPMap.IsFormalAdjoint.canonical_commutator_lower_bound` :
  `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ - a • ψ‖ * ‖Q ψ - b • ψ‖` for all real `a, b`, for formally
  self-adjoint `P, Q` with `P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`.
- `LinearPMap.IsFormalAdjoint.not_eigenvector_left_and_right_of_canonical_commutator` :
  no nonzero vector in `D(PQ) ∩ D(QP)` with `[P, Q] ψ = I • ψ` for formally self-adjoint
  `P, Q` is an eigenvector of `P` or `Q`.
- `LinearPMap.expectation`, `LinearPMap.centeredApply`, `LinearPMap.stddev` : expectation,
  centered image and standard deviation of a partial linear operator on unit vectors, with
  evaluation lemmas `expectation_def`, `centeredApply_def`, `stddev_def` and `stddev_nonneg`,
  reality `inner_apply_eq_ofReal_expectation`, and `stddev_eq_zero_iff`.
- `LinearPMap.form_uncertainty_le` : for `ψ ∈ D(A) ∩ D(B)` and real shifts `a, b`,
  `|Im ⟪(A - a) ψ, (B - b) ψ⟫| ≤ ‖(A - a) ψ‖ * ‖(B - b) ψ‖`.
- `LinearPMap.IsFormalAdjoint.robertson_schrodinger_le` :
  for formally self-adjoint `A, B : E →ₗ.[ℂ] E`, `ψ` in `D(AB) ∩ D(BA)` and real shifts
  `a, b`, the squared commutator and covariance terms are bounded by
  `(‖(A - a) ψ‖ * ‖(B - b) ψ‖) ^ 2`.
- `LinearPMap.IsFormalAdjoint.robertson_schrodinger_expectation_le` : the `a = ⟨A⟩_ψ`,
  `b = ⟨B⟩_ψ` instance for `‖ψ‖ = 1`, stated with `centeredApply` and `stddev`.

Equality in `form_uncertainty_le` holds exactly in the case of
`TauCeti.abs_im_inner_eq_norm_iff`.

## iii. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.
* M. Cipollina, `Physlib.QuantumMechanics.Operators.Uncertainty` in Physlib
  (https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Operators/Uncertainty.lean):
  Robertson and Robertson–Schrödinger bounds for symmetric partial linear maps. This file proves
  the commutator form and the Robertson–Schrödinger form independently, over Mathlib alone.

-/

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace LinearPMap.IsFormalAdjoint

private lemma two_mul_im_inner_smul_sub_eq_norm_commutator {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    2 * |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im| =
      ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ := by
  set u := (a : ℂ) • ψ - A ⟨ψ, hψA⟩
  set v := (b : ℂ) • ψ - B ⟨ψ, hψB⟩
  have hvA : v ∈ A.domain := A.domain.sub_mem (A.domain.smul_mem _ hψA) hAB
  have huB : u ∈ B.domain := B.domain.sub_mem (B.domain.smul_mem _ hψB) hBA
  have hu : ⟪u, v⟫_ℂ = ⟪ψ, (a : ℂ) • v - A ⟨v, hvA⟩⟫_ℂ := by
    simpa only [Complex.conj_ofReal] using hA.inner_smul_sub_eq (a : ℂ) ⟨ψ, hψA⟩ ⟨v, hvA⟩
  have hv : ⟪v, u⟫_ℂ = ⟪ψ, (b : ℂ) • u - B ⟨u, huB⟩⟫_ℂ := by
    simpa only [Complex.conj_ofReal] using hB.inner_smul_sub_eq (b : ℂ) ⟨ψ, hψB⟩ ⟨u, huB⟩
  have hAv : A ⟨v, hvA⟩ = (b : ℂ) • A ⟨ψ, hψA⟩ - A ⟨B ⟨ψ, hψB⟩, hAB⟩ :=
    A.apply_smul_sub (b : ℂ) hψA hAB hvA
  have hBu : B ⟨u, huB⟩ = (a : ℂ) • B ⟨ψ, hψB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ :=
    B.apply_smul_sub (a : ℂ) hψB hBA huB
  have hcomm : ((a : ℂ) • v - A ⟨v, hvA⟩) - ((b : ℂ) • u - B ⟨u, huB⟩) =
      A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩ := by
    rw [hAv, hBu]
    simp only [u, v]
    module
  have him : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = ((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm v u, Complex.sub_conj]
  have hdiff : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ =
      ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ := by
    rw [hu, hv, ← inner_sub_right, hcomm]
  have hnorm : ‖((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I‖ = 2 * |(⟪u, v⟫_ℂ).im| := by
    simp
  rw [← hnorm, ← him, hdiff]

/-- **Commutator uncertainty inequality** (Teschl, Theorem 8.2): for formally self-adjoint
operators `A, B` and `ψ` in the common product domain `D(AB) ∩ D(BA)`,
`(1 / 2) * ‖⟪ψ, [A, B] ψ⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
public theorem commutator_uncertainty {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ := by
  rw [← two_mul_im_inner_smul_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA,
    norm_sub_rev (A ⟨ψ, hψA⟩), norm_sub_rev (B ⟨ψ, hψB⟩)]
  linarith [TauCeti.abs_im_inner_le_norm ((a : ℂ) • ψ - A ⟨ψ, hψA⟩)
    ((b : ℂ) • ψ - B ⟨ψ, hψB⟩)]

/-- **Homogeneous canonical commutator bound**: if `P, Q` are formally self-adjoint with
`P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`, then for all real `a, b`,
`(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ - a • ψ‖ * ‖Q ψ - b • ψ‖`. For a unit vector `ψ` and `a, b` the
expectations of `P, Q`, the right side is the uncertainty product `Δ_ψ P · Δ_ψ Q`, so
`Δ_ψ P · Δ_ψ Q ≥ ½`; for a nonzero `ψ`, divide by `‖ψ‖²`. -/
public theorem canonical_commutator_lower_bound {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) (a b : ℝ) {ψ : E}
    (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ⟨ψ, hψP⟩ - (a : ℂ) • ψ‖ * ‖Q ⟨ψ, hψQ⟩ - (b : ℂ) • ψ‖ := by
  have h := commutator_uncertainty hP hQ a b hψP hψQ hPQ_dom hQP_dom
  simpa [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul] using h

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` in `D(PQ) ∩ D(QP)` with
`P (Q ψ) - Q (P ψ) = I • ψ` for formally self-adjoint `P, Q` cannot be an eigenvector of `P` or
of `Q`. -/
public theorem not_eigenvector_left_and_right_of_canonical_commutator {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) {ψ : E}
    (hψ : ψ ≠ 0) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (¬ ∃ lam : ℂ, P ⟨ψ, hψP⟩ = lam • ψ) ∧ (¬ ∃ lam : ℂ, Q ⟨ψ, hψQ⟩ = lam • ψ) := by
  have h1 : ⟪ψ, P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩⟫_ℂ ≠ 0 := by
    rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    exact mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψ)))
  have h2 : ⟪ψ, Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ - P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩⟫_ℂ ≠ 0 := by
    rw [← neg_sub (P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩) (Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩), inner_neg_right,
      neg_ne_zero]
    exact h1
  exact ⟨fun ⟨_, h⟩ =>
      h1 (hP.inner_commutator_eq_zero_of_apply_eq_smul hψP hψQ hPQ_dom hQP_dom h),
    fun ⟨_, h⟩ =>
      h2 (hQ.inner_commutator_eq_zero_of_apply_eq_smul hψQ hψP hQP_dom hPQ_dom h)⟩

end LinearPMap.IsFormalAdjoint

namespace LinearPMap

/-! ### Expectation, standard deviation, and uncertainty inequalities -/

/-- The real expectation value `Re ⟪ψ, A ψ⟫_ℂ` of a partial linear operator `A` in a unit
vector `ψ ∈ A.domain` with `‖ψ‖ = 1`. -/
public noncomputable def expectation (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) (_hψ : ‖ψ‖ = 1) : ℝ :=
  (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re

/-- The centered image `(A - ⟨A⟩_ψ • id) ψ` of a unit vector `ψ ∈ A.domain`. -/
public noncomputable def centeredApply (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) (hψ : ‖ψ‖ = 1) : E :=
  A ⟨ψ, hψA⟩ - (expectation A ψ hψA hψ : ℂ) • ψ

/-- The standard deviation `Δ_ψ A = ‖(A - ⟨A⟩_ψ) ψ‖` in a unit vector `ψ ∈ A.domain`. -/
public noncomputable def stddev (A : E →ₗ.[ℂ] E) (ψ : E)
    (hψA : ψ ∈ A.domain) (hψ : ‖ψ‖ = 1) : ℝ :=
  ‖centeredApply A ψ hψA hψ‖

/-- Evaluation of `expectation`. -/
public theorem expectation_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain)
    (hψ : ‖ψ‖ = 1) :
    expectation A ψ hψA hψ = (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).re := by
  rfl

/-- Evaluation of `centeredApply`. -/
public theorem centeredApply_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain)
    (hψ : ‖ψ‖ = 1) :
    centeredApply A ψ hψA hψ = A ⟨ψ, hψA⟩ - (expectation A ψ hψA hψ : ℂ) • ψ := by
  rfl

/-- Evaluation of `stddev`. -/
public theorem stddev_def (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain)
    (hψ : ‖ψ‖ = 1) :
    stddev A ψ hψA hψ = ‖centeredApply A ψ hψA hψ‖ := by
  rfl

/-- The standard deviation is nonnegative. -/
public theorem stddev_nonneg (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain)
    (hψ : ‖ψ‖ = 1) :
    0 ≤ stddev A ψ hψA hψ :=
  norm_nonneg _

/-- For a formally self-adjoint `A`, the diagonal inner product is the real expectation. -/
public theorem inner_apply_eq_ofReal_expectation {A : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (ψ : E) (hψA : ψ ∈ A.domain) (hψ : ‖ψ‖ = 1) :
    (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ) = ((expectation A ψ hψA hψ : ℝ) : ℂ) := by
  have him : (⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ).im = 0 := hA.im_inner_self_apply ⟨ψ, hψA⟩
  rw [expectation_def]
  apply Complex.ext
  · simp
  · rw [him, Complex.ofReal_im]

/-- The standard deviation vanishes exactly when `ψ` is an eigenvector for the expectation. -/
public theorem stddev_eq_zero_iff (A : E →ₗ.[ℂ] E) (ψ : E) (hψA : ψ ∈ A.domain)
    (hψ : ‖ψ‖ = 1) :
    stddev A ψ hψA hψ = 0 ↔ A ⟨ψ, hψA⟩ = (expectation A ψ hψA hψ : ℂ) • ψ := by
  rw [stddev_def, norm_eq_zero, centeredApply_def, sub_eq_zero]

/-- **Form uncertainty inequality** on exact domains: for `ψ ∈ D(A) ∩ D(B)` and real shifts
`a, b`, `|Im ⟪(A - a) ψ, (B - b) ψ⟫| ≤ ‖(A - a) ψ‖ * ‖(B - b) ψ‖`, by Cauchy–Schwarz. -/
public theorem form_uncertainty_le {A B : E →ₗ.[ℂ] E} (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    |(⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).im| ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ :=
  TauCeti.abs_im_inner_le_norm _ _

namespace IsFormalAdjoint

/-- **Robertson–Schrödinger uncertainty inequality** on exact operator domains: for formally
self-adjoint `A, B : E →ₗ.[ℂ] E`, `ψ` in `D(AB) ∩ D(BA)` and real shifts `a, b`,
`((1/2) * ‖⟪ψ, [A, B] ψ⟫‖)² + (Re ⟪(A - a) ψ, (B - b) ψ⟫)² ≤ (‖(A - a) ψ‖ * ‖(B - b) ψ‖)²`. -/
public theorem robertson_schrodinger_le {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ((1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖) ^ 2 +
        (⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).re ^ 2 ≤
      (‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖) ^ 2 := by
  have hcomm := two_mul_im_inner_smul_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA
  have hrev : (⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ) =
      (⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ) := by
    rw [show A ⟨ψ, hψA⟩ - (a : ℂ) • ψ = -((a : ℂ) • ψ - A ⟨ψ, hψA⟩) by abel,
      show B ⟨ψ, hψB⟩ - (b : ℂ) • ψ = -((b : ℂ) • ψ - B ⟨ψ, hψB⟩) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  have hsq : ((1 / 2 : ℝ) * (2 * |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩,
      (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im|)) ^ 2 =
      (⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * (2 * |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩,
        (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im|) =
        |(⟪(a : ℂ) • ψ - A ⟨ψ, hψA⟩, (b : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im| := by ring
    rw [hhalf, sq_abs]
  rw [← hcomm, hrev, hsq, norm_sub_rev (A ⟨ψ, hψA⟩), norm_sub_rev (B ⟨ψ, hψB⟩)]
  exact TauCeti.im_sq_add_re_sq_le_norm_sq_mul_norm_sq _ _

/-- **Robertson–Schrödinger inequality at the expectations**: the `a = ⟨A⟩_ψ`, `b = ⟨B⟩_ψ`
instance of `robertson_schrodinger_le` for `‖ψ‖ = 1`, stated with `centeredApply` and
`stddev`. -/
public theorem robertson_schrodinger_expectation_le {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) (hψ : ‖ψ‖ = 1)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ((1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖) ^ 2 +
        (⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).re ^ 2 ≤
      (stddev A ψ hψA hψ * stddev B ψ hψB hψ) ^ 2 := by
  have h := robertson_schrodinger_le hA hB
    (expectation A ψ hψA hψ) (expectation B ψ hψB hψ) hψA hψB hAB hBA
  simpa [centeredApply, stddev] using h

end IsFormalAdjoint

end LinearPMap

end ComplexSpace
