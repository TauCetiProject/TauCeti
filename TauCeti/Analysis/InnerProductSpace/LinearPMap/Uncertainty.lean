/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Complex.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!

# Commutator uncertainty relations and canonical eigenvector exclusion

## i. Overview

This file proves the commutator uncertainty inequality on exact operator domains via `LinearPMap`
and `LinearPMap.IsFormalAdjoint`, and eigenvector exclusion for canonical pairs `[P, Q] ψ = i ψ`
on a complex inner-product space. The exclusion uses
`LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul` from
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`.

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
- `LinearPMap.IsFormalAdjoint.robertson_schrodinger_le` :
  for formally self-adjoint `A, B : E →ₗ.[ℂ] E` and a unit vector `ψ` (`‖ψ‖ = 1`) in
  `D(AB) ∩ D(BA)`, the squared commutator and covariance terms are bounded by
  `(stddev A ψ hψA hψ * stddev B ψ hψB hψ) ^ 2`.
- `LinearPMap.IsFormalAdjoint.uncertainty_form_eq_iff_exists_im_smul` and
  `LinearPMap.IsFormalAdjoint.abs_im_lt_of_real_smul` :
  saturation criterion for nonzero standard deviations (`u = (μ * I) • v` for real `μ ≠ 0`).

## iii. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.
* M. Cipollina, `Physlib.QuantumMechanics.Operators.Uncertainty` in Physlib
  (https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Operators/Uncertainty.lean):
  Robertson and Robertson–Schrödinger bounds for symmetric partial linear maps. This file proves
  the commutator form independently, over Mathlib alone.

-/

open Complex InnerProductSpace
open scoped Matrix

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

/-! ### Expectation, standard deviation, Robertson–Schrödinger inequality, and saturation -/

/-- The real expectation value `Re ⟪ψ, A ψ⟫_ℂ` of a partial linear operator `A` in a unit
vector `ψ ∈ A.domain`. -/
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

private lemma im_sq_add_re_sq_le_norm_sq_mul_norm_sq (u v : E) :
    (⟪u, v⟫_ℂ).im ^ 2 + (⟪u, v⟫_ℂ).re ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
  have hcs : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
  have hnsq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul hcs hcs (norm_nonneg _) (by positivity)
    linarith [pow_two ‖⟪u, v⟫_ℂ‖, pow_two ‖u‖, pow_two ‖v‖]
  have hdet : 0 ≤ (Matrix.gram ℂ ![u, v]).det.re := by
    rw [TauCeti.rclike_det_gram_fin_two]
    change 0 ≤ (↑(‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  rw [TauCeti.rclike_det_gram_fin_two] at hdet
  change 0 ≤ (↑(‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2) : ℂ).re at hdet
  rw [Complex.ofReal_re] at hdet
  have hnorm : ‖⟪u, v⟫_ℂ‖ ^ 2 = (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [mul_pow]
  linarith

/-- **Robertson–Schrödinger uncertainty inequality** on exact operator domains: for formally
self-adjoint `A, B : E →ₗ.[ℂ] E` and a unit vector `ψ` (`‖ψ‖ = 1`) in `D(AB) ∩ D(BA)`,
`((1/2) * ‖⟪ψ, [A, B] ψ⟫‖)² + (Re ⟪(A - ⟨A⟩_ψ) ψ, (B - ⟨B⟩_ψ) ψ⟫)² ≤ (Δ_ψ A * Δ_ψ B)²`. -/
public theorem robertson_schrodinger_le {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) {ψ : E} (hψ : ‖ψ‖ = 1)
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    ((1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖) ^ 2 +
        (⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).re ^ 2 ≤
      (stddev A ψ hψA hψ * stddev B ψ hψB hψ) ^ 2 := by
  have hcomm := two_mul_im_inner_smul_sub_eq_norm_commutator hA hB
    (expectation A ψ hψA hψ) (expectation B ψ hψB hψ) hψA hψB hAB hBA
  have him_rev :
      (⟪(expectation A ψ hψA hψ : ℂ) • ψ - A ⟨ψ, hψA⟩,
        (expectation B ψ hψB hψ : ℂ) • ψ - B ⟨ψ, hψB⟩⟫_ℂ).im =
      (⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im := by
    rw [show (expectation A ψ hψA hψ : ℂ) • ψ - A ⟨ψ, hψA⟩ = -centeredApply A ψ hψA hψ by
          simp [centeredApply],
        show (expectation B ψ hψB hψ : ℂ) • ψ - B ⟨ψ, hψB⟩ = -centeredApply B ψ hψB hψ by
          simp [centeredApply],
        inner_neg_left, inner_neg_right, neg_neg]
  rw [← hcomm, him_rev]
  have hsq :
      ((1 / 2 : ℝ) * (2 * |(⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im|)) ^ 2 =
      (⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im ^ 2 := by
    have : (1 / 2 : ℝ) * (2 * |(⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im|) =
        |(⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im| := by ring
    rw [this, sq_abs]
  rw [hsq]
  exact im_sq_add_re_sq_le_norm_sq_mul_norm_sq
    (centeredApply A ψ hψA hψ) (centeredApply B ψ hψB hψ)

/-- **Saturation criterion for the form uncertainty inequality**: when both standard deviations
are nonzero, equality `|Im ⟪u, v⟫_ℂ| = ‖u‖ * ‖v‖` holds if and only if `u = (μ * I) • v` for
some nonzero real number `μ` (imaginary proportionality). -/
public theorem uncertainty_form_eq_iff_exists_im_smul {A B : E →ₗ.[ℂ] E} {ψ : E}
    (hψ : ‖ψ‖ = 1) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hA0 : stddev A ψ hψA hψ ≠ 0) (hB0 : stddev B ψ hψB hψ ≠ 0) :
    |(⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im| =
        stddev A ψ hψA hψ * stddev B ψ hψB hψ ↔
      ∃ μ : ℝ, μ ≠ 0 ∧
        centeredApply A ψ hψA hψ = (μ * Complex.I : ℂ) • centeredApply B ψ hψB hψ := by
  set u := centeredApply A ψ hψA hψ
  set v := centeredApply B ψ hψB hψ
  have hu : ‖u‖ ≠ 0 := hA0
  have hv : ‖v‖ ≠ 0 := hB0
  constructor
  · intro heq
    have hcs_le : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    have him_le : |(⟪u, v⟫_ℂ).im| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_im_le_norm _
    have hnorm_eq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := le_antisymm hcs_le (heq ▸ him_le)
    have hre0 : (⟪u, v⟫_ℂ).re = 0 := by
      have hsq : (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hsq2 : (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [← sq_abs, heq]
        change (‖u‖ * ‖v‖) ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2
        rw [← hnorm_eq]
      nlinarith
    have hdet0 : (Matrix.gram ℂ ![u, v]).det = 0 := by
      rw [TauCeti.rclike_det_gram_fin_two]
      have : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_ℂ‖ ^ 2 = 0 := by
        rw [hnorm_eq, mul_pow, sub_self]
      rw [this]
      simp
    have hnot_li : ¬ LinearIndependent ℂ ![u, v] := by
      intro hli
      exact ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)).2 hli) hdet0
    have hlin : ∃ c : ℂ, c • v = u := by
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨g, hsum, i, hgi⟩ := hnot_li
      rw [Fin.sum_univ_two] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hg0 : g 0 ≠ 0 := by
        intro hg0
        rw [hg0, zero_smul, zero_add] at hsum
        have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv
        have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv_ne
        fin_cases i
        · exact hgi hg0
        · exact hgi hg1
      refine ⟨-(g 0)⁻¹ * g 1, ?_⟩
      have h1 : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hsum
      have := congrArg (fun x ↦ (g 0)⁻¹ • x) h1
      simpa [smul_smul, hg0, mul_neg, neg_smul] using this.symm
    obtain ⟨c, hc⟩ := hlin
    have hinner : ⟪u, v⟫_ℂ = starRingEnd ℂ c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hc, inner_smul_left, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hcre : c.re = 0 := by
      have : (⟪u, v⟫_ℂ).re = c.re * ‖v‖ ^ 2 := by
        rw [hinner]
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre0] at this
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
      exact (mul_eq_zero.mp this.symm).resolve_right hv2
    refine ⟨c.im, ?_, ?_⟩
    · intro him0
      have hc0 : c = 0 := Complex.ext hcre him0
      rw [hc0, zero_smul] at hc
      exact hu (by rw [← hc, norm_zero])
    · rw [← hc]
      congr 1
      exact Complex.ext (by simp [hcre]) (by simp)
  · rintro ⟨μ, -, hEq⟩
    change |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖
    rw [hEq, inner_smul_left, norm_smul, Complex.norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hself : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hself, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have him : ((μ : ℂ) * -Complex.I * ((‖v‖ ^ 2 : ℝ) : ℂ)).im = -(μ * ‖v‖ ^ 2) := by
      simp only [mul_neg, ofReal_pow, neg_mul, neg_im, mul_im, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, zero_mul, add_zero, zero_add, neg_inj,
        mul_eq_mul_left_iff]
      left; norm_cast
    rw [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    ring

/-- **Real proportionality does not saturate the form inequality** when both standard deviations
are nonzero: if `u = (μ : ℂ) • v` for real `μ`, then `Im ⟪u, v⟫_ℂ = 0 < ‖u‖ * ‖v‖`. -/
public theorem abs_im_lt_of_real_smul {A B : E →ₗ.[ℂ] E} {ψ : E}
    (hψ : ‖ψ‖ = 1) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) {μ : ℝ}
    (hA0 : stddev A ψ hψA hψ ≠ 0) (hB0 : stddev B ψ hψB hψ ≠ 0)
    (hEq : centeredApply A ψ hψA hψ = (μ : ℂ) • centeredApply B ψ hψB hψ) :
    |(⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im| <
      stddev A ψ hψA hψ * stddev B ψ hψB hψ := by
  have him : (⟪centeredApply A ψ hψA hψ, centeredApply B ψ hψB hψ⟫_ℂ).im = 0 := by
    rw [hEq, inner_smul_left]
    have hself : ⟪centeredApply B ψ hψB hψ, centeredApply B ψ hψB hψ⟫_ℂ =
        ((‖centeredApply B ψ hψB hψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hself, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [him, abs_zero]
  exact mul_pos (lt_of_le_of_ne (norm_nonneg _) hA0.symm)
    (lt_of_le_of_ne (norm_nonneg _) hB0.symm)

end LinearPMap.IsFormalAdjoint

end ComplexSpace
