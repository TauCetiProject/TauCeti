/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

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
- `LinearPMap.IsFormalAdjoint.canonical_commutator_not_eigenvector` :
  no nonzero vector in `D(PQ) ∩ D(QP)` with `[P, Q] ψ = I • ψ` for formally self-adjoint
  `P, Q` is an eigenvector of `P` or `Q`.

## iii. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.
* M. Cipollina, `Physlib.QuantumMechanics.Operators.Uncertainty` in Physlib
  (https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Operators/Uncertainty.lean):
  Robertson and Robertson–Schrödinger bounds for symmetric partial linear maps. This file proves
  the commutator form independently, over Mathlib alone.

-/

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace LinearPMap.IsFormalAdjoint

/-- For a symmetric `A` and a real `c`, the shift `A - c` is symmetric: this is
`LinearPMap.IsFormalAdjoint.inner_smul_sub_eq` with the shift written as `A x - c • x`. -/
private lemma inner_sub_ofReal_smul_eq {A : E →ₗ.[ℂ] E} (hA : A.IsFormalAdjoint A) (c : ℝ)
    (x y : A.domain) :
    ⟪A x - (c : ℂ) • (x : E), y⟫_ℂ = ⟪(x : E), A y - (c : ℂ) • (y : E)⟫_ℂ := by
  have h := hA.inner_smul_sub_eq (c : ℂ) x y
  rwa [Complex.conj_ofReal, ← neg_sub, inner_neg_left, ← neg_sub (A y), inner_neg_right,
    neg_inj] at h

private lemma map_sub_smul_mem (T : E →ₗ.[ℂ] E) (c : ℝ) {x y : E}
    (hx : x ∈ T.domain) (hy : y ∈ T.domain) (hxy : x - (c : ℂ) • y ∈ T.domain) :
    T ⟨x - (c : ℂ) • y, hxy⟩ = T ⟨x, hx⟩ - (c : ℂ) • T ⟨y, hy⟩ := by
  have hsub : (⟨x - (c : ℂ) • y, hxy⟩ : T.domain) = ⟨x, hx⟩ - (c : ℂ) • ⟨y, hy⟩ :=
    Subtype.ext (by simp)
  rw [hsub]
  exact (T.map_sub _ _).trans (by rw [T.map_smul])

private lemma two_mul_im_inner_sub_eq_norm_commutator {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    2 * |(⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).im| =
      ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ := by
  set u := A ⟨ψ, hψA⟩ - (a : ℂ) • ψ
  set v := B ⟨ψ, hψB⟩ - (b : ℂ) • ψ
  have hvA : v ∈ A.domain := A.domain.sub_mem hAB (A.domain.smul_mem _ hψA)
  have huB : u ∈ B.domain := B.domain.sub_mem hBA (B.domain.smul_mem _ hψB)
  have hu : ⟪u, v⟫_ℂ = ⟪ψ, A ⟨v, hvA⟩ - (a : ℂ) • v⟫_ℂ :=
    hA.inner_sub_ofReal_smul_eq a ⟨ψ, hψA⟩ ⟨v, hvA⟩
  have hv : ⟪v, u⟫_ℂ = ⟪ψ, B ⟨u, huB⟩ - (b : ℂ) • u⟫_ℂ :=
    hB.inner_sub_ofReal_smul_eq b ⟨ψ, hψB⟩ ⟨u, huB⟩
  have hAv : A ⟨v, hvA⟩ = A ⟨B ⟨ψ, hψB⟩, hAB⟩ - (b : ℂ) • A ⟨ψ, hψA⟩ :=
    map_sub_smul_mem A b hAB hψA hvA
  have hBu : B ⟨u, huB⟩ = B ⟨A ⟨ψ, hψA⟩, hBA⟩ - (a : ℂ) • B ⟨ψ, hψB⟩ :=
    map_sub_smul_mem B a hBA hψB huB
  have hcomm : (A ⟨v, hvA⟩ - (a : ℂ) • v) - (B ⟨u, huB⟩ - (b : ℂ) • u) =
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
  rw [← two_mul_im_inner_sub_eq_norm_commutator hA hB a b hψA hψB hAB hBA]
  linarith [TauCeti.abs_im_inner_le_norm (A ⟨ψ, hψA⟩ - (a : ℂ) • ψ)
    (B ⟨ψ, hψB⟩ - (b : ℂ) • ψ)]

/-- **Homogeneous canonical commutator bound**: if `P, Q` are formally self-adjoint with
`P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`, then for all real `a, b`,
`(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ - a • ψ‖ * ‖Q ψ - b • ψ‖`. Taking `a, b` the expectations of `P, Q`
gives the lower bound `½‖ψ‖²` on the uncertainty product `Δ_ψ P · Δ_ψ Q`. -/
public theorem canonical_commutator_lower_bound {P Q : E →ₗ.[ℂ] E}
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) (a b : ℝ) {ψ : E}
    (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ⟨ψ, hψP⟩ - (a : ℂ) • ψ‖ * ‖Q ⟨ψ, hψQ⟩ - (b : ℂ) • ψ‖ := by
  have h := commutator_uncertainty hP hQ a b hψP hψQ hPQ_dom hQP_dom
  rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, one_mul] at h
  simpa using h

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` in `D(PQ) ∩ D(QP)` with
`P (Q ψ) - Q (P ψ) = I • ψ` for formally self-adjoint `P, Q` cannot be an eigenvector of `P` or
of `Q`. -/
public theorem canonical_commutator_not_eigenvector {P Q : E →ₗ.[ℂ] E}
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

end ComplexSpace
