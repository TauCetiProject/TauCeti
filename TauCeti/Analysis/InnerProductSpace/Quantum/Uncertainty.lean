/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.Complex

/-!

# Commutator uncertainty relations and canonical eigenvector exclusion

## i. Overview

This file proves the commutator uncertainty inequality on exact operator domains via `LinearPMap`
and `LinearPMap.IsFormalAdjoint`, the general commutator vanishing lemma for eigenvectors of
formally self-adjoint operators, and eigenvector exclusion for canonical pairs `[P, Q] ψ = i ψ`
on a complex inner-product space.

## ii. Key results

- `TauCeti.Quantum.commutator_uncertainty` :
  `(1 / 2) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` on `D(AB) ∩ D(BA)`
  for formally self-adjoint `A, B`.
- `LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul` :
  if `A` is formally self-adjoint, `B` is formally self-adjoint, and `A ψ = lam • ψ` on the
  common product domain, then `⟪ψ, A (B ψ) - B (A ψ)⟫ = 0`.
- `TauCeti.Quantum.canonical_commutator_lower_bound` :
  `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖` for formally self-adjoint `P, Q` with
  `P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`.
- `TauCeti.Quantum.canonical_commutator_not_eigenvector` :
  no nonzero vector in `D(PQ) ∩ D(QP)` with `[P, Q] ψ = I • ψ` for formally self-adjoint
  `P, Q` is an eigenvector of `P` or `Q`.

## iii. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.

-/

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace TauCeti.Quantum

private lemma two_mul_im_inner_sub_eq_norm_commutator (A B : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    2 * |(⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).im| =
      ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ := by
  set u := A ⟨ψ, hψA⟩ - (a : ℂ) • ψ
  set v := B ⟨ψ, hψB⟩ - (b : ℂ) • ψ
  have hvA : v ∈ A.domain := A.domain.sub_mem hAB (A.domain.smul_mem _ hψA)
  have huB : u ∈ B.domain := B.domain.sub_mem hBA (B.domain.smul_mem _ hψB)
  have hu : ⟪u, v⟫_ℂ = ⟪ψ, A ⟨v, hvA⟩ - (a : ℂ) • v⟫_ℂ := by
    simp only [u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [← hA ⟨ψ, hψA⟩ ⟨v, hvA⟩]
  have hv : ⟪v, u⟫_ℂ = ⟪ψ, B ⟨u, huB⟩ - (b : ℂ) • u⟫_ℂ := by
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [← hB ⟨ψ, hψB⟩ ⟨u, huB⟩]
  have hAv : A ⟨v, hvA⟩ = A ⟨B ⟨ψ, hψB⟩, hAB⟩ - (b : ℂ) • A ⟨ψ, hψA⟩ := by
    have hsub : (⟨v, hvA⟩ : A.domain) = ⟨B ⟨ψ, hψB⟩, hAB⟩ - (b : ℂ) • ⟨ψ, hψA⟩ :=
      Subtype.ext rfl
    rw [hsub]
    exact (A.map_sub _ _).trans (by rw [A.map_smul])
  have hBu : B ⟨u, huB⟩ = B ⟨A ⟨ψ, hψA⟩, hBA⟩ - (a : ℂ) • B ⟨ψ, hψB⟩ := by
    have hsub : (⟨u, huB⟩ : B.domain) = ⟨A ⟨ψ, hψA⟩, hBA⟩ - (a : ℂ) • ⟨ψ, hψB⟩ :=
      Subtype.ext rfl
    rw [hsub]
    exact (B.map_sub _ _).trans (by rw [B.map_smul])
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
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← hnorm, ← him, hdiff]

/-- **Commutator uncertainty inequality** (Teschl, Theorem 8.2): for formally self-adjoint
operators `A, B` and `ψ` in the common product domain `D(AB) ∩ D(BA)`,
`(1 / 2) * ‖⟪ψ, [A, B] ψ⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
public theorem commutator_uncertainty (A B : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain) :
    (1 / 2 : ℝ) * ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ := by
  rw [← two_mul_im_inner_sub_eq_norm_commutator A B hA hB a b hψA hψB hAB hBA]
  linarith [TauCeti.abs_im_inner_le_norm_mul (A ⟨ψ, hψA⟩ - (a : ℂ) • ψ)
    (B ⟨ψ, hψB⟩ - (b : ℂ) • ψ)]

/-- **Homogeneous canonical commutator bound**: if `P, Q` are formally self-adjoint with
`P (Q ψ) - Q (P ψ) = I • ψ` on `D(PQ) ∩ D(QP)`, then `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖`. -/
public theorem canonical_commutator_lower_bound (P Q : E →ₗ.[ℂ] E)
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) {ψ : E}
    (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ⟨ψ, hψP⟩‖ * ‖Q ⟨ψ, hψQ⟩‖ := by
  have h := commutator_uncertainty P Q hP hQ 0 0 hψP hψQ hPQ_dom hQP_dom
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h
  rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, one_mul] at h
  simpa using h

end TauCeti.Quantum

namespace LinearPMap.IsFormalAdjoint

/-- An eigenvector of a formally self-adjoint operator `A` has zero commutator expectation with any
formally self-adjoint operator `B` on the common product domain `D(AB) ∩ D(BA)`. -/
public theorem inner_commutator_eq_zero_of_apply_eq_smul {A B : E →ₗ.[ℂ] E}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    {lam : ℂ} (hlam : A ⟨ψ, hψA⟩ = lam • ψ) :
    ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ = 0 := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  have hpos : (‖ψ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  have him : lam.im = 0 := by
    have h1 : ⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ = ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ := hA ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
    rw [hlam, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (starRingEnd ℂ lam - lam) * (‖ψ‖ ^ 2 : ℂ) = 0 := by linear_combination h1
    have h3 : starRingEnd ℂ lam - lam = 0 :=
      (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast hpos)
    have := congrArg Complex.im h3
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h0 := TauCeti.Quantum.commutator_uncertainty A B hA hB lam.re 0 hψA hψB hAB hBA
  have hlam_re : A ⟨ψ, hψA⟩ - (lam.re : ℂ) • ψ = 0 := by
    rw [hlam, sub_eq_zero]
    congr 1
    apply Complex.ext <;> simp [him]
  rw [hlam_re, norm_zero, zero_mul] at h0
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

end LinearPMap.IsFormalAdjoint

namespace TauCeti.Quantum

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` in `D(PQ) ∩ D(QP)` with
`P (Q ψ) - Q (P ψ) = I • ψ` for formally self-adjoint `P, Q` cannot be an eigenvector of `P` or
of `Q`. -/
public theorem canonical_commutator_not_eigenvector (P Q : E →ₗ.[ℂ] E)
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
      h1 (hP.inner_commutator_eq_zero_of_apply_eq_smul hQ hψP hψQ hPQ_dom hQP_dom h),
    fun ⟨_, h⟩ => h2 (hQ.inner_commutator_eq_zero_of_apply_eq_smul hP hψQ hψP hQP_dom hPQ_dom h)⟩

end TauCeti.Quantum

end ComplexSpace
