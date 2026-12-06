/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!

# Variance and commutator uncertainty relations

## i. Overview

This file proves the form and commutator uncertainty inequalities on exact operator domains via
`LinearPMap` and `LinearPMap.IsFormalAdjoint`, the imaginary-proportionality equality criterion
(including the zero-variance case), and eigenvector exclusion for canonical pairs `[P, Q] ψ = i ψ`
on a complex inner-product space (QuantumFoundations §4.2).

## ii. Key results

- `TauCeti.Quantum.form_uncertainty` :
  `|im ⟪A ψ - a • ψ, B ψ - b • ψ⟫| ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` for `ψ ∈ A.domain ∩ B.domain`.
- `TauCeti.Quantum.commutator_uncertainty` :
  `(1 / 2) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` on the product domain
  for formally self-adjoint `A, B`.
- `TauCeti.Quantum.abs_im_inner_eq_norm_mul_iff` :
  `|im ⟪u, v⟫| = ‖u‖ * ‖v‖ ↔ v = 0 ∨ ∃ μ : ℝ, u = (Complex.I * μ) • v`.
- `TauCeti.Quantum.canonical_commutator_lower_bound` :
  `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖` when `P (Q ψ) - Q (P ψ) = I • ψ`.
- `TauCeti.Quantum.canonical_commutator_not_eigenvector` :
  no nonzero vector in the product domain with `[P, Q] ψ = I • ψ` is an eigenvector of `P` or `Q`.

## iv. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.

-/

namespace TauCeti.Quantum

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Form uncertainty inequality** (Teschl, Theorem 8.2): for `ψ ∈ A.domain ∩ B.domain` and real
scalars `a, b`, `|im ⟪A ψ - a • ψ, B ψ - b • ψ⟫| ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
public theorem form_uncertainty (A B : E →ₗ.[ℂ] E) (a b : ℝ) {ψ : E}
    (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain) :
    |(⟪A ⟨ψ, hψA⟩ - (a : ℂ) • ψ, B ⟨ψ, hψB⟩ - (b : ℂ) • ψ⟫_ℂ).im| ≤
      ‖A ⟨ψ, hψA⟩ - (a : ℂ) • ψ‖ * ‖B ⟨ψ, hψB⟩ - (b : ℂ) • ψ‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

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
  have him : (((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I) = ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ := by
    have hvu : ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
    have hre_vu : (⟪v, u⟫_ℂ).re = (⟪u, v⟫_ℂ).re :=
      (congrArg Complex.re hvu).trans (Complex.conj_re _)
    have him_vu : (⟪v, u⟫_ℂ).im = -(⟪u, v⟫_ℂ).im :=
      (congrArg Complex.im hvu).trans (Complex.conj_im _)
    apply Complex.ext <;> simp [hre_vu, him_vu]
    ring
  have hdiff : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ =
      ⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ := by
    rw [hu, hv, ← inner_sub_right, hcomm]
  have hnorm : ‖(((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I)‖ = 2 * |(⟪u, v⟫_ℂ).im| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← hnorm, him, hdiff]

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
  linarith [form_uncertainty A B a b hψA hψB]

private lemma abs_im_inner_eq_norm_mul_of_ne_zero {u v : E} (hv : v ≠ 0)
    (h : |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖) : ∃ μ : ℝ, u = (Complex.I * (μ : ℂ)) • v := by
  have hcs : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ :=
    le_antisymm (norm_inner_le_norm u v) (h ▸ Complex.abs_im_le_norm ⟪u, v⟫_ℂ)
  have him2 : (⟪u, v⟫_ℂ).im ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    calc (⟪u, v⟫_ℂ).im ^ 2 = |(⟪u, v⟫_ℂ).im| ^ 2 := (sq_abs _).symm
      _ = (‖u‖ * ‖v‖) ^ 2 := by rw [h]
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
  have hre : (⟪u, v⟫_ℂ).re = 0 := by
    have hsq : (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hcs2 : ‖⟪u, v⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [hcs]; ring
    exact sq_eq_zero_iff.mp (by nlinarith [hsq, him2, hcs2])
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let μ : ℝ := -(⟪u, v⟫_ℂ).im / ‖v‖ ^ 2
  refine ⟨μ, ?_⟩
  have hinner_v : ⟪u, (Complex.I * (μ : ℂ)) • v⟫_ℂ = (‖u‖ : ℂ) ^ 2 := by
    have huv : ⟪u, v⟫_ℂ = ((⟪u, v⟫_ℂ).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [inner_smul_right, huv]
    simp only [μ, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
    calc (Complex.I * (-((⟪u, v⟫_ℂ).im : ℂ) / (‖v‖ : ℂ) ^ 2)) *
          (((⟪u, v⟫_ℂ).im : ℂ) * Complex.I)
        = -(((⟪u, v⟫_ℂ).im : ℂ) ^ 2 / (‖v‖ : ℂ) ^ 2) * (Complex.I * Complex.I) := by ring
      _ = (((⟪u, v⟫_ℂ).im ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]
          push_cast
          ring
      _ = (‖u‖ : ℂ) ^ 2 := by
          have hr : (⟪u, v⟫_ℂ).im ^ 2 / ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [him2]
            field_simp [hvpos.ne']
          rw [hr]
          push_cast
          rfl
  have hre_inner : RCLike.re ⟪u, (Complex.I * (μ : ℂ)) • v⟫_ℂ = ‖u‖ ^ 2 := by
    rw [hinner_v, ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hnorm_smul : ‖(Complex.I * (μ : ℂ)) • v‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    simp only [μ, div_pow, neg_sq, him2]
    field_simp [hvpos.ne']
  have hsub : ‖u - (Complex.I * (μ : ℂ)) • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) u ((Complex.I * (μ : ℂ)) • v), hre_inner, hnorm_smul]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

/-- **Equality criterion for the form uncertainty inequality**:
`|im ⟪u, v⟫| = ‖u‖ * ‖v‖` iff `v = 0` or `u = (I * μ) • v` for some `μ : ℝ`. -/
public theorem abs_im_inner_eq_norm_mul_iff (u v : E) :
    |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖ ↔ v = 0 ∨ ∃ μ : ℝ, u = (Complex.I * (μ : ℂ)) • v := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inl hv
    · exact Or.inr (abs_im_inner_eq_norm_mul_of_ne_zero hv h)
  · rintro (rfl | ⟨μ, rfl⟩)
    · simp
    · have him : (starRingEnd ℂ (Complex.I * (μ : ℂ)) * (‖v‖ : ℂ) ^ 2).im =
          -(μ * ‖v‖ ^ 2) := by
        rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        simp
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      calc |(starRingEnd ℂ (Complex.I * (μ : ℂ)) * (‖v‖ : ℂ) ^ 2).im|
          = |-(μ * ‖v‖ ^ 2)| := congrArg abs him
        _ = ‖(Complex.I * (μ : ℂ)) • v‖ * ‖v‖ := by
            rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
            ring

/-- **Homogeneous canonical commutator bound**: if `P, Q` are formally self-adjoint with
`P (Q ψ) - Q (P ψ) = I • ψ` on the product domain, then `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖`. -/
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

private lemma not_eigenvector_of_symm_commutator (A B : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) {ψ : E}
    (hψ : ψ ≠ 0) (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    (hnorm : ‖⟪ψ, A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩⟫_ℂ‖ = ‖ψ‖ ^ 2) :
    ¬ ∃ lam : ℂ, A ⟨ψ, hψA⟩ = lam • ψ := by
  rintro ⟨lam, hlam⟩
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have him : lam.im = 0 := by
    have h1 : ⟪A ⟨ψ, hψA⟩, ψ⟫_ℂ = ⟪ψ, A ⟨ψ, hψA⟩⟫_ℂ := hA ⟨ψ, hψA⟩ ⟨ψ, hψA⟩
    rw [hlam, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (starRingEnd ℂ lam - lam) * (‖ψ‖ ^ 2 : ℂ) = 0 := by linear_combination h1
    have h3 : starRingEnd ℂ lam - lam = 0 :=
      (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast hpos.ne')
    have := congrArg Complex.im h3
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h0 := commutator_uncertainty A B hA hB lam.re 0 hψA hψB hAB hBA
  have hlam_re : A ⟨ψ, hψA⟩ - (lam.re : ℂ) • ψ = 0 := by
    rw [hlam, sub_eq_zero]
    congr 1
    apply Complex.ext <;> simp [him]
  rw [hlam_re, norm_zero, zero_mul, hnorm] at h0
  linarith

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` in the product domain
with `P (Q ψ) - Q (P ψ) = I • ψ` for formally self-adjoint `P, Q` cannot be an eigenvector of `P`
or of `Q`. -/
public theorem canonical_commutator_not_eigenvector (P Q : E →ₗ.[ℂ] E)
    (hP : P.IsFormalAdjoint P) (hQ : Q.IsFormalAdjoint Q) {ψ : E}
    (hψ : ψ ≠ 0) (hψP : ψ ∈ P.domain) (hψQ : ψ ∈ Q.domain)
    (hPQ_dom : Q ⟨ψ, hψQ⟩ ∈ P.domain) (hQP_dom : P ⟨ψ, hψP⟩ ∈ Q.domain)
    (hPQ : P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ = Complex.I • ψ) :
    (¬ ∃ lam : ℂ, P ⟨ψ, hψP⟩ = lam • ψ) ∧ (¬ ∃ lam : ℂ, Q ⟨ψ, hψQ⟩ = lam • ψ) := by
  have h1 : ‖⟪ψ, P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩ - Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩⟫_ℂ‖ = ‖ψ‖ ^ 2 := by
    rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, one_mul]
    simp
  have h2 : ‖⟪ψ, Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩ - P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩⟫_ℂ‖ = ‖ψ‖ ^ 2 := by
    rw [← neg_sub (P ⟨Q ⟨ψ, hψQ⟩, hPQ_dom⟩) (Q ⟨P ⟨ψ, hψP⟩, hQP_dom⟩),
      inner_neg_right, norm_neg, h1]
  exact ⟨not_eigenvector_of_symm_commutator P Q hP hQ hψ hψP hψQ hPQ_dom hQP_dom h1,
    not_eigenvector_of_symm_commutator Q P hQ hP hψ hψQ hψP hQP_dom hPQ_dom h2⟩

end ComplexSpace

end TauCeti.Quantum
