/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!

# Variance and commutator uncertainty relations

## i. Overview

This file proves the form and commutator uncertainty inequalities, the imaginary-proportionality
equality criterion, and eigenvector exclusion for canonical pairs `[P, Q] ψ = i ψ` on a complex
inner-product space (QuantumFoundations §4.2).

## ii. Key results

- `TauCeti.Quantum.form_uncertainty` :
  `|im ⟪A ψ - a • ψ, B ψ - b • ψ⟫| ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`.
- `TauCeti.Quantum.commutator_uncertainty` :
  `(1 / 2) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖` for symmetric `A, B`.
- `TauCeti.Quantum.abs_im_inner_eq_norm_mul_iff` :
  for nonzero `u, v`, `|im ⟪u, v⟫| = ‖u‖ * ‖v‖ ↔ ∃ μ : ℝ, u = (Complex.I * μ) • v`.
- `TauCeti.Quantum.canonical_commutator_lower_bound` :
  `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖` when `P (Q ψ) - Q (P ψ) = I • ψ`.
- `TauCeti.Quantum.canonical_commutator_not_eigenvector` :
  no nonzero vector with `[P, Q] ψ = I • ψ` is an eigenvector of `P` or `Q`.

## iv. References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 8.2.

-/

namespace TauCeti.Quantum

open Complex InnerProductSpace

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma abs_im_le_norm_mul (u v : E) :
    |(⟪u, v⟫_ℂ).im| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_im_le_norm ⟪u, v⟫_ℂ).trans (norm_inner_le_norm u v)

/-- **Form uncertainty inequality** (Teschl, Theorem 8.2): for any linear maps `A, B` and real
scalars `a, b`, `|im ⟪A ψ - a • ψ, B ψ - b • ψ⟫| ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
public theorem form_uncertainty (A B : E →ₗ[ℂ] E) (a b : ℝ) (ψ : E) :
    |(⟪A ψ - (a : ℂ) • ψ, B ψ - (b : ℂ) • ψ⟫_ℂ).im| ≤
      ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ :=
  abs_im_le_norm_mul _ _

private lemma two_mul_im_inner_sub_eq_norm_commutator (A B : E →ₗ[ℂ] E)
    (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (a b : ℝ) (ψ : E) :
    2 * |(⟪A ψ - (a : ℂ) • ψ, B ψ - (b : ℂ) • ψ⟫_ℂ).im| =
      ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ := by
  set u := A ψ - (a : ℂ) • ψ
  set v := B ψ - (b : ℂ) • ψ
  have hu : ∀ y, ⟪u, y⟫_ℂ = ⟪ψ, A y - (a : ℂ) • y⟫_ℂ := by
    intro y
    simp only [u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hA ψ y]
  have hv : ∀ y, ⟪v, y⟫_ℂ = ⟪ψ, B y - (b : ℂ) • y⟫_ℂ := by
    intro y
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hB ψ y]
  have hcomm : (A v - (a : ℂ) • v) - (B u - (b : ℂ) • u) = A (B ψ) - B (A ψ) := by
    simp only [u, v, map_sub, map_smul]
    module
  have him : (((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I) = ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ := by
    have hvu : ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
    have hre_vu : (⟪v, u⟫_ℂ).re = (⟪u, v⟫_ℂ).re :=
      (congrArg Complex.re hvu).trans (Complex.conj_re _)
    have him_vu : (⟪v, u⟫_ℂ).im = -(⟪u, v⟫_ℂ).im :=
      (congrArg Complex.im hvu).trans (Complex.conj_im _)
    apply Complex.ext <;> simp [hre_vu, him_vu]
    ring
  have hdiff : ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ = ⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ := by
    rw [hu v, hv u, ← inner_sub_right, hcomm]
  have hnorm : ‖(((2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) * Complex.I)‖ = 2 * |(⟪u, v⟫_ℂ).im| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← hnorm, him, hdiff]

/-- **Commutator uncertainty inequality** (Teschl, Theorem 8.2): for symmetric linear maps `A, B`
and real scalars `a, b`, `(1 / 2) * ‖⟪ψ, [A, B] ψ⟫‖ ≤ ‖A ψ - a • ψ‖ * ‖B ψ - b • ψ‖`. -/
public theorem commutator_uncertainty (A B : E →ₗ[ℂ] E)
    (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (a b : ℝ) (ψ : E) :
    (1 / 2 : ℝ) * ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ ≤
      ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ := by
  rw [← two_mul_im_inner_sub_eq_norm_commutator A B hA hB a b ψ]
  linarith [form_uncertainty A B a b ψ]

/-- **Equality criterion for the form uncertainty inequality**: for nonzero `u, v`,
`|im ⟪u, v⟫| = ‖u‖ * ‖v‖` iff `u = (I * μ) • v` for some `μ : ℝ`. -/
public theorem abs_im_inner_eq_norm_mul_iff {u v : E} (hv : v ≠ 0) :
    |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖ ↔ ∃ μ : ℝ, u = (Complex.I * (μ : ℂ)) • v := by
  constructor
  · intro h
    have hcs : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ :=
      le_antisymm (norm_inner_le_norm u v) (h ▸ Complex.abs_im_le_norm ⟪u, v⟫_ℂ)
    have hre : (⟪u, v⟫_ℂ).re = 0 := by
      have hsq : (⟪u, v⟫_ℂ).re ^ 2 + (⟪u, v⟫_ℂ).im ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have him2 : (⟪u, v⟫_ℂ).im ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        calc (⟪u, v⟫_ℂ).im ^ 2 = |(⟪u, v⟫_ℂ).im| ^ 2 := (sq_abs _).symm
          _ = (‖u‖ * ‖v‖) ^ 2 := by rw [h]
          _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      have hcs2 : ‖⟪u, v⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [hcs]; ring
      exact sq_eq_zero_iff.mp (by nlinarith [hsq, him2, hcs2])
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let μ : ℝ := -(⟪u, v⟫_ℂ).im / ‖v‖ ^ 2
    refine ⟨μ, ?_⟩
    have hsub : ‖u - (Complex.I * (μ : ℂ)) • v‖ ^ 2 = 0 := by
      have him2 : (⟪u, v⟫_ℂ).im ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        calc (⟪u, v⟫_ℂ).im ^ 2 = |(⟪u, v⟫_ℂ).im| ^ 2 := (sq_abs _).symm
          _ = (‖u‖ * ‖v‖) ^ 2 := by rw [h]
          _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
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
      rw [norm_sub_sq (𝕜 := ℂ) u ((Complex.I * (μ : ℂ)) • v), hre_inner, hnorm_smul]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  · rintro ⟨μ, rfl⟩
    have him : (starRingEnd ℂ (Complex.I * (μ : ℂ)) * (‖v‖ : ℂ) ^ 2).im =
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

/-- **Homogeneous canonical commutator bound**: if `P, Q` are symmetric linear maps with
`P (Q ψ) - Q (P ψ) = I • ψ`, then `(1 / 2) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖`. -/
public theorem canonical_commutator_lower_bound (P Q : E →ₗ[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (hQ : ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    (ψ : E) (hPQ : P (Q ψ) - Q (P ψ) = Complex.I • ψ) :
    (1 / 2 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖P ψ‖ * ‖Q ψ‖ := by
  have h := commutator_uncertainty P Q hP hQ 0 0 ψ
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h
  rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, one_mul] at h
  simpa using h

private lemma not_eigenvector_of_symm_commutator (A B : E →ₗ[ℂ] E)
    (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    {ψ : E} (hψ : ψ ≠ 0) (hnorm : ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ = ‖ψ‖ ^ 2) :
    ¬ ∃ lam : ℂ, A ψ = lam • ψ := by
  rintro ⟨lam, hlam⟩
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have him : lam.im = 0 := by
    have h1 : ⟪A ψ, ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := hA ψ ψ
    rw [hlam, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (starRingEnd ℂ lam - lam) * (‖ψ‖ ^ 2 : ℂ) = 0 := by linear_combination h1
    have h3 : starRingEnd ℂ lam - lam = 0 :=
      (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast hpos.ne')
    have := congrArg Complex.im h3
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h0 := commutator_uncertainty A B hA hB lam.re 0 ψ
  have hlam_re : A ψ - (lam.re : ℂ) • ψ = 0 := by
    rw [hlam, sub_eq_zero]
    congr 1
    apply Complex.ext <;> simp [him]
  rw [hlam_re, norm_zero, zero_mul, hnorm] at h0
  linarith

/-- **Eigenvector exclusion for canonical pairs**: a nonzero vector `ψ` with
`P (Q ψ) - Q (P ψ) = I • ψ` for symmetric `P, Q` cannot be an eigenvector of `P` or of `Q`. -/
public theorem canonical_commutator_not_eigenvector (P Q : E →ₗ[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (hQ : ∀ x y, ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ)
    {ψ : E} (hψ : ψ ≠ 0) (hPQ : P (Q ψ) - Q (P ψ) = Complex.I • ψ) :
    (¬ ∃ lam : ℂ, P ψ = lam • ψ) ∧ (¬ ∃ lam : ℂ, Q ψ = lam • ψ) := by
  have h1 : ‖⟪ψ, P (Q ψ) - Q (P ψ)⟫_ℂ‖ = ‖ψ‖ ^ 2 := by
    rw [hPQ, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_I, one_mul]
    simp
  have h2 : ‖⟪ψ, Q (P ψ) - P (Q ψ)⟫_ℂ‖ = ‖ψ‖ ^ 2 := by
    rw [← neg_sub (P (Q ψ)) (Q (P ψ)), inner_neg_right, norm_neg, h1]
  exact ⟨not_eigenvector_of_symm_commutator P Q hP hQ hψ h1,
    not_eigenvector_of_symm_commutator Q P hQ hP hψ h2⟩

end ComplexSpace

end TauCeti.Quantum
