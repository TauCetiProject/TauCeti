/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Polynomial.Module.Basic
import TauCeti.RingTheory.Polynomial.FamilyLimit.Module

/-!
# Inverse limits of module quotients along a family of polynomials: checks

Over `ℤ`, for the polynomial module `ℤ[q]` of `M = ℤ` and the powers `(q - 1) ^ n`:

* the quotient modulo `q - 1` kills the vector `q - 1` and identifies the vectors `q` and `1`,
  while the vector `q - 1` stays nonzero modulo `(q - 1) ^ 2`;
* the compatible families admit the truncated geometric jets `∑_{k < n} (q - 1) ^ k`, and reject
  the constants `n` modulo `(q - 1) ^ n`, which disagree at nested powers, and the isolated first
  jet `q - 1` at `(q - 1) ^ 2`, although all its root values agree;
* the limit of the rings `ℤ[q]/(q - 1) ^ n` acts on the limit of the modules through `ℤ[q]`:
  multiplication by two sends the constant vector `3` to `6`.
-/

public section

open Polynomial PolynomialModule TauCeti

/-- Modulo `q - 1`, the vector `q - 1` vanishes: it is `q - 1` times the constant vector `1`. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {(X - 1 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1 - single ℤ 0 1) = 0 := by
  have h : single ℤ 1 1 - single ℤ 0 1 = (X - 1 : ℤ[X]) • single ℤ 0 (1 : ℤ) := by
    apply equivPolynomialSelf.injective
    rw [_root_.map_smul, map_sub]
    simp [monomial_one_one_eq_X]
  rw [Submodule.Quotient.mk_eq_zero, h]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- Modulo `q - 1`, the vector `q` equals the constant vector `1`. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {(X - 1 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1) = Submodule.Quotient.mk (single ℤ 0 1) := by
  have h : single ℤ 1 1 - single ℤ 0 1 = (X - 1 : ℤ[X]) • single ℤ 0 (1 : ℤ) := by
    apply equivPolynomialSelf.injective
    rw [_root_.map_smul, map_sub]
    simp [monomial_one_one_eq_X]
  rw [Submodule.Quotient.eq, h]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- Modulo `(q - 1) ^ 2`, the vector `q - 1` is nonzero. -/
example : Submodule.Quotient.mk
    (p := (Ideal.span {((X - 1) ^ 2 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
    (single ℤ 1 1 - single ℤ 0 1) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  rintro ⟨y, -, hy⟩
  -- In `ℤ[q]`, `(q - 1) ^ 2 p = q - 1` forces `(q - 1) p = 1`, false at `q = 1`.
  have h := congrArg equivPolynomialSelf hy
  rw [_root_.map_smul, map_sub, smul_eq_mul] at h
  simp only [equivPolynomialSelf_apply_eq, equivPolynomial_single, monomial_one_one_eq_X,
    monomial_zero_one] at h
  have h1 : (X - C 1 : ℤ[X]) * ((X - C 1) * equivPolynomial y) = (X - C 1) * 1 := by
    rw [← mul_assoc, ← sq, map_one, h, mul_one]
  simpa using congrArg (Polynomial.eval 1) (mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ)) h1)

/-- The truncated geometric jets `∑_{k < n} (q - 1) ^ k`, modulo the powers `(q - 1) ^ n`, form a
compatible family. -/
example : (fun n : ℕ ↦ Submodule.Quotient.mk
      (p := (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
      ((∑ k ∈ Finset.range n, (X - 1 : ℤ[X]) ^ k) • single ℤ 0 (1 : ℤ))) ∈
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  have hu : ¬IsUnit (X - 1 : ℤ[X]) := by simpa using not_isUnit_X_sub_C (1 : ℤ)
  refine mem_polyFamilyModuleCompat.2 fun i j hij ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((pow_dvd_pow_iff hX hu).1 hij)
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← sub_smul, Finset.sum_range_add, add_sub_cancel_left]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- The compatible families reject the constants `n` modulo `(q - 1) ^ n`: modulo `q - 1`, the
constant `2` does not reduce to the constant `1`, as their values at `q = 1` differ. -/
example : (fun n : ℕ ↦ Submodule.Quotient.mk
      (p := (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
      (single ℤ 0 (n : ℤ))) ∉
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  intro h
  have h12 := mem_polyFamilyModuleCompat.1 h 1 2 (pow_dvd_pow _ one_le_two)
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h12
  obtain ⟨y, -, hy⟩ := h12
  simpa using congrArg (PolynomialModule.eval (1 : ℤ)) hy

/-- The isolated first jet, the vector `q - 1` modulo `(q - 1) ^ 2` and `0` modulo the other
powers, has all its root values `0`: its reductions modulo `q - 1` vanish. -/
example (n : ℕ) (hn : (X - 1 : ℤ[X]) ^ 1 ∣ (X - 1) ^ n) :
    Submodule.factor
      (Submodule.span_singleton_smul_le_of_dvd hn (⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
      (Submodule.Quotient.mk (if n = 2 then single ℤ 1 1 - single ℤ 0 1 else 0)) = 0 := by
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  split_ifs
  · have h : single ℤ 1 1 - single ℤ 0 1 = (X - 1 : ℤ[X]) ^ 1 • single ℤ 0 (1 : ℤ) := by
      apply equivPolynomialSelf.injective
      rw [_root_.map_smul, map_sub]
      simp [monomial_one_one_eq_X]
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  · exact zero_mem _

/-- The compatible families reject the isolated first jet: modulo `(q - 1) ^ 2`, the vector `q - 1`
is not the reduction of `0` modulo `(q - 1) ^ 3`. -/
example : (fun n : ℕ ↦ Submodule.Quotient.mk
      (p := (Ideal.span {((X - 1) ^ n : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ)))
      (if n = 2 then single ℤ 1 1 - single ℤ 0 1 else 0)) ∉
    polyFamilyModuleCompat (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ) := by
  intro h
  have h23 := mem_polyFamilyModuleCompat.1 h 2 3 (pow_dvd_pow _ (by norm_num))
  simp only [show (3 : ℕ) ≠ 2 by norm_num, ↓reduceIte, Submodule.Quotient.mk_zero, map_zero] at h23
  rw [eq_comm, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h23
  obtain ⟨y, -, hy⟩ := h23
  -- In `ℤ[q]`, `(q - 1) ^ 2 p = q - 1` forces `(q - 1) p = 1`, false at `q = 1`.
  have h := congrArg equivPolynomialSelf hy
  rw [_root_.map_smul, map_sub, smul_eq_mul] at h
  simp only [equivPolynomialSelf_apply_eq, equivPolynomial_single, monomial_one_one_eq_X,
    monomial_zero_one] at h
  have h1 : (X - C 1 : ℤ[X]) * ((X - C 1) * equivPolynomial y) = (X - C 1) * 1 := by
    rw [← mul_assoc, ← sq, map_one, h, mul_one]
  simpa using congrArg (Polynomial.eval 1) (mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℤ)) h1)

/-- In the limit of `ℤ[q]/(q - 1) ^ n` acting on the limit of the modules, multiplication by two
sends the image of the constant vector `3` to that of `6`. -/
example : PolyFamilyLimit.fromPoly (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) 2 •
      PolyFamilyLimitModule.of (fun n : ℕ ↦ ((X - 1) ^ n : ℤ[X])) (PolynomialModule ℤ ℤ)
        (single ℤ 0 3) =
    PolyFamilyLimitModule.of _ _ (single ℤ 0 6) := by
  rw [PolyFamilyLimitModule.fromPoly_smul, ← _root_.map_smul]
  congr 1
  apply equivPolynomialSelf.injective
  rw [_root_.map_smul]
  norm_num
