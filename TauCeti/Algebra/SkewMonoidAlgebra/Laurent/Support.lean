/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Support

/-!
# Support bounds and integer-indexed monomial coefficients for skew Laurent operators

This file provides integer-indexed monomial multiplication coefficient formulas
(`SkewMonoidAlgebra.coeff_single_mul_ofAdd` and `SkewMonoidAlgebra.coeff_mul_single_ofAdd`) and
support bounds for products of skew Laurent operators, including the two-sided threshold
factorization support bounds `SkewMonoidAlgebra.coeff_eq_zero_of_mul_eq` and
`SkewMonoidAlgebra.coeff_eq_zero_of_left_mul_eq`.
-/

public section

open Multiplicative

namespace SkewMonoidAlgebra

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

private theorem inv_mul_ofAdd (a : Multiplicative ℤ) (i : ℤ) :
    a⁻¹ * ofAdd i = ofAdd (i - a.toAdd) := by
  apply toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

private theorem ofAdd_mul_inv (i : ℤ) (a : Multiplicative ℤ) :
    ofAdd i * a⁻¹ = ofAdd (i - a.toAdd) := by
  apply toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

/-- The integer-indexed coefficient of a left monomial product `single a c * P`. -/
theorem coeff_single_mul_ofAdd (a : Multiplicative ℤ) (c : R)
    (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (single a c * P).coeff (ofAdd i) = c * (a • P.coeff (ofAdd (i - a.toAdd))) := by
  rw [coeff_single_mul, inv_mul_ofAdd]

/-- The integer-indexed coefficient of a right monomial product `P * single a c`. -/
theorem coeff_mul_single_ofAdd (P : SkewMonoidAlgebra R (Multiplicative ℤ))
    (a : Multiplicative ℤ) (c : R) (i : ℤ) :
    (P * single a c).coeff (ofAdd i) =
      P.coeff (ofAdd (i - a.toAdd)) * (ofAdd (i - a.toAdd) • c) := by
  rw [coeff_mul_single, ofAdd_mul_inv]

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  by_contra h0
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp (support_mul f g (mem_support_iff.mpr h0))
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ :=
    by_contra fun h ↦ mem_support_iff.mp hx (hf x.toAdd (by omega))
  have hy' : a₂ ≤ y.toAdd ∧ y.toAdd ≤ b₂ :=
    by_contra fun h ↦ mem_support_iff.mp hy (hg y.toAdd (by omega))
  have hsum : x.toAdd + y.toAdd = i := by
    simpa [toAdd_mul] using congrArg toAdd hxy
  omega

/-- Support bounds for a right-monic threshold factorization `Q * R' = P`. -/
theorem coeff_eq_zero_of_mul_eq [NoZeroDivisors R]
    {P Q R' : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b d : ℤ} (hPR : Q * R' = P)
    (hPs : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQ0 : Q.coeff 1 ≠ 0)
    (hRs : ∀ i : ℤ, d < i → R'.coeff (ofAdd i) = 0) (hRd : R'.coeff (ofAdd d) ≠ 0) :
    (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < a ∨ d < i → R'.coeff (ofAdd i) = 0) := by
  classical
  refine ⟨fun i hi ↦ hi.elim (hQs i) fun hgt ↦ by_contra fun hQne ↦ ?_,
    fun i hi ↦ hi.elim (fun hlt ↦ by_contra fun hRne ↦ ?_) (hRs i)⟩
  · have hiS : i ∈ Q.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hQne, rfl⟩
    let u := (Q.support.image toAdd).max' ⟨i, hiS⟩
    have hbu := lt_of_lt_of_le hgt (Finset.le_max' _ i hiS)
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (Finset.max'_mem _ ⟨i, hiS⟩)
    have hQu : Q.coeff (ofAdd u) ≠ 0 := mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxu] at hx)
    have hext : (Q * R').coeff (ofAdd u * ofAdd d) =
        Q.coeff (ofAdd u) * (ofAdd u • R'.coeff (ofAdd d)) :=
      coeff_mul_eq_of_forall_ne fun y hy hyu ↦ by
        have hlt : y.toAdd < u := lt_of_le_of_ne
          (Finset.le_max' _ y.toAdd (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          fun h ↦ hyu (toAdd.injective (by simpa [u] using h))
        rw [← ofAdd_add, inv_mul_ofAdd, hRs _ (by omega)]
    rw [← ofAdd_add, hPR, hPs (u + d) (Or.inr (by omega))] at hext
    exact absurd hext.symm (mul_ne_zero hQu fun h ↦ hRd (by
      have := congrArg ((ofAdd u)⁻¹ • ·) h; rwa [inv_smul_smul, smul_zero] at this))
  · have hiS : i ∈ R'.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hRne, rfl⟩
    let l := (R'.support.image toAdd).min' ⟨i, hiS⟩
    have hla := lt_of_le_of_lt (Finset.min'_le _ i hiS) hlt
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨i, hiS⟩)
    have hRl : R'.coeff (ofAdd l) ≠ 0 := mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxl] at hx)
    have hext : (Q * R').coeff (1 * ofAdd l) =
        Q.coeff 1 * ((1 : Multiplicative ℤ) • R'.coeff (ofAdd l)) :=
      coeff_mul_eq_of_forall_ne fun y hy hy0 ↦ by
        have hgt : 0 < y.toAdd := lt_of_le_of_ne
          (not_lt.mp fun h ↦ mem_support_iff.mp hy (hQs y.toAdd h))
          fun h ↦ hy0 (toAdd.injective (by simpa using h)).symm
        rw [one_mul, inv_mul_ofAdd]
        have hlt_l : l - y.toAdd < l := by omega
        exact by_contra fun h0 ↦ hlt_l.not_ge
          (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, mem_support_iff.mpr h0, rfl⟩))
    rw [one_mul, hPR, hPs l (Or.inl hla)] at hext
    exact absurd hext.symm (mul_ne_zero hQ0 (by simpa using hRl))

/-- Support bounds for a left threshold factorization `R' * Q = P`. -/
theorem coeff_eq_zero_of_left_mul_eq [NoZeroDivisors R]
    {P R' Q : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b d : ℤ} (hPR : R' * Q = P)
    (hPs : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hRs : ∀ i : ℤ, d < i → R'.coeff (ofAdd i) = 0) (hRd : R'.coeff (ofAdd d) ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQ0 : Q.coeff 1 ≠ 0) :
    (∀ i : ℤ, i < a ∨ d < i → R'.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) := by
  classical
  refine ⟨fun i hi ↦ hi.elim (fun hlt ↦ by_contra fun hRne ↦ ?_) (hRs i),
    fun i hi ↦ hi.elim (hQs i) fun hgt ↦ by_contra fun hQne ↦ ?_⟩
  · have hiS : i ∈ R'.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hRne, rfl⟩
    let l := (R'.support.image toAdd).min' ⟨i, hiS⟩
    have hla := lt_of_le_of_lt (Finset.min'_le _ i hiS) hlt
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨i, hiS⟩)
    have hRl : R'.coeff (ofAdd l) ≠ 0 := mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxl] at hx)
    have hext : (R' * Q).coeff (ofAdd l * 1) = R'.coeff (ofAdd l) * (ofAdd l • Q.coeff 1) :=
      coeff_mul_eq_of_forall_ne fun y hy hyl ↦ by
        have hgt : l < y.toAdd := lt_of_le_of_ne
          (Finset.min'_le _ y.toAdd (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          fun h ↦ hyl (toAdd.injective (by simpa [l] using h)).symm
        rw [mul_one, inv_mul_ofAdd, hQs _ (by omega)]
    rw [mul_one, hPR, hPs l (Or.inl hla)] at hext
    exact absurd hext.symm (mul_ne_zero hRl fun h ↦ hQ0 (by
      have := congrArg ((ofAdd l)⁻¹ • ·) h; rwa [inv_smul_smul, smul_zero] at this))
  · have hiS : i ∈ Q.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hQne, rfl⟩
    let u := (Q.support.image toAdd).max' ⟨i, hiS⟩
    have hbu := lt_of_lt_of_le hgt (Finset.le_max' _ i hiS)
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (Finset.max'_mem _ ⟨i, hiS⟩)
    have hQu : Q.coeff (ofAdd u) ≠ 0 := mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxu] at hx)
    have hext : (R' * Q).coeff (ofAdd d * ofAdd u) =
        R'.coeff (ofAdd d) * (ofAdd d • Q.coeff (ofAdd u)) :=
      coeff_mul_eq_of_forall_ne fun y hy hyd ↦ by
        have hlt : y.toAdd < d := lt_of_le_of_ne
          (not_lt.mp fun h ↦ mem_support_iff.mp hy (hRs y.toAdd h))
          fun h ↦ hyd (toAdd.injective (by simpa using h))
        rw [← ofAdd_add, inv_mul_ofAdd]
        have hgt_u : u < d + u - y.toAdd := by omega
        exact by_contra fun h0 ↦ hgt_u.not_ge
          (Finset.le_max' (Q.support.image toAdd) (d + u - y.toAdd)
            (Finset.mem_image.mpr ⟨ofAdd (d + u - y.toAdd), mem_support_iff.mpr h0, rfl⟩))
    rw [← ofAdd_add, hPR, hPs (d + u) (Or.inr (by omega))] at hext
    exact absurd hext.symm (mul_ne_zero hRd fun h ↦ hQu (by
      have := congrArg ((ofAdd d)⁻¹ • ·) h; rwa [inv_smul_smul, smul_zero] at this))

end SkewMonoidAlgebra
