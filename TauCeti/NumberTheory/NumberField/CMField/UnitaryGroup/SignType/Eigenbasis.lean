/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignType
import TauCeti.Analysis.Matrix.Hermitian.Signature.Sign
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable

/-!
# Eigenbases of elliptic similitudes and the signs at the roots

Let `y` be an elliptic similitude of a form `β` over a CM field `E`, and `φ` a complex embedding of
`E`. The complex roots `r` of the characteristic polynomial of `y` under `φ` are numbered by the
index type `n` (`Polynomial.rootEnumeration`), and signs `ε : n → SignType` at the roots are
expressed by the condition that `β^φ * p(y^φ)` is positive definite, for `p` the sign polynomial of
`ε` (`Matrix.signPolynomial`). This file reads the condition in an eigenbasis of `y^φ`.

For signs `t : n → {1, -1}` and a permutation `σ`, the signs `t (σ⁻¹ i)` at the roots `r i` mean
that some complex basis turns `β^φ` into `diag(t)` and `y^φ` into `diag(r ∘ σ)`. The signs at the
roots are determined by `y` and `β`. So if `β^φ` is `diag(t)` in some complex basis, which need not
be an eigenbasis of `y^φ`, the permutations `σ` with this property are as many as the permutations
fixing `t`.

## Main results

* `Matrix.IsEllipticSimilitude.posDef_signPolynomial_iff_exists_eigenbasis`: signs at the roots and
  eigenbases.
* `Matrix.IsEllipticSimilitude.eq_of_posDef_signPolynomial`: uniqueness of the signs at the roots.
* `Matrix.IsEllipticSimilitude.natCard_perm_posDef_signPolynomial`: the number of permutations `σ`
  for which the signs at the roots are `t ∘ σ⁻¹`.

## Attribution

Adapted from `New.Space.card_perm_posDef` and `New.Space.exists_ratEmbed_eq_diagTorus` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Polynomial NumberField Finset Equiv
open scoped ComplexOrder

namespace Matrix.IsEllipticSimilitude

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {y β : Matrix n n E} {ν : ℚ}

/-- An eigenbasis in which the form is diagonal can be scaled so that the diagonal entries are given
signs, if these are the signs of the entries. -/
private theorem exists_scaled_eigenbasis {A B : Matrix n n ℂ} {P : GL n ℂ} {d b : n → ℂ}
    (hP : A * P = P * diagonal d) (hb : (P : Matrix n n ℂ)ᴴ * B * P = diagonal b) {t : n → ℤˣ}
    (ht : ∀ i, 0 < b i * ((t i : ℤ) : ℂ)) :
    ∃ k : GL n ℂ, (k : Matrix n n ℂ)ᴴ * B * k = diagonal (fun i ↦ ((t i : ℤ) : ℂ)) ∧
      A * k = k * diagonal d := by
  have hsq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  -- `b i = a i * t i` with `0 < a i`, and the `i`-th column is divided by the square root of `a i`
  obtain ⟨a, ha, hab⟩ : ∃ a : n → ℝ, (∀ i, 0 < a i) ∧ ∀ i, (a i : ℂ) = b i * ((t i : ℤ) : ℂ) :=
    ⟨fun i ↦ (b i * ((t i : ℤ) : ℂ)).re, fun i ↦ (Complex.pos_iff.1 (ht i)).1,
      fun i ↦ Complex.ext rfl (Complex.pos_iff.1 (ht i)).2⟩
  have hc (i) : ((√(a i) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ha i)).ne')
  let c (i : n) : ℂˣ := .mk0 _ (hc i)
  have hbt (i) : b i = a i * ((t i : ℤ) : ℂ) := by rw [hab, mul_assoc, hsq, mul_one]
  have hcc (i) : star ((√(a i) : ℝ) : ℂ)⁻¹ * b i * ((√(a i) : ℝ) : ℂ)⁻¹ = ((t i : ℤ) : ℂ) := by
    have h : ((√(a i) : ℝ) : ℂ) * (√(a i) : ℝ) = a i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha i).le]
    have h' : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha i).ne'
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, hbt]
    calc _ = a i * (((√(a i) : ℝ) : ℂ) * (√(a i) : ℝ))⁻¹ * ((t i : ℤ) : ℂ) := by
          rw [mul_inv]
          ring
      _ = _ := by rw [h, mul_inv_cancel₀ h', one_mul]
  refine ⟨P * GeneralLinearGroup.diagonal c, ?_, ?_⟩
  · rw [Units.val_mul, conjTranspose_mul, GeneralLinearGroup.coe_diagonal_apply]
    calc _ = (diagonal fun i ↦ (c i : ℂ))ᴴ * ((P : Matrix n n ℂ)ᴴ * B * P) *
          diagonal fun i ↦ (c i : ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hb, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
        exact congrArg diagonal (funext hcc)
  · rw [Units.val_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, Matrix.mul_assoc,
      GeneralLinearGroup.coe_diagonal_apply, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

/-- An elliptic similitude of `β` has, for every order `r ∘ σ` of the numbered roots, an eigenbasis
with these eigenvalues in which the form `β` is diagonal. -/
private theorem exists_eigenbasis_rootEnumeration (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ)
    (σ : Perm n) : ∃ (P : GL n ℂ) (b : n → ℂ),
      y.map φ * P = P * diagonal (fun i ↦ (y.charpoly.map φ).rootEnumeration ℂ n (σ i)) ∧
        (P : Matrix n n ℂ)ᴴ * β.map φ * P = diagonal b := by
  obtain ⟨P, d, b, hP, hb, -⟩ := h.exists_mul_eq_mul_diagonal φ
  have hsep : (y.map φ).charpoly.Separable := by
    rw [charpoly_map]
    exact h.separable_charpoly.map
  -- the eigenvalues `d` are the numbered roots, in some order `τ`
  have h_range (i) : d i ∈ Set.range ((y.charpoly.map φ).rootEnumeration ℂ n) :=
    (mem_range_rootEnumeration_charpoly_map_iff (IsAlgClosed.splits _)).2
      (isRoot_of_mem_roots (mem_roots_charpoly_of_mul_eq_mul_diagonal hP i))
  choose τ hτ using h_range
  have h_inj : Function.Injective τ := fun i j hij ↦
    injective_of_separable_of_mul_eq_mul_diagonal hsep hP (by rw [← hτ, hij, hτ])
  let τ' : Perm n := .ofBijective τ (Finite.injective_iff_bijective.1 h_inj)
  -- the columns of `P` are permuted by `ρ`
  let ρ : Perm n := σ.trans τ'.symm
  have hρ (i) : d (ρ i) = (y.charpoly.map φ).rootEnumeration ℂ n (σ i) := by
    rw [← hτ]
    exact congrArg _ (τ'.apply_symm_apply (σ i))
  have hQ : IsUnit ((P : Matrix n n ℂ).submatrix (Equiv.refl n) ρ) :=
    (isUnit_submatrix_equiv _ _).2 P.isUnit
  refine ⟨hQ.unit, b ∘ ρ, ?_, ?_⟩
  · calc y.map φ * (P : Matrix n n ℂ).submatrix (Equiv.refl n) ρ
        = (y.map φ * P).submatrix (Equiv.refl n) ρ := rfl
      _ = _ := by
        rw [hP, ← submatrix_mul_equiv _ _ _ ρ, submatrix_diagonal_equiv]
        exact congrArg _ (congrArg diagonal (funext hρ))
  · calc ((P : Matrix n n ℂ).submatrix (Equiv.refl n) ρ)ᴴ * β.map φ *
          (P : Matrix n n ℂ).submatrix (Equiv.refl n) ρ
        = ((P : Matrix n n ℂ)ᴴ * β.map φ * P).submatrix ρ ρ := rfl
      _ = _ := by rw [hb, submatrix_diagonal_equiv]

/-- **The signs of a form at the roots, by an eigenbasis.** Let `y` be an elliptic similitude of
`β`, `φ` a complex embedding, `r` the numbered complex roots of the characteristic polynomial of `y`
under `φ`, `t` signs and `σ` a permutation. The form `β^φ * p(y^φ)`, for `p` the sign polynomial
with value `t (σ⁻¹ i)` at `r i`, is positive definite if and only if there is a complex basis in
which the form `β^φ` is `diag(t)` and `y^φ` is `diag(r ∘ σ)`. -/
theorem posDef_signPolynomial_iff_exists_eigenbasis (h : y.IsEllipticSimilitude β ν)
    (φ : E →+* ℂ) (t : n → ℤˣ) (σ : Perm n) :
    (β.map φ * aeval (y.map φ)
        (signPolynomial φ y fun i ↦ SignType.sign (t (σ.symm i) : ℤ))).PosDef ↔
      ∃ k : GL n ℂ, (k : Matrix n n ℂ)ᴴ * β.map φ * k = diagonal (fun i ↦ ((t i : ℤ) : ℂ)) ∧
        y.map φ * k = k * diagonal fun i ↦ (y.charpoly.map φ).rootEnumeration ℂ n (σ i) := by
  have h_sign (u : ℤˣ) : ((SignType.sign (u : ℤ) : SignType) : ℂ) = ((u : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hsep := h.separable_charpoly.map (f := φ)
  constructor
  · intro h_pos
    obtain ⟨P, b, hP, hb⟩ := h.exists_eigenbasis_rootEnumeration φ σ
    refine exists_scaled_eigenbasis hP hb fun i ↦ ?_
    have h_pos' := (posDef_mul_aeval_iff hP hb _).1 h_pos i
    rwa [eval_signPolynomial_rootEnumeration hsep, h_sign, symm_apply_apply] at h_pos'
  · rintro ⟨k, hk, hk'⟩
    refine (posDef_mul_aeval_iff hk' hk _).2 fun i ↦ ?_
    rw [eval_signPolynomial_rootEnumeration hsep, h_sign, symm_apply_apply]
    rcases Int.units_eq_one_or (t i) with hi | hi <;> simp [hi]

/-- **The signs at the roots are unique.** Let `y` be an elliptic similitude of `β` and `φ` a
complex embedding. If the forms `β^φ * p(y^φ)` and `β^φ * p'(y^φ)` are positive definite, for the
sign polynomials `p` and `p'` of `ε` and `ε'`, then `ε = ε'`. -/
theorem eq_of_posDef_signPolynomial (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ)
    {ε ε' : n → SignType}
    (hε : (β.map φ * aeval (y.map φ) (signPolynomial φ y ε)).PosDef)
    (hε' : (β.map φ * aeval (y.map φ) (signPolynomial φ y ε')).PosDef) : ε = ε' := by
  obtain ⟨P, b, hP, hb⟩ := h.exists_eigenbasis_rootEnumeration φ 1
  have hsep := h.separable_charpoly.map (f := φ)
  ext i : 1
  have h₁ := (posDef_mul_aeval_iff hP hb _).1 hε i
  have h₂ := (posDef_mul_aeval_iff hP hb _).1 hε' i
  rw [Perm.one_apply, eval_signPolynomial_rootEnumeration hsep] at h₁ h₂
  cases hi : ε i <;> cases hi' : ε' i <;> simp_all [Complex.lt_def] <;> linarith

/-- **The orders of the roots with given signs.** Let `y` be an elliptic similitude of `β`, `φ` a
complex embedding, and suppose that the form `β^φ` is `diag(t)` in some complex basis, for signs
`t`. The permutations `σ` such that `β^φ * p(y^φ)` is positive definite, for `p` the sign polynomial
with value `t (σ⁻¹ i)` at the `i`-th root, are as many as the permutations fixing `t`. -/
theorem natCard_perm_posDef_signPolynomial (h : y.IsEllipticSimilitude β ν) (φ : E →+* ℂ)
    {t : n → ℤˣ} {g : GL n ℂ}
    (hg : (g : Matrix n n ℂ)ᴴ * β.map φ * g = diagonal (fun i ↦ ((t i : ℤ) : ℂ))) :
    Nat.card {σ : Perm n // (β.map φ * aeval (y.map φ)
        (signPolynomial φ y fun i ↦ SignType.sign (t (σ.symm i) : ℤ))).PosDef} =
      Nat.card {σ : Perm n // t ∘ σ = t} := by
  classical
  have h_gram (Q : GL n ℂ) : ((g⁻¹ * Q : GL n ℂ) : Matrix n n ℂ)ᴴ *
      diagonal (fun i ↦ ((t i : ℤ) : ℂ)) * (g⁻¹ * Q : GL n ℂ) =
        (Q : Matrix n n ℂ)ᴴ * β.map φ * Q := by
    have hQ : (g : Matrix n n ℂ) * (g⁻¹ * Q : GL n ℂ) = Q := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [← hg]
    conv_rhs => rw [← hQ, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  -- the diagonal entries `b` of the form in an eigenbasis are real and nonzero, with signs `ε`
  obtain ⟨P, b, hP, hb⟩ := h.exists_eigenbasis_rootEnumeration φ 1
  have hb' := (h_gram P).trans hb
  have hb_herm : (diagonal b).IsHermitian := hb' ▸ isHermitian_conjTranspose_mul_mul _
    (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp))
  have hb_unit : IsUnit (diagonal b) := hb' ▸ (((g⁻¹ * P).isUnit.star).mul
    (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ by
      rcases Int.units_eq_one_or (t i) with hi | hi <;> simp [hi]))).mul (g⁻¹ * P).isUnit
  let ε (i : n) : ℤˣ := if 0 < b i then 1 else -1
  have hε (i) : 0 < b i * ((ε i : ℤ) : ℂ) := by
    have h_im : (b i).im = 0 := Complex.conj_eq_iff_im.1 (by simpa using hb_herm.apply i i)
    have h_re : (b i).re ≠ 0 := fun h_re ↦
      ((Pi.isUnit_iff.1 (isUnit_diagonal.1 hb_unit)) i).ne_zero (Complex.ext h_re h_im)
    by_cases hi : 0 < b i
    · simp [ε, hi]
    · simp only [Complex.pos_iff, h_im, and_true, not_lt] at hi
      simp [ε, Complex.pos_iff, Complex.neg_iff, h_im, hi.not_gt, hi.lt_of_ne h_re]
  obtain ⟨k, hk, hk'⟩ := exists_scaled_eigenbasis hP hb hε
  -- by Sylvester's law of inertia they are a rearrangement of `t`
  obtain ⟨e, he⟩ : ∃ e : Perm n, ∀ j, t (e j) = ε j :=
    exists_equiv_of_conjTranspose_mul_diagonal_mul_eq rfl ((h_gram k).trans hk)
  have h₀ : (β.map φ * aeval (y.map φ)
      (signPolynomial φ y fun i ↦ SignType.sign (ε i : ℤ))).PosDef := by
    -- `(1 : Perm n).symm i` reduces to `i`
    exact (h.posDef_signPolynomial_iff_exists_eigenbasis φ ε 1).2 ⟨k, hk, hk'⟩
  have h_inj {u v : ℤˣ} (huv : SignType.sign (u : ℤ) = SignType.sign (v : ℤ)) : u = v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all
  refine Nat.card_congr (subtypeEquiv ((Equiv.inv _).trans (.mulRight e⁻¹)) fun σ ↦ ?_)
  have h_iff : (β.map φ * aeval (y.map φ)
      (signPolynomial φ y fun i ↦ SignType.sign (t (σ.symm i) : ℤ))).PosDef ↔
        ∀ i, t (σ.symm i) = t (e i) := by
    refine ⟨fun hσ i ↦ ?_, fun hσ ↦ ?_⟩
    · rw [he]
      exact h_inj (congrFun (h.eq_of_posDef_signPolynomial φ hσ h₀) i)
    · simpa only [hσ, he] using h₀
  rw [h_iff, e.symm.surjective.forall, funext_iff]
  simp [Perm.inv_def]

end Matrix.IsEllipticSimilitude
