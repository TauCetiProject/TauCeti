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
  have hQ : IsUnit ((P : Matrix n n ℂ).submatrix id ρ) :=
    (isUnit_submatrix_equiv (Equiv.refl n) ρ).2 P.isUnit
  refine ⟨hQ.unit, b ∘ ρ, ?_, ?_⟩
  · have h_mul : y.map φ * (P : Matrix n n ℂ).submatrix id ρ = (y.map φ * P).submatrix id ρ := by
      simpa only [submatrix_id_id, coe_refl] using
        submatrix_mul_equiv (y.map φ) (P : Matrix n n ℂ) id (Equiv.refl n) ρ
    rw [IsUnit.unit_spec, h_mul, hP, ← submatrix_mul_equiv _ _ _ ρ, submatrix_diagonal_equiv]
    simp only [Function.comp_def, hρ]
  · rw [IsUnit.unit_spec, conjTranspose_submatrix, ← submatrix_diagonal_equiv, ← hb]
    simpa only [submatrix_id_id, coe_refl] using
      (congrArg (· * (P : Matrix n n ℂ).submatrix id ρ)
        (submatrix_mul_equiv (P : Matrix n n ℂ)ᴴ (β.map φ) ρ (Equiv.refl n) id)).trans
          (submatrix_mul_equiv ((P : Matrix n n ℂ)ᴴ * β.map φ) (P : Matrix n n ℂ) ρ
            (Equiv.refl n) ρ)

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
    refine exists_conjTranspose_mul_mul_eq_diagonal_and_mul_eq hP hb fun i ↦ ?_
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
  obtain ⟨k, hk, hk'⟩ := exists_conjTranspose_mul_mul_eq_diagonal_and_mul_eq hP hb hε
  -- by Sylvester's law of inertia they are a rearrangement of `t`
  obtain ⟨e, he⟩ : ∃ e : Perm n, ∀ j, t (e j) = ε j :=
    exists_equiv_of_conjTranspose_mul_diagonal_mul_eq rfl ((h_gram k).trans hk)
  have h₀ : (β.map φ * aeval (y.map φ)
      (signPolynomial φ y fun i ↦ SignType.sign (ε i : ℤ))).PosDef := by
    simpa only [← Perm.inv_def, inv_one, Perm.one_apply] using
      (h.posDef_signPolynomial_iff_exists_eigenbasis φ ε 1).2 ⟨k, hk, hk'⟩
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
