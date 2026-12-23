/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.Analysis.HeisenbergModel.Fock.PosBlockHom
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.StackedDet

/-!
# The unitary pair action of the positive block on polynomial vectors

Let `T` be a finite type of places and `j : m ⊕ l ≃ n`. The pairs `(u, k)` of families
`u_τ ∈ U(a)` and `k_τ ∈ U(m)` act on the Fock space of the signs `(τ, i, c) ↦ blockSigns j c` of
`a × n` matrices, by `TauCeti.Fock.piPairWeil` at `u` and at the images `diag(k_τ, 1)` of `k_τ` in
the positive block (`TauCeti.Fock.posBlockHom`).

A polynomial `P` in the entries of `a × m` matrices `X_τ` gives a Fock vector by placing `X_τ` in
the positive columns `j ∘ inl`. On these vectors the action is the substitution
`X_τ ↦ u_τᵀ X_τ (k_τ⁻¹)ᵀ` in `P`, times a product of powers of determinants. A product of
determinants of constant `p × m` matrices stacked over the `X_τ` (`TauCeti.stackedDetProd`)
therefore goes to a multiple of such a product. For the weights `γ τ = card l - card (ι τ)`, where
`ι τ` indexes the constant matrices at `τ`, the multiple does not depend on `u`.

The positive block of the group of the rows acts in the same way on matched polynomials
(`TauCeti.matchedPoly`) of `n × b` matrices, where `f : p ⊕ l ≃ b` gives the signs of the columns:
the family `k` multiplies the constant `p × m` matrices by `k_τᵀ` on the right.

## Main results

* `TauCeti.Fock.piPairWeil_posBlockHom_polyVector_rename`: the action on polynomials in the
  variables of the positive columns.
* `TauCeti.Fock.piPairWeil_posBlockHom_polyVector_stackedDetProd`: the action on products of stacked
  determinants.
* `TauCeti.Fock.piPairWeil_posBlockHom_polyVector_matchedPoly`: the action of the positive block of
  the row group on matched polynomials.

## Attribution

Adapted from `New.Rows.realPairWeil_stackedDetProd` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. The source takes the infinite places of a
number field and the weights `γ τ = card l - card (ι τ)`, `γ' = 0`; here the places form any finite
type and the weights are arbitrary. The action on a general polynomial is a step of the proof there.
The action on matched polynomials is adapted in the same way from
`New.Rows.realPairWeil_matchedPoly` in the same file.
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.Fock

variable {T a m l n : Type*} [Fintype T] [DecidableEq T] [Fintype a] [DecidableEq a]
  [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n]
  (j : m ⊕ l ≃ n) (γ γ' : T → ℤ)

/-- **The positive block on polynomial vectors.** Let `P` be a polynomial in the entries of `a × m`
matrices `X_τ`, read in the columns `j ∘ inl` of `a × n` matrices. The pair of `u_τ ∈ U(a)` and the
images of `k_τ ∈ U(m)` in the positive block sends the Fock vector of `P` to
`∏_τ det(u_τ)^(γ_τ - card l) * det(k_τ)^(γ'_τ)` times the Fock vector of `P` after the substitution
`X_τ ↦ u_τᵀ X_τ (k_τ⁻¹)ᵀ`. -/
theorem piPairWeil_posBlockHom_polyVector_rename (u : T → unitaryGroup (1 : a → ℤˣ))
    (k : T → unitaryGroup (1 : m → ℤˣ)) (P : MvPolynomial (T × a × m) ℂ) :
    piPairWeil (1 : a → ℤˣ) (blockSigns j) T γ γ' (u, fun τ ↦ posBlockHom j (k τ))
        (polyVector _ (rename (Prod.map id (Prod.map id (j ∘ Sum.inl))) P)) =
      (∏ τ, ((u τ : GL a ℂ) : Matrix a a ℂ).det ^ (γ τ - Fintype.card l) *
          ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ γ' τ) •
        polyVector _ (rename (Prod.map id (Prod.map id (j ∘ Sum.inl)))
          (familyMvPolynomialSubst (fun τ ↦ ((u τ : GL a ℂ) : Matrix a a ℂ)ᵀ)
            (fun τ ↦ (((k τ : GL m ℂ)⁻¹ : GL m ℂ) : Matrix m m ℂ)ᵀ) P)) := by
  rw [piPairWeil_polyVector_of_signBlocks]
  · congr 1
    · refine Finset.prod_congr rfl fun τ _ ↦ ?_
      have h_univ : ({i | (1 : a → ℤˣ) i = 1} : Finset a) = Finset.univ := by simp
      have h_empty : ({i | (1 : a → ℤˣ) i = -1} : Finset a) = ∅ := by
        simp [show (1 : ℤˣ) ≠ -1 by decide]
      have h_card : Fintype.card {i : a // (1 : a → ℤˣ) i = -1} = 0 := by
        rw [Fintype.card_subtype, h_empty, Finset.card_empty]
      simp only [UnitsInt.univ]
      rw [Finset.prod_pair (by decide)]
      simp only [det_toSquareBlock_eq_principalMinor, principalMinor_posBlockHom_eq_det,
        principalMinor_posBlockHom_eq_one, card_blockSigns_eq_neg_one, h_univ, h_empty, h_card,
        principalMinor_univ, principalMinor_empty]
      simp
    · congr 1
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      refine AlgHom.congr_fun (algHom_ext fun ⟨τ, i, c⟩ ↦ ?_) P
      have h_inv : (fromBlocks ((k τ : GL m ℂ) : Matrix m m ℂ) 0 0 (1 : Matrix l l ℂ))⁻¹ =
          fromBlocks ((k τ : GL m ℂ) : Matrix m m ℂ)⁻¹ 0 0 1 :=
        inv_eq_right_inv (by simp [fromBlocks_multiply])
      simp only [AlgHom.comp_apply, rename_X, linearSubst_X, Prod.map, id, Function.comp]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single τ (fun τ' _ h ↦ by simp [h.symm]) (by simp)]
      trans ∑ r, ∑ c', C (((u τ : GL a ℂ) : Matrix a a ℂ) r i) *
          C (((k τ : GL m ℂ) : Matrix m m ℂ)⁻¹ c c') * X (τ, r, j (.inl c'))
      · simp [h_inv, Fintype.sum_prod_type, ← j.sum_comp]
      · rw [Finset.sum_comm]
        simp [Matrix.mul_apply, Finset.sum_mul, mul_right_comm]
  · intro τ i i' h
    exact absurd rfl h
  · intro τ
    exact mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (posBlockHom_mem_blockDiagonalSubalgebra j (k τ))

/-- **The positive block on products of stacked determinants.** For `e : p ⊕ a ≃ m` and constant
`p × m` matrices `M τ i`, `i : ι τ`, the pair of `u_τ ∈ U(a)` and the images of `k_τ ∈ U(m)` in the
positive block sends the Fock vector of `stackedDetProd e` for the matrices `M τ i * (k_τ⁻¹)ᵀ` to
`∏_τ det(u_τ)^(γ_τ + card (ι τ) - card l) * det(k_τ)^(γ'_τ - card (ι τ))` times the one for the
matrices `M τ i`. -/
theorem piPairWeil_posBlockHom_polyVector_stackedDetProd {p : Type*} [Fintype p] [DecidableEq p]
    {ι : T → Type*} [∀ τ, Fintype (ι τ)] (e : p ⊕ a ≃ m) (M : (τ : T) → ι τ → Matrix p m ℂ)
    (u : T → unitaryGroup (1 : a → ℤˣ)) (k : T → unitaryGroup (1 : m → ℤˣ)) :
    piPairWeil (1 : a → ℤˣ) (blockSigns j) T γ γ' (u, fun τ ↦ posBlockHom j (k τ))
        (polyVector _ (rename (Prod.map id (Prod.map id (j ∘ Sum.inl)))
          (stackedDetProd e fun τ i ↦
            M τ i * (((k τ : GL m ℂ)⁻¹ : GL m ℂ) : Matrix m m ℂ)ᵀ))) =
      (∏ τ, ((u τ : GL a ℂ) : Matrix a a ℂ).det ^ (γ τ + Fintype.card (ι τ) - Fintype.card l) *
          ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ (γ' τ - Fintype.card (ι τ))) •
        polyVector _ (rename (Prod.map id (Prod.map id (j ∘ Sum.inl))) (stackedDetProd e M)) := by
  rw [piPairWeil_posBlockHom_polyVector_rename, familyMvPolynomialSubst_stackedDetProd, map_smul,
    map_smul, smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hu := GeneralLinearGroup.det_ne_zero (u τ : GL a ℂ)
  have hk := GeneralLinearGroup.det_ne_zero (k τ : GL m ℂ)
  simp only [det_transpose, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
  rw [add_sub_right_comm, zpow_add₀ hu, zpow_sub₀ hk, zpow_natCast, zpow_natCast, mul_pow, inv_pow]
  field_simp

section Matched

variable {b p : Type*} [Fintype b] [DecidableEq b] [Fintype p] [DecidableEq p]
  {ι : T → Type*} [∀ τ, Fintype (ι τ)]

/-- **The positive block on matched polynomials.** For `j : m ⊕ l ≃ n` and `f : p ⊕ l ≃ b`, the
images of `k_τ ∈ U(m)` in the positive block of the row group send the Fock vector of
`matchedPoly j f η` to `∏_τ det(k_τ)^(γ_τ - card l)` times that of `matchedPoly j f (η * kᵀ)`. -/
theorem piPairWeil_posBlockHom_polyVector_matchedPoly (f : p ⊕ l ≃ b)
    (η : (τ : T) → ι τ → Matrix p m ℂ) (k : T → unitaryGroup (1 : m → ℤˣ)) :
    piPairWeil (blockSigns j) (blockSigns f) T γ γ' (fun τ ↦ posBlockHom j (k τ), 1)
        (polyVector _ (matchedPoly j f η)) =
      (∏ τ, ((k τ : GL m ℂ) : Matrix m m ℂ).det ^ (γ τ - Fintype.card l)) •
        polyVector _ (matchedPoly j f fun τ i ↦ η τ i * ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) := by
  rw [piPairWeil_polyVector_of_signBlocks]
  · congr 1
    · refine Finset.prod_congr rfl fun τ _ ↦ ?_
      simp only [UnitsInt.univ]
      rw [Finset.prod_pair (by decide)]
      simp only [det_toSquareBlock_eq_principalMinor, principalMinor_posBlockHom_eq_det,
        principalMinor_posBlockHom_eq_one, card_blockSigns_eq_neg_one]
      simp [principalMinor_def]
    · congr 1
      -- Only the variables whose row and column have the same sign occur in `matchedPoly`.
      let Y (τ : T) : Matrix n b (MvPolynomial (T × n × b) ℂ) :=
        of fun r c ↦ if blockSigns j r = blockSigns f c then X (τ, r, c) else 0
      have h_vars : aeval (fun v : T × n × b ↦ Y v.1 v.2.1 v.2.2) (matchedPoly j f η) =
          matchedPoly j f η := by
        have h_inl (τ : T) : (Y τ).submatrix (j ∘ Sum.inl) (f ∘ Sum.inl) =
            (of fun r c ↦ X (τ, r, c)).submatrix (j ∘ Sum.inl) (f ∘ Sum.inl) := by ext; simp [Y]
        have h_inr (τ : T) : (Y τ).submatrix (j ∘ Sum.inr) (f ∘ Sum.inr) =
            (of fun r c ↦ X (τ, r, c)).submatrix (j ∘ Sum.inr) (f ∘ Sum.inr) := by ext; simp [Y]
        rw [aeval_matchedPoly]
        simp only [h_inl, h_inr]
        rw [← aeval_matchedPoly]
        exact aeval_X_left_apply _
      have h_subst := familyMvPolynomialSubst_matchedPoly j f η
        (fun τ ↦ ((k τ : GL m ℂ) : Matrix m m ℂ)ᵀ) fun _ ↦ 1
      simp only [det_one, one_pow, Finset.prod_const_one, one_smul] at h_subst
      rw [← h_subst, ← h_vars, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
      refine AlgHom.congr_fun (algHom_ext fun ⟨τ, r, c⟩ ↦ ?_) _
      obtain ⟨r, rfl⟩ := j.surjective r
      obtain ⟨c, rfl⟩ := f.surjective c
      by_cases h : blockSigns j (j r) = blockSigns f (f c)
      · simp only [AlgHom.comp_apply, aeval_X, Y, of_apply, ite_eq_left h, linearSubst_X,
          familyMvPolynomialSubst_submatrix_X]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single τ (fun τ' _ h ↦ by simp [h.symm]) (by simp)]
        rcases r with r | r <;> rcases c with c | c <;>
          simp_all [Matrix.mul_apply, Fintype.sum_prod_type, ← j.sum_comp, ← f.sum_comp,
            Matrix.one_apply, apply_ite C, ite_mul]
      · simp [Y, h]
  · intro τ
    exact mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (posBlockHom_mem_blockDiagonalSubalgebra j (k τ))
  · intro τ i i' h
    simp [show i ≠ i' from fun h' ↦ h (h' ▸ rfl)]

end Matched

end TauCeti.Fock
