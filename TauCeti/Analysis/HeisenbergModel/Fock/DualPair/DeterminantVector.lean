/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import Mathlib.Algebra.MvPolynomial.Supported
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Determinant vectors in the Fock model of a dual pair

Let `ε`, `ε'` be signs on finite types `R`, `C`, and `T` a finite type of places. The Fock space of
the signs `(τ, i, c) ↦ ε i * ε' c` is the model of the dual pair of the products over `T` of the
groups `U(ε)` and `U(ε')`. A family `F` of `C × R` matrices and exponents `e τ σ`, for `τ` in `T`
and a sign `σ`, give the **determinant vector**, whose value at `x` is
`conj (∏_{τ,σ} det (x_τ|_σ F_τ|_σ) ^ e τ σ)` times the Gaussian, where `|_σ` is the block of the
indices of sign `σ` on both sides. It is the Fock vector of a polynomial in the variables of
positive sign, a product of powers of determinants of matrices of linear forms.

Block diagonal elements of the dual pair send determinant vectors to multiples of determinant
vectors. For exponents matched to the weights, the block diagonal elements of the product of the
groups `U(ε)` fix them.

## Main definitions

* `TauCeti.Fock.signBlockForm`: the matrix of linear forms on the block of sign `σ`.
* `TauCeti.Fock.detPoly`, `TauCeti.Fock.detVector`: the determinant polynomial and the determinant
  vector.

## Main results

* `TauCeti.Fock.detVector_apply`: the values of the determinant vector.
* `TauCeti.Fock.hasFiniteMoments_detVector`: determinant vectors have finite moments.
* `TauCeti.Fock.piPairWeil_detVector_of_signBlocks`: the action of block diagonal families.
* `TauCeti.Fock.piPairWeil_detVector_eq_self`: invariance under the block diagonal families of the
  first group, for exponents matched to the weights.

## References

Ported from `New.detPolyMatrix`, `New.detPoly`, `New.detVector`, `New.detVector_apply`,
`New.aeval_det_detPolyMatrix`, `New.realPairWeil_detVector`, `New.isSchwartzVector_smul_detVector`
and `New.detVector_of_isEmpty` in `src/Lib/SiegelWeil/Tower/TestVector.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source has the exponents `m w` for the sign `1` and `m w + 2 k` for the sign `-1`, and proves
invariance under the first group for the weights that make the second action trivial on the vacuum;
here the exponents are arbitrary and both groups act.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped ComplexConjugate MatrixGroups

namespace TauCeti.Fock

variable {R C T : Type*} [Fintype C] (ε : R → ℤˣ) (ε' : C → ℤˣ)

/-! ### The matrices of linear forms -/

omit [Fintype C] in
/-- The sign of the coordinate `(τ, i, c)` is `1` if and only if `i` and `c` have the same sign. -/
theorem blockSign_pairSigns_eq_one_iff {ε : R → ℤˣ} {ε' : C → ℤˣ} {τ : T} {i : R} {c : C} :
    blockSign T (pairSigns ε ε') (τ, i, c) = 1 ↔ ε i = ε' c := by
  rw [show blockSign T (pairSigns ε ε') (τ, i, c) = ε i * ε' c by simp [blockSign, pairSigns_apply],
    mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

/-- The square matrix on the indices of sign `σ` of `ε` whose entry at `(i, l)` is the linear form
`∑_c conj (F_τ)_{c,l} X_{τ,i,c}`, over the indices `c` of sign `σ` of `ε'`. -/
def signBlockForm (F : T → Matrix C R ℂ) (τ : T) (σ : ℤˣ) :
    Matrix {i // ε i = σ} {i // ε i = σ} (MvPolynomial (T × R × C) ℂ) :=
  (of fun i c ↦ (X (τ, i, c) : MvPolynomial (T × R × C) ℂ)).toBlock (ε · = σ) (ε' · = σ) *
    ((F τ).toBlock (ε' · = σ) (ε · = σ)).map fun z : ℂ ↦
      (MvPolynomial.C (conj z) : MvPolynomial (T × R × C) ℂ)

/-- The entry at `(i, l)` of the matrix of linear forms. -/
theorem signBlockForm_apply (F : T → Matrix C R ℂ) (τ : T) (σ : ℤˣ) (i l : {i // ε i = σ}) :
    signBlockForm ε ε' F τ σ i l =
      ∑ c : {c // ε' c = σ},
        (X (τ, (i : R), (c : C)) : MvPolynomial (T × R × C) ℂ) *
          MvPolynomial.C (conj (F τ c l)) := by
  simp [signBlockForm, Matrix.mul_apply]

variable [Fintype R] [DecidableEq R]

/-- The determinant of the matrix of linear forms, evaluated at the holomorphic coordinates of
`x`, is the conjugate of the determinant of the product `x_τ F_τ` of the blocks of sign `σ`. -/
theorem eval_det_signBlockForm (F : T → Matrix C R ℂ) (τ : T) (σ : ℤˣ) (x : T × R × C → ℂ) :
    eval (holomorphicCoord (blockSign T (pairSigns ε ε')) x) (signBlockForm ε ε' F τ σ).det =
      conj ((of fun i c ↦ x (τ, i, c)).toBlock (ε · = σ) (ε' · = σ) *
        (F τ).toBlock (ε' · = σ) (ε · = σ)).det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i l
  have h_sign (c : {c // ε' c = σ}) : blockSign T (pairSigns ε ε') (τ, (i : R), (c : C)) = 1 := by
    rw [blockSign_pairSigns_eq_one_iff, i.property, c.property]
  simp [signBlockForm_apply, Matrix.mul_apply, h_sign]

omit [Fintype C] [Fintype R] [DecidableEq R] in
/-- A sum over the indices of sign `σ` is the sum over all indices of a function that vanishes at
the others. -/
private theorem sum_sign_eq {κ M : Type*} [Fintype κ] [AddCommMonoid M] {δ : κ → ℤˣ} {σ : ℤˣ}
    {f : κ → M} (hf : ∀ i, δ i ≠ σ → f i = 0) : ∑ i : {i // δ i = σ}, f i = ∑ i, f i :=
  Fintype.sum_of_injective _ Subtype.val_injective _ _
    (fun i hi ↦ hf i fun h ↦ hi ⟨⟨i, h⟩, rfl⟩) fun _ ↦ rfl

variable {ε ε'} in
/-- **Substitution in the matrix of linear forms.** Let `Y_τ` and `Z_τ` not mix the signs, and let
the matrix `M` have the entry `(Y_τ)_{i a} (Z_τ)_{b j}` at `((τ, a, b), (τ, i, j))` if
`ε a = ε' b`, and `0` between different places. The substitution along `M` multiplies the
determinant of the matrix of linear forms of `F` by the determinant of the block of `Y_τ` of sign
`σ`, and replaces `F_τ` by `Z_τᴴ F_τ`. -/
theorem linearSubst_det_signBlockForm [DecidableEq T] [Fintype T]
    {Y : T → Matrix R R ℂ} {Z : T → Matrix C C ℂ} (hY : ∀ τ i j, ε i ≠ ε j → Y τ i j = 0)
    (hZ : ∀ τ i j, ε' i ≠ ε' j → Z τ i j = 0)
    {M : Matrix (T × R × C) (T × R × C) ℂ}
    (hM : ∀ τ a b d, ε a = ε' b →
      M (τ, a, b) d = if τ = d.1 then Y τ d.2.1 a * Z τ b d.2.2 else 0)
    (F : T → Matrix C R ℂ) (τ : T) (σ : ℤˣ) :
    linearSubst M (signBlockForm ε ε' F τ σ).det =
      MvPolynomial.C ((Y τ).toSquareBlock ε σ).det *
        (signBlockForm ε ε' (fun τ ↦ (Z τ)ᴴ * F τ) τ σ).det := by
  have h_mat : (linearSubst M).mapMatrix (signBlockForm ε ε' F τ σ) =
      (MvPolynomial.C (σ := T × R × C)).mapMatrix ((Y τ).toSquareBlock ε σ)ᵀ *
        signBlockForm ε ε' (fun τ ↦ (Z τ)ᴴ * F τ) τ σ := by
    ext1 a l
    -- The variable at `(τ, a, b)` becomes a sum over the indices of sign `σ`.
    have hX (b : {b // ε' b = σ}) : linearSubst M (X (τ, (a : R), (b : C))) =
        ∑ i : {i // ε i = σ}, ∑ j : {j // ε' j = σ},
          MvPolynomial.C (Y τ i a * Z τ b j) * X (τ, (i : R), (j : C)) := by
      rw [linearSubst_X, Fintype.sum_prod_type, Finset.sum_eq_single τ, Fintype.sum_prod_type,
        ← sum_sign_eq (δ := ε) (σ := σ)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sign_eq (δ := ε') (σ := σ)]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hM _ _ _ _ (a.property.trans b.property.symm), ite_eq_left rfl]
        · intro j hj
          rw [hM _ _ _ _ (a.property.trans b.property.symm), ite_eq_left rfl,
            hZ τ b j fun h ↦ hj (h.symm.trans b.property), mul_zero, map_zero, zero_mul]
      · intro i hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hM _ _ _ _ (a.property.trans b.property.symm), ite_eq_left rfl,
          hY τ i a fun h ↦ hi (h.trans a.property), zero_mul, map_zero, zero_mul]
      · intro τ' _ hτ'
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [hM _ _ _ _ (a.property.trans b.property.symm), ite_eq_right (Ne.symm hτ'), map_zero,
          zero_mul]
      · simp
    have hF (j : {j // ε' j = σ}) : conj (((Z τ)ᴴ * F τ) j l) =
        ∑ b : {b // ε' b = σ}, Z τ b j * conj (F τ b l) := by
      rw [sum_sign_eq (f := fun b ↦ Z τ b j * conj (F τ b l)) fun b hb ↦ by
        rw [hZ τ b j fun h ↦ hb (h.trans j.property), zero_mul]]
      simp [Matrix.mul_apply]
    rw [Matrix.mul_apply]
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      signBlockForm_apply, map_sum, map_mul, hX, algHom_C, transpose_apply, toSquareBlock_def,
      toBlock_apply, hF, Finset.mul_sum, Finset.sum_mul, MvPolynomial.algebraMap_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [AlgHom.map_det, h_mat, det_mul, ← RingHom.map_det, det_transpose]

/-! ### The determinant polynomial and the determinant vector -/

variable [Fintype T] (e : T → ℤˣ → ℕ) (F : T → Matrix C R ℂ)

/-- The **determinant polynomial** of a family `F` of `C × R` matrices with exponents `e`: the
product over the places `τ` and the signs `σ` of the `e τ σ`-th powers of the determinants of the
matrices of linear forms `TauCeti.Fock.signBlockForm`. -/
def detPoly : MvPolynomial (T × R × C) ℂ := ∏ τ, ∏ σ, (signBlockForm ε ε' F τ σ).det ^ e τ σ

theorem detPoly_def :
    detPoly ε ε' e F = ∏ τ, ∏ σ, (signBlockForm ε ε' F τ σ).det ^ e τ σ := (rfl)

/-- The determinant polynomial involves only the variables `X_{τ,i,c}` with `ε i = ε' c`, those of
positive sign. -/
theorem detPoly_mem_supported : detPoly ε ε' e F ∈
    supported ℂ {i : T × R × C | blockSign T (pairSigns ε ε') i = 1} := by
  refine prod_mem fun τ _ ↦ prod_mem fun σ _ ↦ pow_mem ?_ _
  rw [det_apply]
  refine sum_mem fun π _ ↦ ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ ↦ ?_) _
  rw [signBlockForm_apply]
  refine sum_mem fun c _ ↦ mul_mem (Algebra.subset_adjoin ⟨_, ?_, rfl⟩)
    ((supported ℂ _).algebraMap_mem _)
  rw [Set.mem_ofPred_eq, blockSign_pairSigns_eq_one_iff, (π i).property, c.property]

variable [DecidableEq C] [DecidableEq T]

/-- The **determinant vector** of a family `F` of `C × R` matrices with exponents `e`: the Fock
vector of the determinant polynomial `TauCeti.Fock.detPoly`. -/
def detVector : FockSpace (blockSign T (pairSigns ε ε')) := polyVector _ (detPoly ε ε' e F)

theorem detVector_def : detVector ε ε' e F = polyVector _ (detPoly ε ε' e F) := (rfl)

/-- **Values of the determinant vector**: at `x` it is the Gaussian times the conjugate of the
product over `τ` and `σ` of the `e τ σ`-th powers of the determinants of the products `x_τ F_τ` of
the blocks of sign `σ`. -/
theorem detVector_apply (x : T × R × C → ℂ) :
    detVector ε ε' e F x =
      conj (∏ τ, ∏ σ, ((of fun i c ↦ x (τ, i, c)).toBlock (ε · = σ) (ε' · = σ) *
        (F τ).toBlock (ε' · = σ) (ε · = σ)).det ^ e τ σ) * gaussian _ x := by
  simp only [detVector_def, polyVector_apply, detPoly_def, map_prod, map_pow,
    eval_det_signBlockForm]

/-- With all exponents `0` the determinant vector is the vacuum. -/
@[simp]
theorem detVector_zero : detVector ε ε' 0 F = ReproducingModel.vacuum := by
  simp [detVector_def, detPoly_def]

/-- If there are no rows, the determinant vector is the vacuum. -/
@[simp]
theorem detVector_of_isEmpty [IsEmpty R] : detVector ε ε' e F = ReproducingModel.vacuum := by
  simp [detVector_def, detPoly_def]

/-- Determinant vectors have finite moments. -/
theorem hasFiniteMoments_detVector : HasFiniteMoments (detVector ε ε' e F) :=
  hasFiniteMoments_polyVector _

/-! ### The action of block diagonal families -/

variable {ε ε'} (γ γ' : T → ℤ)

/-- **The action of block diagonal families on determinant vectors.** If no `p.1 τ ∈ U(ε)` and no
`p.2 τ ∈ U(ε')` mixes its signs, the action of the pair of families `p` sends the determinant
vector of `F` to a multiple of that of `τ ↦ p.2 τ F_τ`. The scalar is the product over `τ` and `σ`
of `det (p.1 τ|_σ) ^ (γ τ - #{c : ε' c = -σ} + e τ σ)` and
`det (p.2 τ|_σ) ^ (γ' τ + #{r : ε r = -σ})`, where `|_σ` is the block of sign `σ`. -/
theorem piPairWeil_detVector_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0) :
    piPairWeil ε ε' T γ γ' p (detVector ε ε' e F) =
      (∏ τ, ∏ σ : ℤˣ, (((p.1 τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
          (γ τ - Fintype.card {c // ε' c = -σ} + e τ σ) *
        (((p.2 τ : GL C ℂ) : Matrix C C ℂ).toSquareBlock ε' σ).det ^
          (γ' τ + Fintype.card {r // ε r = -σ})) •
      detVector ε ε' e fun τ ↦ ((p.2 τ : GL C ℂ) : Matrix C C ℂ) * F τ := by
  -- `p.2 τ` is unitary, so `((p.2 τ)⁻¹)ᴴ = p.2 τ`.
  have h_inv (τ : T) : (((p.2 τ : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ) =
      ((p.2 τ : GL C ℂ) : Matrix C C ℂ)ᴴ :=
    coe_inv_eq_star_of_mem_unitarySubgroup (mem_unitarySubgroup_of_signBlocks _ (hh τ))
  have h_ne (τ : T) (σ : ℤˣ) :
      (((p.1 τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ≠ 0 := by
    have h_tri : ((p.1 τ : GL R ℂ) : Matrix R R ℂ).BlockTriangular ε :=
      fun i j hij ↦ hg τ i j hij.ne'
    exact (h_tri.isUnit_det_toSquareBlock (isUnits_det_units _) σ).ne_zero
  rw [detVector_def, piPairWeil_polyVector_of_signBlocks _ _ _ _ hg hh]
  -- The substitution matrix enters only through its rows at the variables of positive sign.
  generalize h_M : (Matrix.of _ : Matrix (T × R × C) (T × R × C) ℂ) = M
  have h_poly : linearSubst M (detPoly ε ε' e F) =
      MvPolynomial.C (∏ τ, ∏ σ, (((p.1 τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
        e τ σ) * detPoly ε ε' e fun τ ↦ ((p.2 τ : GL C ℂ) : Matrix C C ℂ) * F τ := by
    have h_det (τ : T) (σ : ℤˣ) := linearSubst_det_signBlockForm
      (Y := fun τ ↦ ((p.1 τ : GL R ℂ) : Matrix R R ℂ))
      (Z := fun τ ↦ (((p.2 τ : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ)) hg
      (fun τ i j hij ↦ by rw [h_inv, conjTranspose_apply, hh τ j i hij.symm, star_zero])
      (M := M) (fun τ a b d hab ↦ by simp only [← h_M, of_apply, hab, ↓reduceIte]) F τ σ
    simp only [h_inv, conjTranspose_conjTranspose] at h_det
    simp only [detPoly_def, map_prod, map_pow, h_det, mul_pow, Finset.prod_mul_distrib]
  rw [h_poly, ← smul_eq_C_mul, map_smul, smul_smul, ← detVector_def]
  congr 1
  simp only [← Finset.prod_mul_distrib, zpow_add₀ (h_ne _ _), zpow_natCast]
  exact Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun σ _ ↦ by ring

/-- **Invariance of determinant vectors.** Let no `y_τ ∈ U(ε)` mix its signs. If the exponents and
the weights satisfy `γ τ + e τ (ε r) = #{c : ε' c = -ε r}` for all `τ` and `r`, the family `y`
fixes every determinant vector with the exponents `e`. -/
theorem piPairWeil_detVector_eq_self (y : T → unitaryGroup ε)
    (hy : ∀ τ i j, ε i ≠ ε j → ((y τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (he : ∀ τ r, γ τ + e τ (ε r) = Fintype.card {c // ε' c = -ε r}) :
    piPairWeil ε ε' T γ γ' (y, 1) (detVector ε ε' e F) = detVector ε ε' e F := by
  rw [piPairWeil_detVector_of_signBlocks _ _ _ _ _ hy fun τ i j hij ↦ by
    simp [Matrix.one_apply_ne (fun h ↦ hij (congrArg ε' h))]]
  have h_det (τ : T) (σ : ℤˣ) : (((y τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
      (γ τ - Fintype.card {c // ε' c = -σ} + e τ σ) = 1 := by
    by_cases hσ : ∃ r, ε r = σ
    · obtain ⟨r, rfl⟩ := hσ
      rw [show γ τ - Fintype.card {c // ε' c = -ε r} + e τ (ε r) = 0 by linarith [he τ r],
        zpow_zero]
    · have : IsEmpty {r // ε r = σ} := ⟨fun r ↦ hσ ⟨r, r.property⟩⟩
      rw [det_isEmpty, _root_.one_zpow]
  simp [h_det, toSquareBlock_def, toBlock_one_self]

end TauCeti.Fock
