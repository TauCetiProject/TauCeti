/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker

/-!
# Commuting unitary actions on matrix Fock space

For signs `ε` on rows and `ε'` on columns, the action `x ↦ h x g⁻¹` preserves the
Hermitian form with signs `ε r * ε' c`. Pulling back the Weil representation along this
homomorphism gives commuting actions on matrix Fock space. Multiplying by arbitrary integral
powers of the two determinants preserves the bounded positive definite sesquilinear form.
We prove joint continuity, the Heisenberg intertwining law, and an operator bound in terms of
the two unitary matrices, with exponent the number of entries. When the right factor of a
Kronecker product does not mix its signs, the determinant of the negative block of the product
is a product of powers of the determinants of the sign blocks of the two factors
(`TauCeti.Fock.det_negBlock_kronecker_of_signBlocks`); this computes the multiplier of the pair.
The same formula holds when instead the left factor does not mix its signs, and the right factor
is arbitrary (`TauCeti.Fock.det_negBlock_kronecker_of_signBlocks_left`).

These are the continuous group actions underlying the oscillator representation; no
infinitesimal action or assertion about harmonic vectors is made here.

## References

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–48.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.

## Attribution

`TauCeti.Fock.det_negBlock_kronecker_of_signBlocks_left` generalises a step of
`New.Rows.principalMinor_pairHomInf_neg`, where the left factor is `1`, in
`src/Lib/SiegelWeil/Reproduction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open Matrix Complex
open scoped Kronecker ComplexConjugate

namespace TauCeti.Fock

variable {R C : Type*}
variable (ε : R → ℤˣ) (ε' : C → ℤˣ)

variable [DecidableEq R] [DecidableEq C]

/-- The matrix-entry Gram matrix is the Kronecker product of the two signed Gram matrices. -/
theorem signMatrix_pairSigns :
    signMatrix (pairSigns ε ε') = signMatrix ε ⊗ₖ signMatrix ε' := by
  simp only [signMatrix_eq_diagonal, diagonal_pairSigns]

variable [Fintype R] [Fintype C]

/-- The action of a unitary pair on matrix entries: `x ↦ h x g⁻¹`. -/
def pairHom : unitaryGroup ε × unitaryGroup ε' →* unitaryGroup (pairSigns ε ε') :=
  (MulEquiv.subgroupCongr (congrArg Matrix.unitaryGroupOf (by
    rw [signMatrix_pairSigns, signMatrix_eq_diagonal ε', diagonal_transpose]))).toMonoidHom.comp
    ((Matrix.unitaryGroupOf.dualPairHom (T := signMatrix ε)
      (signMatrix_mul_signMatrix (ε := ε'))).comp
      (MulEquiv.prodComm (M := unitaryGroup ε) (N := unitaryGroup ε')).toMonoidHom)

@[simp]
theorem pairHom_val (p : unitaryGroup ε × unitaryGroup ε') :
    ((pairHom ε ε' p : GL (R × C) ℂ) : Matrix (R × C) (R × C) ℂ) =
      ((p.1 : GL R ℂ) : Matrix R R ℂ) ⊗ₖ ((p.2⁻¹ : GL C ℂ) : Matrix C C ℂ)ᵀ := by
  simp [pairHom]

/-- Entry formula for the action of a unitary pair. -/
@[simp]
theorem pairHom_apply (p : unitaryGroup ε × unitaryGroup ε') (i j : R × C) :
    ((pairHom ε ε' p : GL (R × C) ℂ) : Matrix (R × C) (R × C) ℂ) i j =
      ((p.1 : GL R ℂ) : Matrix R R ℂ) i.1 j.1 *
        ((p.2⁻¹ : GL C ℂ) : Matrix C C ℂ) j.2 i.2 := by
  rw [pairHom_val, kroneckerMap_apply, transpose_apply]

/-- The entry action is left multiplication and inverse right multiplication on matrices. -/
theorem pairHom_smul (p : unitaryGroup ε × unitaryGroup ε') (x : Matrix R C ℂ) :
    pairHom ε ε' p • (fun i : R × C ↦ x i.1 i.2) =
      fun i : R × C ↦ (((p.1 : GL R ℂ) : Matrix R R ℂ) * x *
        ((p.2⁻¹ : GL C ℂ) : Matrix C C ℂ)) i.1 i.2 := by
  ext i
  simp only [smul_def, pairHom_val, mulVec, dotProduct, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, transpose_apply]
  rw [Finset.sum_comm]
  congr 1
  ext c
  congr 1
  ext r
  ring

/-- The homomorphism on matrix entries is continuous. -/
theorem continuous_pairHom : Continuous (pairHom ε ε') := by
  apply (Matrix.unitaryGroupOf.isClosedEmbedding_val
    (isUnit_signMatrix (ε := pairSigns ε ε'))).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, pairHom_val]
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [kroneckerMap_apply, transpose_apply]
    exact (((Units.continuous_val.comp continuous_subtypeVal).comp
      continuous_fst).matrix_elem _ _).mul
      (((Units.continuous_coe_inv.comp continuous_subtypeVal).comp continuous_snd).matrix_elem _ _)

/-- If `B` does not mix the signs of `ε'`, the negative block of `A ⊗ₖ B` for the signs
`(r, c) ↦ ε r * ε' c` has determinant
`∏_σ det(A|_{-σ})^{#{c : ε' c = σ}} * det(B|_σ)^{#{r : ε r = -σ}}`, where `M|_σ` is the block of
sign `σ`. -/
theorem det_negBlock_kronecker_of_signBlocks (A : Matrix R R ℂ) (B : Matrix C C ℂ)
    (hB : ∀ i j, ε' i ≠ ε' j → B i j = 0) :
    (negBlock (pairSigns ε ε') (A ⊗ₖ B)).det = ∏ σ : ℤˣ,
      (A.toSquareBlock ε (-σ)).det ^ Fintype.card {c // ε' c = σ} *
        (B.toSquareBlock ε' σ).det ^ Fintype.card {r // ε r = -σ} := by
  -- Group the negative coordinates `(r, c)` by the sign `σ = ε' c` of their column.
  let e : (Σ σ : ℤˣ, {r // ε r = -σ} × {c // ε' c = σ}) ≃
      {p : R × C // pairSigns ε ε' p = -1} :=
    { toFun q := ⟨(q.2.1, q.2.2), by
        rw [pairSigns_apply, q.2.1.property, q.2.2.property, neg_mul, Int.units_mul_self]⟩
      invFun := fun ⟨(r, c), hp⟩ ↦ ⟨ε' c, ⟨r, by
          rw [pairSigns_apply] at hp
          calc ε r = ε r * ε' c * ε' c := by rw [mul_assoc, Int.units_mul_self, mul_one]
            _ = -ε' c := by rw [hp, neg_one_mul]⟩, ⟨c, rfl⟩⟩
      -- both maps only regroup the same components
      left_inv := by
        rintro ⟨σ, ⟨r, hr⟩, ⟨c, rfl⟩⟩
        rfl
      right_inv := fun ⟨(r, c), hp⟩ ↦ rfl }
  have h_block : (negBlock (pairSigns ε ε') (A ⊗ₖ B)).submatrix e e =
      blockDiagonal' fun σ ↦ A.toSquareBlock ε (-σ) ⊗ₖ B.toSquareBlock ε' σ := by
    ext ⟨σ, r, c⟩ ⟨σ', r', c'⟩
    by_cases h : σ = σ'
    · subst h
      simp [e, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      simp [e, hB c c' (by rw [c.property, c'.property]; exact h)]
  rw [← det_submatrix_equiv_self e, h_block, det_blockDiagonal']
  simp [det_kronecker]

/-- If `A` does not mix the signs of `ε`, the negative block of `A ⊗ₖ B` for the signs
`(r, c) ↦ ε r * ε' c` has determinant
`∏_σ det(A|_σ)^{#{c : ε' c = -σ}} * det(B|_σ)^{#{r : ε r = -σ}}`, where `M|_σ` is the block of
sign `σ`. Unlike in `TauCeti.Fock.det_negBlock_kronecker_of_signBlocks`, `B` may mix the signs of
`ε'`. -/
theorem det_negBlock_kronecker_of_signBlocks_left (A : Matrix R R ℂ) (B : Matrix C C ℂ)
    (hA : ∀ i j, ε i ≠ ε j → A i j = 0) :
    (negBlock (pairSigns ε ε') (A ⊗ₖ B)).det = ∏ σ : ℤˣ,
      (A.toSquareBlock ε σ).det ^ Fintype.card {c // ε' c = -σ} *
        (B.toSquareBlock ε' σ).det ^ Fintype.card {r // ε r = -σ} := by
  -- Exchange the two factors.
  have h_swap : pairSigns ε ε' ∘ (Equiv.prodComm R C).symm = pairSigns ε' ε := by
    ext ⟨c, r⟩
    simp [mul_comm]
  have h_mat : (A ⊗ₖ B).submatrix (Equiv.prodComm R C).symm (Equiv.prodComm R C).symm =
      B ⊗ₖ A := by
    ext ⟨c, r⟩ ⟨c', r'⟩
    simp [kroneckerMap_apply, mul_comm]
  rw [← det_negBlock_submatrix (Equiv.prodComm R C), h_swap, h_mat,
    det_negBlock_kronecker_of_signBlocks ε' ε B A hA, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, mul_comm]
  congr 1
  exact Fintype.prod_equiv (Equiv.neg ℤˣ) _ _ fun σ ↦ by simp

/-- The two determinant characters, with integral weights, as one unit-valued character. -/
def pairCharacter (γ γ' : ℤ) : unitaryGroup ε × unitaryGroup ε' →* ℂˣ where
  toFun p := (p.1 : GL R ℂ).det ^ γ * (p.2 : GL C ℂ).det ^ γ'
  map_one' := by simp
  map_mul' p q := by simp [mul_zpow, mul_left_comm, mul_assoc]

-- Not `@[simp]`, so that the simplifier can still apply `norm_pairCharacter`.
/-- The determinant character evaluates to `det h ^ γ * det g ^ γ'`. -/
theorem pairCharacter_apply (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε') :
    pairCharacter ε ε' γ γ' p = (p.1 : GL R ℂ).det ^ γ * (p.2 : GL C ℂ).det ^ γ' := (rfl)

/-- The determinant character has modulus one, for every pair of integer weights. -/
@[simp]
theorem norm_pairCharacter (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε') :
    ‖(pairCharacter ε ε' γ γ' p : ℂ)‖ = 1 := by
  have hr := Matrix.norm_det_eq_one_of_mem_unitaryGroupOf (isUnit_signMatrix (ε := ε))
    p.1.property
  have hc := Matrix.norm_det_eq_one_of_mem_unitaryGroupOf (isUnit_signMatrix (ε := ε'))
    p.2.property
  simp only [pairCharacter_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul,
    norm_zpow, GeneralLinearGroup.val_det_apply, hr, hc, _root_.one_zpow, mul_one]

/-- The scalar determinant character is continuous. -/
theorem continuous_pairCharacter (γ γ' : ℤ) :
    Continuous fun p ↦ (pairCharacter ε ε' γ γ' p : ℂ) := by
  have hr : Continuous fun p : unitaryGroup ε × unitaryGroup ε' ↦
      (((p.1 : GL R ℂ).det : ℂˣ) : ℂ) ^ γ := by
    apply Continuous.zpow₀
    · exact ((Units.continuous_val.comp continuous_subtypeVal).comp continuous_fst).matrix_det
    · intro p
      exact Or.inl (Units.ne_zero ((p.1 : GL R ℂ).det))
  have hc : Continuous fun p : unitaryGroup ε × unitaryGroup ε' ↦
      (((p.2 : GL C ℂ).det : ℂˣ) : ℂ) ^ γ' := by
    apply Continuous.zpow₀
    · exact ((Units.continuous_val.comp continuous_subtypeVal).comp continuous_snd).matrix_det
    · intro p
      exact Or.inl (Units.ne_zero ((p.2 : GL C ℂ).det))
  apply (hr.mul hc).congr
  intro p
  simp [pairCharacter_apply]

/-- Determinant-twisted Weil action of a pair of unitary groups on matrix Fock space. -/
def pairWeil (γ γ' : ℤ) : unitaryGroup ε × unitaryGroup ε' →*
    FockSpace (pairSigns ε ε') →L[ℂ] FockSpace (pairSigns ε ε') where
  toFun p := (pairCharacter ε ε' γ γ' p : ℂ) • weilRep _ (pairHom ε ε' p)
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (pairCharacter ε ε' γ γ' q : ℂ)]

/-- Unfold the determinant twist without unfolding the underlying Weil representation. -/
theorem pairWeil_def (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε') :
    pairWeil ε ε' γ γ' p =
      (pairCharacter ε ε' γ γ' p : ℂ) • weilRep _ (pairHom ε ε' p) := (rfl)

-- Not `@[simp]`, so that the simplifier can still apply `innerSL_pairWeil`.
/-- The twisted action on a vector is the determinant character times the Weil action of
`h x g⁻¹`. -/
theorem pairWeil_apply (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε')
    (v : FockSpace (pairSigns ε ε')) :
    pairWeil ε ε' γ γ' p v =
      (pairCharacter ε ε' γ γ' p : ℂ) • (weilRep _ (pairHom ε ε' p) v) := (rfl)

/-- Determinant twists preserve the bounded positive definite form of the Fock model. -/
@[simp]
theorem innerSL_pairWeil (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε')
    (v w : FockSpace (pairSigns ε ε')) :
    ReproducingModel.innerSL (pairWeil ε ε' γ γ' p v) (pairWeil ε ε' γ γ' p w) =
      ReproducingModel.innerSL v w := by
  have hχ : (pairCharacter ε ε' γ γ' p : ℂ) * conj (pairCharacter ε ε' γ γ' p : ℂ) = 1 := by
    rw [Complex.mul_conj', norm_pairCharacter, Complex.ofReal_one, one_pow]
  simp only [pairWeil_apply, map_smulₛₗ, smul_apply, RingHom.id_apply, smul_eq_mul]
  rw [← mul_assoc, hχ, one_mul]
  exact ReproducingModel.innerSL_weilRep (multiplier _) (pairHom ε ε' p) v w cocycle_multiplier

/-- The determinant-twisted action is jointly continuous. -/
theorem continuous_pairWeil (γ γ' : ℤ) :
    Continuous fun p : (unitaryGroup ε × unitaryGroup ε') × FockSpace (pairSigns ε ε') ↦
      pairWeil ε ε' γ γ' p.1 p.2 := by
  exact (((continuous_pairCharacter ε ε' γ γ').comp continuous_fst).smul
    ((continuous_weilRep (ε := pairSigns ε ε')).comp
      (((continuous_pairHom ε ε').comp continuous_fst).prodMk continuous_snd)))

/-- The pair action carries a Heisenberg translation to the translation of `h x g⁻¹`. -/
theorem pairWeil_heisenbergRep (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε')
    (x : R × C → ℂ) (v : FockSpace (pairSigns ε ε')) :
    pairWeil ε ε' γ γ' p (ReproducingModel.heisenbergRep x v) =
      ReproducingModel.heisenbergRep (pairHom ε ε' p • x) (pairWeil ε ε' γ γ' p v) := by
  simp only [pairWeil_apply, ReproducingModel.weilRep_heisenbergRep, map_smul]

/-- The two determinant-twisted unitary actions commute. -/
theorem pairWeil_commute (γ γ' : ℤ) (h : unitaryGroup ε) (g : unitaryGroup ε') :
    Commute (pairWeil ε ε' γ γ' (h, 1)) (pairWeil ε ε' γ γ' (1, g)) :=
  (Commute.prod (Commute.one_right h) (Commute.one_left g)).map _

open scoped Matrix.Norms.L2Operator in
/-- The action on matrix entries has norm bounded by the product of the two group norms. -/
theorem norm_pairHom_le (p : unitaryGroup ε × unitaryGroup ε') :
    ‖((pairHom ε ε' p : GL (R × C) ℂ) : Matrix (R × C) (R × C) ℂ)‖ ≤
      ‖((p.1 : GL R ℂ) : Matrix R R ℂ)‖ * ‖((p.2 : GL C ℂ) : Matrix C C ℂ)‖ := by
  rw [pairHom_val]
  refine (Matrix.l2_opNorm_kronecker_le _ _).trans_eq ?_
  rw [Matrix.l2_opNorm_transpose,
    Matrix.norm_val_inv_of_mem_unitaryGroupOf signMatrix_mem_unitary p.2.property]

open scoped Matrix.Norms.L2Operator in
/-- Polynomial growth of the pair action, independently of the determinant weights. -/
theorem norm_pairWeil_le (γ γ' : ℤ) (p : unitaryGroup ε × unitaryGroup ε') :
    ‖pairWeil ε ε' γ γ' p‖ ≤
      ‖(ReproducingModel.vacuum : FockSpace (pairSigns ε ε'))‖ *
        (‖((p.1 : GL R ℂ) : Matrix R R ℂ)‖ *
          ‖((p.2 : GL C ℂ) : Matrix C C ℂ)‖) ^ Fintype.card (R × C) := by
  rw [pairWeil_def, norm_smul, norm_pairCharacter, one_mul]
  exact (norm_weilRep_le _).trans (by gcongr; exact norm_pairHom_le ε ε' p)

open scoped Matrix.Norms.L2Operator in
/-- Polynomial growth for the action of the row group alone. -/
theorem norm_pairWeil_left_le (γ γ' : ℤ) (h : unitaryGroup ε) :
    ‖pairWeil ε ε' γ γ' (h, 1)‖ ≤
      ‖(ReproducingModel.vacuum : FockSpace (pairSigns ε ε'))‖ *
        ‖((h : GL R ℂ) : Matrix R R ℂ)‖ ^ Fintype.card (R × C) := by
  refine (norm_pairWeil_le ε ε' γ γ' (h, 1)).trans ?_
  simp only [Units.val_one, OneMemClass.coe_one]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le

open scoped Matrix.Norms.L2Operator in
/-- Polynomial growth for the action of the column group alone. -/
theorem norm_pairWeil_right_le (γ γ' : ℤ) (g : unitaryGroup ε') :
    ‖pairWeil ε ε' γ γ' (1, g)‖ ≤
      ‖(ReproducingModel.vacuum : FockSpace (pairSigns ε ε'))‖ *
        ‖((g : GL C ℂ) : Matrix C C ℂ)‖ ^ Fintype.card (R × C) := by
  refine (norm_pairWeil_le ε ε' γ γ' (1, g)).trans ?_
  simp only [Units.val_one, OneMemClass.coe_one]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) Matrix.l2_opNorm_one_le

end TauCeti.Fock
