/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.ConstantSystem.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.MatrixAlgebra
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Compatibility of constant fundamental solutions with matrix operations

This file proves that the constant `q`-difference fundamental solution `constantFundamental` is
compatible with block-diagonal direct sums (`fromBlocksGL`), and constructs the elliptic comparison
factors measuring the defect from tensor-product (`kroneckerHom`) and dual (`inverseTranspose`)
functoriality, showing both act by elliptic character factors and descend to the function field
of `ℂˣ ⧸ Subgroup.zpowers q`.

## Main definitions

* `TauCeti.RiemannSurface.MeromorphicFunction.constantFundamentalTensorFactor`: the elliptic
  comparison factor `E_{C₁ ⊗ C₂}⁻¹ (E_{C₁} ⊗ E_{C₂})`.
* `TauCeti.RiemannSurface.MeromorphicFunction.constantFundamentalDualFactor`: the elliptic
  comparison factor `E_{(C⁻¹)ᵀ}⁻¹ (E_C⁻¹)ᵀ`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier 50 (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. 36
  (2003), §1.2.
-/

public noncomputable section

open Matrix

open Matrix.GeneralLinearGroup (semisimplePart unipotentPart)

open scoped Kronecker TensorProduct

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "ι" => algebraMap ℂ 𝓜

/-! ### Direct sum (`fromBlocksGL`) -/

section DirectSum

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
include hq

/-- Direct-sum compatibility for `semisimpleFundamental`. -/
theorem semisimpleFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    semisimpleFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) := by
  apply Units.ext
  rw [TauCeti.coe_fromBlocksGL, coe_semisimpleFundamental, coe_semisimpleFundamental,
    coe_semisimpleFundamental, TauCeti.coe_fromBlocksGL,
    Matrix.scalarOn_fromBlocks (Module.End.iSup_maxGenEigenspace_eq_top _)
      (Module.End.iSup_maxGenEigenspace_eq_top _)]

/-- Direct-sum compatibility for `unipotentFundamental`. -/
theorem unipotentFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    unipotentFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (unipotentFundamental q hq C₁, unipotentFundamental q hq C₂) := by
  -- `Φ R` is the block-diagonal algebra homomorphism `(A, B) ↦ diag(A, B)`; the finite `log` and
  -- `exp` commute with it, with the two projections, and hence act blockwise.
  let Φ (R : Type) [Field R] : Matrix n n R × Matrix m m R →ₐ[R] Matrix (n ⊕ m) (n ⊕ m) R :=
    (AlgHom.fst R _ _).fromBlocks (AlgHom.snd R _ _)
  apply Units.ext
  rw [TauCeti.coe_fromBlocksGL, coe_unipotentFundamental, coe_unipotentFundamental,
    coe_unipotentFundamental, GeneralLinearGroup.unipotentPart_fromBlocksGL,
    TauCeti.coe_fromBlocksGL]
  dsimp only
  obtain ⟨k₁, hk₁⟩ := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₁
  obtain ⟨k₂, hk₂⟩ := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₂
  obtain ⟨l₁, hl₁⟩ := isNilpotent_scalar_mul_map_log_unipotentPart (qLogFun q hq) C₁
  obtain ⟨l₂, hl₂⟩ := isNilpotent_scalar_mul_map_log_unipotentPart (qLogFun q hq) C₂
  set U₁ := (unipotentPart C₁ : Matrix n n ℂ)
  set U₂ := (unipotentPart C₂ : Matrix m m ℂ)
  set X₁ := Matrix.scalar n (qLogFun q hq) * (IsNilpotent.log U₁).map ι
  set X₂ := Matrix.scalar m (qLogFun q hq) * (IsNilpotent.log U₂).map ι
  have hU : IsNilpotent ((U₁, U₂) - 1) :=
    ⟨k₁ + k₂, Prod.ext (by simp [pow_add, hk₁]) (by simp [pow_add, hk₂])⟩
  have hX : IsNilpotent (X₁, X₂) :=
    ⟨l₁ + l₂, Prod.ext (by simp [pow_add, hl₁]) (by simp [pow_add, hl₂])⟩
  have hlog : (Matrix.scalar (n ⊕ m) (qLogFun q hq) *
      (IsNilpotent.log (Φ ℂ (U₁, U₂))).map ι) = Φ 𝓜 (X₁, X₂) := by
    rw [← IsNilpotent.map_log hU, show IsNilpotent.log (U₁, U₂) =
      (IsNilpotent.log U₁, IsNilpotent.log U₂) from Prod.ext
        (IsNilpotent.map_log hU (RingHom.fst _ _)) (IsNilpotent.map_log hU (RingHom.snd _ _))]
    ext (i | i) (j | j) <;> simp [Φ, X₁, X₂, Matrix.scalar_apply]
  rw [show Matrix.fromBlocks U₁ 0 0 U₂ = Φ ℂ (U₁, U₂) from
      (AlgHom.fromBlocks_apply (AlgHom.fst ℂ _ _) (AlgHom.snd ℂ _ _) (U₁, U₂)).symm,
    hlog,
    ← IsNilpotent.map_exp hX, show IsNilpotent.exp (X₁, X₂) =
      (IsNilpotent.exp X₁, IsNilpotent.exp X₂) from Prod.ext
        (IsNilpotent.map_exp hX (RingHom.fst _ _)) (IsNilpotent.map_exp hX (RingHom.snd _ _))]
  exact AlgHom.fromBlocks_apply _ _ _

/-- Direct-sum compatibility: `E_{C₁ ⊕ C₂} = E_{C₁} ⊕ E_{C₂}`. -/
theorem constantFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    constantFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (constantFundamental q hq C₁, constantFundamental q hq C₂) := by
  rw [constantFundamental_def, semisimpleFundamental_fromBlocksGL,
    unipotentFundamental_fromBlocksGL, ← map_mul, Prod.mk_mul_mk,
    ← constantFundamental_def, ← constantFundamental_def]

end DirectSum

/-! ### Tensor product (`kroneckerHom`) and elliptic comparison -/

section TensorProduct

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
include hq

omit hq in
/-- `A ↦ A ⊗ₖ 1`, as the algebra homomorphism `kroneckerAlgEquiv ∘ includeLeft`. -/
private abbrev kroneckerOneLeft (R : Type*) [CommRing R] :
    Matrix n n R →ₐ[R] Matrix (n × m) (n × m) R :=
  (kroneckerAlgEquiv n m R).toAlgHom.comp Algebra.TensorProduct.includeLeft

omit hq in
/-- `B ↦ 1 ⊗ₖ B`, as the algebra homomorphism `kroneckerAlgEquiv ∘ includeRight`. -/
private abbrev kroneckerOneRight (R : Type*) [CommRing R] :
    Matrix m m R →ₐ[R] Matrix (n × m) (n × m) R :=
  (kroneckerAlgEquiv n m R).toAlgHom.comp Algebra.TensorProduct.includeRight

omit hq in
private lemma kroneckerOneLeft_apply {R : Type*} [CommRing R] (A : Matrix n n R) :
    kroneckerOneLeft (m := m) R A = A ⊗ₖ 1 := by
  simp [kroneckerOneLeft]

omit hq in
private lemma kroneckerOneRight_apply {R : Type*} [CommRing R] (B : Matrix m m R) :
    kroneckerOneRight (n := n) R B = 1 ⊗ₖ B := by
  simp [kroneckerOneRight]

omit hq in
private lemma commute_kroneckerOneLeft_kroneckerOneRight {R : Type*} [CommRing R]
    (A : Matrix n n R) (B : Matrix m m R) :
    Commute (kroneckerOneLeft (m := m) R A) (kroneckerOneRight (n := n) R B) := by
  rw [Commute, SemiconjBy, kroneckerOneLeft_apply, kroneckerOneRight_apply,
    ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

omit hq in
private lemma log_kronecker_map (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    (IsNilpotent.log ((unipotentPart C₁ : Matrix n n ℂ) ⊗ₖ
        (unipotentPart C₂ : Matrix m m ℂ))).map ι =
      kroneckerOneLeft (m := m) 𝓜 ((IsNilpotent.log (unipotentPart C₁ : Matrix n n ℂ)).map ι) +
        kroneckerOneRight (n := n) 𝓜
          ((IsNilpotent.log (unipotentPart C₂ : Matrix m m ℂ)).map ι) := by
  have hmul : (unipotentPart C₁ : Matrix n n ℂ) ⊗ₖ (unipotentPart C₂ : Matrix m m ℂ) =
      kroneckerOneLeft (m := m) ℂ (unipotentPart C₁ : Matrix n n ℂ) *
        kroneckerOneRight (n := n) ℂ (unipotentPart C₂ : Matrix m m ℂ) := by
    rw [kroneckerOneLeft_apply, kroneckerOneRight_apply, ← mul_kronecker_mul, mul_one, one_mul]
  have hU₁ := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₁
  have hU₂ := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₂
  have hn1 : IsNilpotent
      (kroneckerOneLeft (m := m) ℂ (unipotentPart C₁ : Matrix n n ℂ) - 1) := by
    rw [← map_one (kroneckerOneLeft (m := m) ℂ), ← map_sub]
    exact hU₁.map _
  have hn2 : IsNilpotent
      (kroneckerOneRight (n := n) ℂ (unipotentPart C₂ : Matrix m m ℂ) - 1) := by
    rw [← map_one (kroneckerOneRight (n := n) ℂ), ← map_sub]
    exact hU₂.map _
  rw [hmul, IsNilpotent.log_mul_of_commute (commute_kroneckerOneLeft_kroneckerOneRight _ _) hn1 hn2,
    ← IsNilpotent.map_log hU₁ (kroneckerOneLeft (m := m) ℂ),
    ← IsNilpotent.map_log hU₂ (kroneckerOneRight (n := n) ℂ)]
  refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [kroneckerOneLeft_apply, kroneckerOneRight_apply, h1, h2]

/-- The unipotent factor of a tensor product equals the Kronecker product of the unipotent
factors. -/
theorem unipotentFundamental_kroneckerHom (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    unipotentFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) =
      Matrix.GeneralLinearGroup.kroneckerHom
        (unipotentFundamental q hq C₁, unipotentFundamental q hq C₂) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_kroneckerHom, coe_unipotentFundamental,
    coe_unipotentFundamental, coe_unipotentFundamental,
    GeneralLinearGroup.unipotentPart_kroneckerHom, Matrix.GeneralLinearGroup.coe_kroneckerHom,
    log_kronecker_map C₁ C₂, mul_add]
  set L₁ := (IsNilpotent.log (unipotentPart C₁ : Matrix n n ℂ)).map ι
  set L₂ := (IsNilpotent.log (unipotentPart C₂ : Matrix m m ℂ)).map ι
  set A₁ := Matrix.scalar (n × m) (qLogFun q hq) * kroneckerOneLeft (m := m) 𝓜 L₁ with hA₁
  set A₂ := Matrix.scalar (n × m) (qLogFun q hq) * kroneckerOneRight (n := n) 𝓜 L₂ with hA₂
  have hcomm_L : Commute A₁ A₂ := Commute.mul_left
    (Commute.mul_right (Commute.refl _) (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _))
    ((Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _).symm.mul_right
      (commute_kroneckerOneLeft_kroneckerOneRight L₁ L₂))
  have h1 : A₁ = kroneckerOneLeft (m := m) 𝓜 (Matrix.scalar n (qLogFun q hq) * L₁) := by
    refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
    simp [hA₁, kroneckerOneLeft_apply, Matrix.scalar_apply, mul_assoc]
  have h2 : A₂ = kroneckerOneRight (n := n) 𝓜 (Matrix.scalar m (qLogFun q hq) * L₂) := by
    refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
    simp [hA₂, kroneckerOneRight_apply, Matrix.scalar_apply, mul_left_comm]
  have hX₁ := isNilpotent_scalar_mul_map_log_unipotentPart (qLogFun q hq) C₁
  have hX₂ := isNilpotent_scalar_mul_map_log_unipotentPart (qLogFun q hq) C₂
  rw [IsNilpotent.exp_add_of_commute hcomm_L (by rw [h1]; exact hX₁.map _)
      (by rw [h2]; exact hX₂.map _), h1, h2, ← IsNilpotent.map_exp hX₁,
    ← IsNilpotent.map_exp hX₂, kroneckerOneLeft_apply, kroneckerOneRight_apply,
    ← mul_kronecker_mul, mul_one, one_mul]

/-- The elliptic comparison factor `E_{C₁ ⊗ C₂}⁻¹ (E_{C₁} ⊗ E_{C₂})`. -/
def constantFundamentalTensorFactor (C₁ : GL n ℂ) (C₂ : GL m ℂ) : GL (n × m) 𝓜 :=
  (constantFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)))⁻¹ *
    Matrix.GeneralLinearGroup.kroneckerHom
      (constantFundamental q hq C₁, constantFundamental q hq C₂)

/-- Tensor-product comparison for `constantFundamental`: `E_{C₁} ⊗ E_{C₂} = E_{C₁ ⊗ C₂} F`. -/
theorem kroneckerHom_constantFundamental (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    Matrix.GeneralLinearGroup.kroneckerHom
        (constantFundamental q hq C₁, constantFundamental q hq C₂) =
      constantFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) *
        constantFundamentalTensorFactor q hq C₁ C₂ := by
  simp [constantFundamentalTensorFactor]

/-- Cancellation of the unipotent parts in the tensor-product comparison factor. -/
theorem constantFundamentalTensorFactor_eq_semisimple (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    constantFundamentalTensorFactor q hq C₁ C₂ =
      (semisimpleFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)))⁻¹ *
        Matrix.GeneralLinearGroup.kroneckerHom
          (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) := by
  have hcomm_kron : Commute
      (semisimpleFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)))
      (unipotentFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂))) :=
    commute_semisimpleFundamental_unipotentFundamental q hq _
  rw [constantFundamentalTensorFactor, constantFundamental_def, hcomm_kron.eq, _root_.mul_inv_rev,
    constantFundamental_def, constantFundamental_def,
    show ((semisimpleFundamental q hq C₁ * unipotentFundamental q hq C₁,
        semisimpleFundamental q hq C₂ * unipotentFundamental q hq C₂) :
        GL n 𝓜 × GL m 𝓜) =
      (unipotentFundamental q hq C₁, unipotentFundamental q hq C₂) *
        (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) from
      Prod.ext (commute_semisimpleFundamental_unipotentFundamental q hq C₁).eq
        (commute_semisimpleFundamental_unipotentFundamental q hq C₂).eq,
    map_mul, ← unipotentFundamental_kroneckerHom q hq C₁ C₂]
  simp [mul_assoc]

/-- On a tensor product of generalized eigenvectors `(v, w)` with eigenvalues `(μ, ν)`,
`constantFundamentalTensorFactor` acts by the elliptic factor `e_μ e_ν / e_{μν}`. -/
theorem constantFundamentalTensorFactor_mulVec (C₁ : GL n ℂ) (C₂ : GL m ℂ)
    {μ ν : ℂ} (hμ : μ ≠ 0) (hν : ν ≠ 0) {v : n → ℂ} {w : m → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (C₁ : Matrix n n ℂ).mulVecLin μ)
    (hw : w ∈ Module.End.maxGenEigenspace (C₂ : Matrix m m ℂ).mulVecLin ν) :
    (constantFundamentalTensorFactor q hq C₁ C₂ : Matrix (n × m) (n × m) 𝓜) *ᵥ
        (fun p ↦ ι (v p.1 * w p.2)) =
      qCharEllipticFactorFun q hq (Units.mk0 μ hμ) (Units.mk0 ν hν) •
        (fun p ↦ ι (v p.1 * w p.2)) := by
  have h12 : (Matrix.GeneralLinearGroup.kroneckerHom
      (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) :
        Matrix (n × m) (n × m) 𝓜) *ᵥ (fun p ↦ ι (v p.1 * w p.2)) =
      (qCharFun q hq (Units.mk0 μ hμ) * qCharFun q hq (Units.mk0 ν hν)) •
        (fun p ↦ ι (v p.1 * w p.2)) := by
    rw [Matrix.GeneralLinearGroup.coe_kroneckerHom, coe_semisimpleFundamental,
      coe_semisimpleFundamental]
    have hkron := Matrix.kronecker_scalarOn_mulVec (Module.End.iSup_maxGenEigenspace_eq_top _)
      (Module.End.iSup_maxGenEigenspace_eq_top _)
      (fun α ↦ if h : α = 0 then 1 else qCharFun q hq (Units.mk0 α h))
      (fun α ↦ if h : α = 0 then 1 else qCharFun q hq (Units.mk0 α h)) hv hw
    rwa [dite_eq_right hμ, dite_eq_right hν] at hkron
  have hv_eig : (semisimplePart C₁ : Matrix n n ℂ) *ᵥ v = μ • v := by
    rwa [← GeneralLinearGroup.maxGenEigenspace_semisimplePart,
      (GeneralLinearGroup.isSemisimple_semisimplePart C₁).isFinitelySemisimple
        |>.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hv
  have hw_eig : (semisimplePart C₂ : Matrix m m ℂ) *ᵥ w = ν • w := by
    rwa [← GeneralLinearGroup.maxGenEigenspace_semisimplePart,
      (GeneralLinearGroup.isSemisimple_semisimplePart C₂).isFinitelySemisimple
        |>.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hw
  have h_inv_eig : (((semisimpleFundamental q hq
      (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)))⁻¹ : GL (n × m) 𝓜) :
        Matrix (n × m) (n × m) 𝓜) *ᵥ (fun p ↦ ι (v p.1 * w p.2)) =
      (qCharFun q hq (Units.mk0 μ hμ * Units.mk0 ν hν))⁻¹ •
        (fun p ↦ ι (v p.1 * w p.2)) := by
    rw [coe_inv_semisimpleFundamental, ← Matrix.scalarOn_semisimplePart,
      GeneralLinearGroup.semisimplePart_kroneckerHom, Matrix.GeneralLinearGroup.coe_kroneckerHom]
    have hkron := Matrix.scalarOn_kronecker_mulVec
      (A := (semisimplePart C₁ : Matrix n n ℂ)) (B := (semisimplePart C₂ : Matrix m m ℂ))
      (Module.End.iSup_maxGenEigenspace_eq_top _)
      (fun α ↦ if h : α = 0 then 1 else (qCharFun q hq (Units.mk0 α h))⁻¹) hv_eig hw_eig
    have hmn : μ * ν ≠ 0 := mul_ne_zero hμ hν
    rwa [dite_eq_right hmn,
      show Units.mk0 (μ * ν) hmn = Units.mk0 μ hμ * Units.mk0 ν hν by ext; simp] at hkron
  rw [constantFundamentalTensorFactor_eq_semisimple, Units.val_mul, ← Matrix.mulVec_mulVec, h12,
    Matrix.mulVec_smul, h_inv_eig, smul_smul, ← div_eq_mul_inv, ← qCharEllipticFactorFun_def]

/-- The tensor comparison factor is invariant under `rescale q`. -/
theorem map_rescale_constantFundamentalTensorFactor (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (constantFundamentalTensorFactor q hq C₁ C₂) =
      constantFundamentalTensorFactor q hq C₁ C₂ := by
  rw [constantFundamentalTensorFactor, map_mul, map_inv, map_rescale_constantFundamental,
    Matrix.GeneralLinearGroup.map_kroneckerHom (rescale q).toRingHom,
    map_rescale_constantFundamental, map_rescale_constantFundamental, ← Prod.mk_mul_mk,
    Matrix.GeneralLinearGroup.kroneckerHom.map_mul, ← Matrix.GeneralLinearGroup.map_kroneckerHom,
    _root_.mul_inv_rev, mul_assoc, ← mul_assoc _ (Matrix.GeneralLinearGroup.map ι _),
    inv_mul_cancel, one_mul]

omit hq in
/-- The tensor comparison factor has entries in the function field of `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem constantFundamentalTensorFactor_mem_range_map_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    constantFundamentalTensorFactor q Fact.out C₁ C₂ ∈
      (Matrix.GeneralLinearGroup.map (n := n × m) (comapQuotientZPowers q).toRingHom).range :=
  (mem_range_map_comapQuotientZPowers_iff q _).2
    (map_rescale_constantFundamentalTensorFactor q Fact.out C₁ C₂)

end TensorProduct

/-! ### Dual (`inverseTranspose`) and elliptic comparison -/

section Dual

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {n : Type*} [Fintype n] [DecidableEq n]
include hq

/-- Compatibility of `unipotentFundamental` with `inverseTranspose`. -/
theorem unipotentFundamental_inverseTranspose (C : GL n ℂ) :
    unipotentFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C) =
      Matrix.GeneralLinearGroup.inverseTranspose (unipotentFundamental q hq C) := by
  apply Units.ext
  rw [coe_unipotentFundamental, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    GeneralLinearGroup.unipotentPart_inverseTranspose,
    Matrix.GeneralLinearGroup.coe_inverseTranspose]
  have hlog : (IsNilpotent.log (((unipotentPart C)⁻¹ : GL n ℂ) : Matrix n n ℂ)ᵀ).map ι =
      -(((IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι)ᵀ) := by
    rw [Matrix.log_transpose]
    have hlog_inv : IsNilpotent.log (((unipotentPart C)⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        -IsNilpotent.log (unipotentPart C : Matrix n n ℂ) := by
      simpa [_root_.zpow_neg_one, neg_one_zsmul] using
        Units.log_zpow (unipotentPart C) (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)
          (-1)
    rw [hlog_inv]; refine Matrix.ext fun i j ↦ ?_; simp
  have harg : Matrix.scalar n (qLogFun q hq) *
      -(((IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι)ᵀ) =
      (-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι))ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.map_apply]
    exact mul_neg _ _
  obtain ⟨k, hk_neg⟩ := (isNilpotent_scalar_mul_map_log_unipotentPart (qLogFun q hq) C).neg
  have hk_negT : ((-(Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι))ᵀ) ^ k = 0 := by
    rw [← Matrix.transpose_pow, hk_neg, Matrix.transpose_zero]
  have hpow_negT (x : ℕ) : ((-(Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι))ᵀ) ^ x =
      ((-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι)) ^ x)ᵀ :=
    (Matrix.transpose_pow _ x).symm
  rw [hlog, harg, IsNilpotent.exp_eq_sum hk_negT, coe_inv_unipotentFundamental,
    IsNilpotent.exp_eq_sum hk_neg]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, hpow_negT]

/-- The dual comparison factor `E_{(C⁻¹)ᵀ}⁻¹ (E_C⁻¹)ᵀ`. -/
def constantFundamentalDualFactor (C : GL n ℂ) : GL n 𝓜 :=
  (constantFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C))⁻¹ *
    Matrix.GeneralLinearGroup.inverseTranspose (constantFundamental q hq C)

/-- Dual comparison for `constantFundamental`: `(E_C⁻¹)ᵀ = E_{(C⁻¹)ᵀ} F`. -/
theorem inverseTranspose_constantFundamental (C : GL n ℂ) :
    Matrix.GeneralLinearGroup.inverseTranspose (constantFundamental q hq C) =
      constantFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C) *
        constantFundamentalDualFactor q hq C := by
  simp [constantFundamentalDualFactor]

/-- Cancellation of the unipotent parts in the dual comparison factor. -/
theorem constantFundamentalDualFactor_eq_semisimple (C : GL n ℂ) :
    constantFundamentalDualFactor q hq C =
      (semisimpleFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C))⁻¹ *
        Matrix.GeneralLinearGroup.inverseTranspose (semisimpleFundamental q hq C) := by
  have hcomm_invT : Commute
      (semisimpleFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C))
      (unipotentFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C)) :=
    commute_semisimpleFundamental_unipotentFundamental q hq _
  rw [constantFundamentalDualFactor, constantFundamental_def, hcomm_invT.eq, _root_.mul_inv_rev,
    constantFundamental_def, (commute_semisimpleFundamental_unipotentFundamental q hq C).eq,
    map_mul, ← unipotentFundamental_inverseTranspose q hq C]
  simp [mul_assoc]

/-- On a generalized `μ`-eigenspace of `(C⁻¹)ᵀ` (`μ ≠ 0`), `constantFundamentalDualFactor` acts as
`(e_μ e_{μ⁻¹})⁻¹ = (qCharEllipticFactorFun q hq μ μ⁻¹)⁻¹`. -/
theorem constantFundamentalDualFactor_mulVec (C : GL n ℂ) {μ : ℂ} (hμ : μ ≠ 0) {v : n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace
      ((Matrix.GeneralLinearGroup.inverseTranspose C : GL n ℂ) : Matrix n n ℂ).mulVecLin μ) :
    (constantFundamentalDualFactor q hq C : Matrix n n 𝓜) *ᵥ (ι ∘ v) =
      (qCharEllipticFactorFun q hq (Units.mk0 μ hμ) (Units.mk0 μ hμ)⁻¹)⁻¹ • (ι ∘ v) := by
  rw [constantFundamentalDualFactor_eq_semisimple, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, coe_inv_semisimpleFundamental,
    coe_inv_semisimpleFundamental]
  have hT_top := Module.End.iSup_maxGenEigenspace_eq_top
    ((Matrix.GeneralLinearGroup.inverseTranspose C : GL n ℂ) : Matrix n n ℂ).mulVecLin
  have hC_top := Module.End.iSup_maxGenEigenspace_eq_top (C : Matrix n n ℂ).mulVecLin
  have hCT_top : ⨆ ν, Module.End.maxGenEigenspace (C : Matrix n n ℂ)ᵀ.mulVecLin ν = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top _
  set φInv : ℂ → 𝓜 := fun ν ↦ if h : ν = 0 then 1 else (qCharFun q hq (Units.mk0 ν h))⁻¹
    with hφInv
  have hT : ((C : Matrix n n ℂ).scalarOn φInv)ᵀ = (C : Matrix n n ℂ)ᵀ.scalarOn φInv :=
    Matrix.scalarOn_transpose hC_top hCT_top φInv
  have hCT_eq : (C : Matrix n n ℂ)ᵀ =
      (((Matrix.GeneralLinearGroup.inverseTranspose C)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  have hinvT : (C : Matrix n n ℂ)ᵀ.scalarOn φInv =
      ((Matrix.GeneralLinearGroup.inverseTranspose C : GL n ℂ) : Matrix n n ℂ).scalarOn
        (fun ν ↦ φInv ν⁻¹) := by
    rw [hCT_eq]
    exact Matrix.scalarOn_inv (Matrix.GeneralLinearGroup.inverseTranspose C) hT_top φInv
  have hμ_inv : Units.mk0 μ⁻¹ (inv_ne_zero hμ) = (Units.mk0 μ hμ)⁻¹ := by ext; simp
  rw [hT, hinvT, ← Matrix.scalarOn_mul hT_top,
    Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace hT_top _ hv, Pi.mul_apply]
  rw [hφInv]
  beta_reduce
  rw [dite_eq_right hμ, dite_eq_right (inv_ne_zero hμ), hμ_inv, ← _root_.mul_inv,
    qCharFun_mul_inv_eq]

/-- The dual comparison factor is invariant under `rescale q`. -/
theorem map_rescale_constantFundamentalDualFactor (C : GL n ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (constantFundamentalDualFactor q hq C) =
      constantFundamentalDualFactor q hq C := by
  -- `Matrix.GeneralLinearGroup.map_inverseTranspose` is stated through `Units.map`, which is
  -- `Matrix.GeneralLinearGroup.map` by definition.
  have hmap (f : 𝓜 →+* 𝓜) (g : GL n 𝓜) :
      Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.inverseTranspose g) =
        Matrix.GeneralLinearGroup.inverseTranspose (Matrix.GeneralLinearGroup.map f g) :=
    Matrix.GeneralLinearGroup.map_inverseTranspose f g
  have hmapι (g : GL n ℂ) :
      Matrix.GeneralLinearGroup.map ι (Matrix.GeneralLinearGroup.inverseTranspose g) =
        Matrix.GeneralLinearGroup.inverseTranspose (Matrix.GeneralLinearGroup.map ι g) :=
    Matrix.GeneralLinearGroup.map_inverseTranspose ι g
  rw [constantFundamentalDualFactor, map_mul, map_inv, map_rescale_constantFundamental,
    hmap, map_rescale_constantFundamental, map_mul, ← hmapι, _root_.mul_inv_rev, mul_assoc,
    ← mul_assoc _ (Matrix.GeneralLinearGroup.map ι _), inv_mul_cancel, one_mul]

omit hq in
/-- The dual comparison factor has entries in the function field of `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem constantFundamentalDualFactor_mem_range_map_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) :
    constantFundamentalDualFactor q Fact.out C ∈
      (Matrix.GeneralLinearGroup.map (n := n) (comapQuotientZPowers q).toRingHom).range :=
  (mem_range_map_comapQuotientZPowers_iff q _).2
    (map_rescale_constantFundamentalDualFactor q Fact.out C)

end Dual

end TauCeti.RiemannSurface.MeromorphicFunction
