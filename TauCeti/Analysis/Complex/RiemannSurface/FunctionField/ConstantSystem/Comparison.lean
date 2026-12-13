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
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Nilpotent.Functions
import TauCeti.RingTheory.Nilpotent.Pi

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
  let Φ (R : Type) [Field R] : Matrix n n R × Matrix m m R →ₐ[R] Matrix (n ⊕ m) (n ⊕ m) R :=
    (AlgHom.fst R _ _).fromBlocks (AlgHom.snd R _ _)
  set U₁ := (unipotentPart C₁ : Matrix n n ℂ) with hU₁
  set U₂ := (unipotentPart C₂ : Matrix m m ℂ) with hU₂
  set X₁ := qLogFun q hq • (IsNilpotent.log U₁).map ι with hX₁
  set X₂ := qLogFun q hq • (IsNilpotent.log U₂).map ι with hX₂
  have hU : IsNilpotent ((U₁, U₂) - 1) := Prod.isNilpotent_iff.mpr
    ⟨GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₁,
      GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₂⟩
  have hX : IsNilpotent (X₁, X₂) := Prod.isNilpotent_iff.mpr
    ⟨(GeneralLinearGroup.isNilpotent_map_log_unipotentPart C₁ ι).smul (qLogFun q hq),
      (GeneralLinearGroup.isNilpotent_map_log_unipotentPart C₂ ι).smul (qLogFun q hq)⟩
  have hlog : IsNilpotent.log (U₁, U₂) = (IsNilpotent.log U₁, IsNilpotent.log U₂) :=
    Prod.ext (IsNilpotent.map_log hU (RingHom.fst _ _)) (IsNilpotent.map_log hU (RingHom.snd _ _))
  have hexp : IsNilpotent.exp (X₁, X₂) = (IsNilpotent.exp X₁, IsNilpotent.exp X₂) :=
    Prod.ext (IsNilpotent.map_exp hX (RingHom.fst _ _)) (IsNilpotent.map_exp hX (RingHom.snd _ _))
  have hlogΦ : IsNilpotent.log (fromBlocks U₁ 0 0 U₂) =
      fromBlocks (IsNilpotent.log U₁) 0 0 (IsNilpotent.log U₂) := by
    simpa only [Φ, AlgHom.fromBlocks_apply, AlgHom.fst_apply, AlgHom.snd_apply, hlog] using
      (IsNilpotent.map_log hU (Φ ℂ)).symm
  have hexpΦ : IsNilpotent.exp (fromBlocks X₁ 0 0 X₂) =
      fromBlocks (IsNilpotent.exp X₁) 0 0 (IsNilpotent.exp X₂) := by
    simpa only [Φ, AlgHom.fromBlocks_apply, AlgHom.fst_apply, AlgHom.snd_apply, hexp] using
      (IsNilpotent.map_exp hX (Φ 𝓜)).symm
  apply Units.ext
  rw [TauCeti.coe_fromBlocksGL, coe_unipotentFundamental, coe_unipotentFundamental,
    coe_unipotentFundamental, GeneralLinearGroup.unipotentPart_fromBlocksGL,
    TauCeti.coe_fromBlocksGL]
  simp only [← hU₁, ← hU₂, hlogΦ, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.fromBlocks_smul, ← hX₁, ← hX₂]
  have hzeros : fromBlocks X₁ (qLogFun q hq • (0 : Matrix n m 𝓜))
      (qLogFun q hq • (0 : Matrix m n 𝓜)) X₂ = fromBlocks X₁ 0 0 X₂ := by
    ext (i | i) (j | j) <;> simp
  rw [hzeros, hexpΦ]

/-- Direct-sum compatibility: `E_{C₁ ⊕ C₂} = E_{C₁} ⊕ E_{C₂}`. -/
theorem constantFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    constantFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (constantFundamental q hq C₁, constantFundamental q hq C₂) := by
  rw [constantFundamental_def, semisimpleFundamental_fromBlocksGL,
    unipotentFundamental_fromBlocksGL, ← map_mul, Prod.mk_mul_mk,
    ← constantFundamental_def, ← constantFundamental_def]

/-- A rectangular intertwiner of constant systems intertwines their fundamental solutions. -/
theorem mul_constantFundamental_of_mul_eq {C : GL n ℂ} {D : GL m ℂ} {P : Matrix m n ℂ}
    (hP : P * (C : Matrix n n ℂ) = (D : Matrix m m ℂ) * P) :
    P.map ι * (constantFundamental q hq C : Matrix n n 𝓜) =
      (constantFundamental q hq D : Matrix m m 𝓜) * P.map ι := by
  let S := Matrix.upperBlockGL P
  let B := TauCeti.fromBlocksGL (D, C)
  have hc : Commute S B := by
    apply Units.ext
    simp [S, B, Units.val_mul, Matrix.coe_upperBlockGL, TauCeti.coe_fromBlocksGL,
      Matrix.fromBlocks_multiply, hP]
  have hconj : S * B * S⁻¹ = B := by rw [hc.eq, mul_inv_cancel_right]
  have h := constantFundamental_conj q hq S B
  rw [hconj] at h
  dsimp only [B] at h
  rw [constantFundamental_fromBlocksGL] at h
  have hm := congrArg (· * Matrix.GeneralLinearGroup.map ι S) h
  rw [mul_assoc, inv_mul_cancel, mul_one] at hm
  have hblock := congrArg (fun g : GL (m ⊕ n) 𝓜 ↦ (g : Matrix (m ⊕ n) (m ⊕ n) 𝓜).toBlocks₁₂)
    hm.symm
  simpa [S, Units.val_mul, GeneralLinearGroup.val_map_apply, Matrix.coe_upperBlockGL,
    TauCeti.coe_fromBlocksGL, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply] using hblock

end DirectSum

/-! ### Tensor product (`kroneckerHom`) and elliptic comparison -/

section TensorProduct

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
include hq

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
    Matrix.log_kronecker (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₁)
      (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C₂)]
  simp only [Matrix.map_add _ (map_add _), Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.mul_add]
  simp only [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  let L₁ := (IsNilpotent.log (unipotentPart C₁ : Matrix n n ℂ)).map ι
  let L₂ := (IsNilpotent.log (unipotentPart C₂ : Matrix m m ℂ)).map ι
  let f := Matrix.kroneckerOneAlgHom (R := 𝓜) (m := n) (n := m)
  let g := Matrix.oneKroneckerAlgHom (R := 𝓜) (m := n) (n := m)
  let t := qLogFun q hq
  have hc₀ : Commute (f L₁) (g L₂) := by
    simpa [f, g] using Matrix.commute_kronecker_one_one_kronecker L₁ L₂
  have hc : Commute (t • f L₁) (t • g L₂) := by
    have hcentral (M : Matrix (n × m) (n × m) 𝓜) : Commute (diagonal fun _ ↦ t) M := by
      simpa only [Matrix.scalar_apply] using Matrix.scalar_commute t (fun _ ↦ Commute.all _ _) M
    rw [Matrix.smul_eq_diagonal_mul, Matrix.smul_eq_diagonal_mul]
    exact ((Commute.refl _).mul_right (hcentral _)).mul_left ((hcentral _).symm.mul_right hc₀)
  have h₁ : IsNilpotent (t • L₁) :=
    (GeneralLinearGroup.isNilpotent_map_log_unipotentPart C₁ ι).smul t
  have h₂ : IsNilpotent (t • L₂) :=
    (GeneralLinearGroup.isNilpotent_map_log_unipotentPart C₂ ι).smul t
  have h₁' : IsNilpotent (t • f L₁) := by rw [← map_smul]; exact h₁.map f
  have h₂' : IsNilpotent (t • g L₂) := by rw [← map_smul]; exact h₂.map g
  have h := IsNilpotent.exp_add_of_commute hc h₁' h₂'
  rw [← map_smul, ← map_smul, ← IsNilpotent.map_exp h₁ f, ← IsNilpotent.map_exp h₂ g] at h
  simpa [f, g, t, L₁, L₂, ← mul_kronecker_mul] using h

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
  have hcomm_kron := commute_semisimpleFundamental_unipotentFundamental q hq
    (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂))
  rw [constantFundamentalTensorFactor, constantFundamental_def, hcomm_kron.eq, _root_.mul_inv_rev,
    constantFundamental_def, constantFundamental_def,
    (commute_semisimpleFundamental_unipotentFundamental q hq C₁).eq,
    (commute_semisimpleFundamental_unipotentFundamental q hq C₂).eq,
    ← Prod.mk_mul_mk, map_mul, ← unipotentFundamental_kroneckerHom q hq C₁ C₂]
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
      Units.mk0_mul] at hkron
  rw [constantFundamentalTensorFactor_eq_semisimple, Units.val_mul, ← Matrix.mulVec_mulVec, h12,
    Matrix.mulVec_smul, h_inv_eig, smul_smul, ← div_eq_mul_inv, ← qCharEllipticFactorFun_def]

/-- The tensor comparison factor is invariant under `rescale q`. -/
theorem map_rescale_constantFundamentalTensorFactor (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (constantFundamentalTensorFactor q hq C₁ C₂) =
      constantFundamentalTensorFactor q hq C₁ C₂ := by
  rw [constantFundamentalTensorFactor]
  apply map_rescale_inv_mul_of_eq_mul q (map_rescale_constantFundamental q hq _)
  rw [Matrix.GeneralLinearGroup.map_kroneckerHom (rescale q).toRingHom,
    map_rescale_constantFundamental, map_rescale_constantFundamental, ← Prod.mk_mul_mk,
    Matrix.GeneralLinearGroup.kroneckerHom.map_mul, ← Matrix.GeneralLinearGroup.map_kroneckerHom]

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
  rw [hlog, harg, coe_inv_unipotentFundamental, Matrix.nilpotent_exp_transpose
    (GeneralLinearGroup.isNilpotent_scalar_mul_map_log_unipotentPart C ι (qLogFun q hq)).neg]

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
  rw [hT, hinvT, ← Matrix.scalarOn_mul,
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
  rw [constantFundamentalDualFactor]
  apply map_rescale_inv_mul_of_eq_mul q (map_rescale_constantFundamental q hq _)
  rw [Matrix.GeneralLinearGroup.map_eq_unitsMap, Matrix.GeneralLinearGroup.map_inverseTranspose,
    ← Matrix.GeneralLinearGroup.map_eq_unitsMap, map_rescale_constantFundamental, map_mul,
    Matrix.GeneralLinearGroup.map_eq_unitsMap, ← Matrix.GeneralLinearGroup.map_inverseTranspose,
    ← Matrix.GeneralLinearGroup.map_eq_unitsMap]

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
