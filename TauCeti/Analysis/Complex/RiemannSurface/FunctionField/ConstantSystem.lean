/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Eigenspace.Smul

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.MultiplicativeTheta
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.JordanChevalley
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.Exponential.Block
import TauCeti.LinearAlgebra.Matrix.Exponential.JordanChevalley
import TauCeti.LinearAlgebra.Matrix.Exponential.Kronecker
import TauCeti.LinearAlgebra.Matrix.Exponential.Transpose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Meromorphic fundamental solutions of constant q-difference systems

For a nonzero complex parameter `q` with `‖(q : ℂ)‖ < 1` and an invertible constant matrix
`C : GL n ℂ`, write `C = Cₛ Cᵤ` for its multiplicative Jordan–Chevalley decomposition with
`Cₛ = C.semisimplePart` semisimple and `Cᵤ = C.unipotentPart` unipotent. This file constructs
the meromorphic fundamental solution `E_C ∈ GL n (MeromorphicFunction ℂˣ)` solving the constant
`q`-difference system `σ_q E_C = C E_C`:

* `constantSemisimpleSolution q hq C`: acts on each generalized `c`-eigenspace of `C` (and of
  `Cₛ`) by the `q`-character `qCharFun q hq c`.
* `constantUnipotentSolution q hq C`: the finite matrix exponential
  `IsNilpotent.exp (qLogFun q hq • (IsNilpotent.log Cᵤ).map (algebraMap ℂ _))`.
* `constantFundamentalSolution q hq C`: their commuting product `E_C = E_{Cₛ} E_{Cᵤ}`, solving
  `map (rescale q).toRingHom E_C = map (algebraMap ℂ _) C * E_C`.

It also establishes:

* special cases for the identity, semisimple, unipotent, diagonal, scalar, and square-zero
  unipotent matrices (such as a `2 × 2` unipotent Jordan block);
* the scalar `q`-shift `E_{qC} = z E_C Cₛ` (`constantFundamentalSolution_scalar_q_mul`);
* equivariance under conjugation (`constantFundamentalSolution_conj`) and compatibility with
  block-diagonal sums (`constantFundamentalSolution_fromBlocksGL`);
* tensor (Kronecker) comparison with the explicit elliptic character factor
  `constantTensorEllipticFactor q hq C D`, which acts on `v ⊗ w` for generalized eigenvectors
  with eigenvalues `c, d` by `qCharEllipticFactorFun q hq c d`. Its descent to the elliptic
  quotient `ℂˣ ⧸ Subgroup.zpowers q` is `tensorEllipticFactor`;
* dual (inverse transpose) comparison with the explicit elliptic character factor
  `constantDualEllipticFactor q hq C`, which acts on generalized `c`-eigenvectors of `Cᵀ` by
  `qCharEllipticFactorFun q hq c c⁻¹`. Its descent to the elliptic quotient
  `ℂˣ ⧸ Subgroup.zpowers q` is `dualEllipticFactor`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. **36**
  (2003), §1.2.
-/

public noncomputable section

open Matrix Module.End

open scoped Kronecker

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

-- Elaborate these scalar laws over an abstract field. At the concrete meromorphic field,
-- instance search fails to identify the entrywise action with the module action.
private theorem smul_zero_matrix {K i j : Type*} [Field K] (x : K) :
    x • (0 : Matrix i j K) = 0 := smul_zero x

omit [DecidableEq n] in
private theorem commute_smul_matrix {K : Type*} [Field K] {A B : Matrix n n K}
    (h : Commute A B) (x : K) : Commute A (x • B) := h.smul_right x

omit [DecidableEq n] in
private theorem smul_mul_middle {K : Type*} [Field K] (x : K) (A B C : Matrix n n K) :
    x • (A * B * C) = A * (x • B) * C := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem sq_smul_matrix {K : Type*} [Field K] (x : K) (A : Matrix n n K) :
    (x • A) ^ 2 = x ^ 2 • A ^ 2 := smul_pow x A 2

/-! ### Auxiliary character function -/

private def qCharOrZero (c : ℂ) : 𝓜 :=
  if hc : c = 0 then 0 else qCharFun q hq (Units.mk0 c hc)

private theorem qCharOrZero_coe (c : ℂˣ) : qCharOrZero q hq (c : ℂ) = qCharFun q hq c := by
  simp [qCharOrZero, c.ne_zero]

private theorem rescale_qCharOrZero (c : ℂ) :
    rescale q (qCharOrZero q hq c) = algebraMap ℂ 𝓜 c * qCharOrZero q hq c := by
  by_cases hc : c = 0
  · simp [qCharOrZero, hc]
  · simp only [qCharOrZero, hc, ↓reduceDIte, rescale_qCharFun, Units.val_mk0]

private theorem isUnit_qCharOrZero_of_hasEigenvalue (C : GL n ℂ) {μ : ℂ}
    (hμ : HasEigenvalue (C : Matrix n n ℂ).mulVecLin μ) : IsUnit (qCharOrZero q hq μ) := by
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    exact hv0 (Matrix.eq_zero_of_mem_maxGenEigenspace_zero_of_isUnit C.isUnit
      (eigenspace_le_maxGenEigenspace hv))
  rw [qCharOrZero, dite_eq_right hμ₀]
  exact (qCharFun_ne_zero q hq (Units.mk0 μ hμ₀)).isUnit

private theorem isNilpotent_mapped_log (C : GL n ℂ) :
    IsNilpotent ((IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)) :=
  (IsNilpotent.isNilpotent_log (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)).map
    (algebraMap ℂ 𝓜).mapMatrix

private theorem isNilpotent_log_unipotentPart_map (C : GL n ℂ) :
    IsNilpotent (qLogFun q hq • (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map
      (algebraMap ℂ 𝓜)) :=
  (isNilpotent_mapped_log C).smul (qLogFun q hq)

/-! ### Semisimple factor -/

/-- The semisimple factor of the constant-system fundamental solution: the invertible meromorphic
matrix acting on each generalized `c`-eigenspace of `C` (and `C.semisimplePart`) by
`qCharFun q hq c`. -/
def constantSemisimpleSolution (C : GL n ℂ) : GL n 𝓜 :=
  Matrix.scalarOnGL (C.semisimplePart : Matrix n n ℂ) (iSup_maxGenEigenspace_eq_top _)
    (qCharOrZero q hq) fun _ hμ ↦ isUnit_qCharOrZero_of_hasEigenvalue q hq C.semisimplePart hμ

private theorem coe_constantSemisimpleSolution (C : GL n ℂ) :
    (constantSemisimpleSolution q hq C : Matrix n n 𝓜) =
      (C.semisimplePart : Matrix n n ℂ).scalarOn (qCharOrZero q hq) :=
  Matrix.coe_scalarOnGL _ _ _ _

/-- `constantSemisimpleSolution` acts on each generalized `c`-eigenvector of `C` by
`qCharFun q hq c`. -/
theorem coe_constantSemisimpleSolution_mulVec_of_mem_maxGenEigenspace (C : GL n ℂ)
    {c : ℂˣ} {v : n → ℂ} (hv : v ∈ maxGenEigenspace (C : Matrix n n ℂ).mulVecLin (c : ℂ)) :
    (constantSemisimpleSolution q hq C : Matrix n n 𝓜) *ᵥ (algebraMap ℂ 𝓜 ∘ v) =
      qCharFun q hq c • (algebraMap ℂ 𝓜 ∘ v) := by
  rw [coe_constantSemisimpleSolution, ← qCharOrZero_coe q hq c]
  exact Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace (iSup_maxGenEigenspace_eq_top _) _
    ((GeneralLinearGroup.maxGenEigenspace_semisimplePart C (c : ℂ)).symm ▸ hv)

/-- `constantSemisimpleSolution` acts on each `c`-eigenvector of `C.semisimplePart` by
`qCharFun q hq c`. -/
theorem coe_constantSemisimpleSolution_mulVec_of_mulVec_eq_smul (C : GL n ℂ)
    {c : ℂˣ} {v : n → ℂ} (hv : (C.semisimplePart : Matrix n n ℂ) *ᵥ v = (c : ℂ) • v) :
    (constantSemisimpleSolution q hq C : Matrix n n 𝓜) *ᵥ (algebraMap ℂ 𝓜 ∘ v) =
      qCharFun q hq c • (algebraMap ℂ 𝓜 ∘ v) := by
  rw [coe_constantSemisimpleSolution, ← qCharOrZero_coe q hq c]
  exact Matrix.scalarOn_mulVec_of_mulVec_eq_smul (iSup_maxGenEigenspace_eq_top _) _ hv

/-- A meromorphic matrix equals `constantSemisimpleSolution q hq C` if and only if it acts by
`qCharFun q hq c` on every generalized `c`-eigenvector of `C` for every `c : ℂˣ`. -/
theorem eq_constantSemisimpleSolution_iff (C : GL n ℂ) (M : Matrix n n 𝓜) :
    M = (constantSemisimpleSolution q hq C : Matrix n n 𝓜) ↔
      ∀ (c : ℂˣ) (v : n → ℂ),
        v ∈ maxGenEigenspace (C : Matrix n n ℂ).mulVecLin (c : ℂ) →
          M *ᵥ (algebraMap ℂ 𝓜 ∘ v) = qCharFun q hq c • (algebraMap ℂ 𝓜 ∘ v) := by
  refine ⟨fun h c v hv ↦ h ▸
    coe_constantSemisimpleSolution_mulVec_of_mem_maxGenEigenspace q hq C hv, fun h ↦ ?_⟩
  refine Matrix.eq_of_mulVec_comp_eq_of_isUnit C.isUnit
    (iSup_maxGenEigenspace_eq_top _) fun c v hv ↦ ?_
  exact (h c v hv).trans
    (coe_constantSemisimpleSolution_mulVec_of_mem_maxGenEigenspace q hq C (c := c) hv).symm

/-- The semisimple factor for the identity matrix is the identity matrix. -/
@[simp]
theorem constantSemisimpleSolution_one :
    constantSemisimpleSolution q hq (1 : GL n ℂ) = 1 := by
  apply Units.ext
  have hq1 : qCharOrZero q hq 1 = 1 := (qCharOrZero_coe q hq 1).trans (qCharFun_one q hq)
  rw [coe_constantSemisimpleSolution,
    GeneralLinearGroup.semisimplePart_one,
    Units.val_one, ← map_one (Matrix.scalar n), Matrix.scalarOn_scalar, hq1, map_one,
    Units.val_one]

/-- Passing to `C.semisimplePart` leaves `constantSemisimpleSolution` unchanged. -/
@[simp]
theorem constantSemisimpleSolution_semisimplePart (C : GL n ℂ) :
    constantSemisimpleSolution q hq C.semisimplePart = constantSemisimpleSolution q hq C := by
  apply Units.ext
  simp [coe_constantSemisimpleSolution]

/-- For a unipotent matrix, the semisimple factor is the identity. -/
theorem constantSemisimpleSolution_eq_one_of_isUnipotent {C : GL n ℂ}
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) :
    constantSemisimpleSolution q hq C = 1 := by
  rw [← constantSemisimpleSolution_semisimplePart,
    GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent hC,
    constantSemisimpleSolution_one]

/-- `constantSemisimpleSolution q hq C` solves `σ_q Y = Cₛ Y`. -/
@[simp]
theorem map_rescale_constantSemisimpleSolution (C : GL n ℂ) :
    GeneralLinearGroup.map (rescale q) (constantSemisimpleSolution q hq C) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart *
        constantSemisimpleSolution q hq C := by
  apply Units.ext
  have hcomp : ((rescale q).toAlgHom ∘ qCharOrZero q hq) = algebraMap ℂ 𝓜 * qCharOrZero q hq :=
    funext (rescale_qCharOrZero q hq)
  rw [GeneralLinearGroup.val_map_apply, Units.val_mul, GeneralLinearGroup.val_map_apply,
    coe_constantSemisimpleSolution]
  have hmap := Matrix.map_scalarOn (rescale q).toAlgHom (C.semisimplePart : Matrix n n ℂ)
    (qCharOrZero q hq)
  have hres : ⇑(rescale q : 𝓜 →+* 𝓜) = ⇑(rescale q).toAlgHom := by
    ext x; simp
  rw [hres, hmap, hcomp, Matrix.scalarOn_mul,
    Matrix.scalarOn_algebraMap_of_isSemisimple (iSup_maxGenEigenspace_eq_top _)
      (GeneralLinearGroup.isSemisimple_semisimplePart C)]

/-! ### Unipotent factor -/

/-- The unipotent factor of the constant-system fundamental solution:
`exp (ℓ_q • log Cᵤ)` over `MeromorphicFunction ℂˣ`. -/
def constantUnipotentSolution (C : GL n ℂ) : GL n 𝓜 :=
  TauCeti.nilpotentExpUnit (isNilpotent_log_unipotentPart_map q hq C)

/-- The underlying matrix of `constantUnipotentSolution q hq C`. -/
theorem coe_constantUnipotentSolution (C : GL n ℂ) :
    (constantUnipotentSolution q hq C : Matrix n n 𝓜) =
      IsNilpotent.exp (qLogFun q hq • (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map
        (algebraMap ℂ 𝓜)) :=
  TauCeti.coe_nilpotentExpUnit _

/-- Inverting the unipotent solution negates the exponent of the finite exponential. -/
theorem coe_inv_constantUnipotentSolution (C : GL n ℂ) :
    (((constantUnipotentSolution q hq C)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      IsNilpotent.exp (-(qLogFun q hq • (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map
        (algebraMap ℂ 𝓜))) :=
  TauCeti.coe_inv_nilpotentExpUnit _

/-- The unipotent factor for the identity matrix is the identity matrix. -/
@[simp]
theorem constantUnipotentSolution_one :
    constantUnipotentSolution q hq (1 : GL n ℂ) = 1 := by
  apply Units.ext
  rw [coe_constantUnipotentSolution,
    GeneralLinearGroup.unipotentPart_one,
    Units.val_one, IsNilpotent.log_one, Matrix.map_zero _ (map_zero _), smul_zero_matrix,
    IsNilpotent.exp_zero, Units.val_one]

/-- Passing to `C.unipotentPart` leaves `constantUnipotentSolution` unchanged. -/
@[simp]
theorem constantUnipotentSolution_unipotentPart (C : GL n ℂ) :
    constantUnipotentSolution q hq C.unipotentPart = constantUnipotentSolution q hq C := by
  apply Units.ext
  simp [coe_constantUnipotentSolution]

/-- For a semisimple matrix, the unipotent factor is the identity. -/
theorem constantUnipotentSolution_eq_one_of_isSemisimple {C : GL n ℂ}
    (hC : IsSemisimple (C : Matrix n n ℂ).mulVecLin) :
    constantUnipotentSolution q hq C = 1 := by
  rw [← constantUnipotentSolution_unipotentPart,
    GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple hC,
    constantUnipotentSolution_one]

/-- `constantUnipotentSolution q hq C` solves `σ_q Y = Cᵤ Y`. -/
@[simp]
theorem map_rescale_constantUnipotentSolution (C : GL n ℂ) :
    GeneralLinearGroup.map (rescale q) (constantUnipotentSolution q hq C) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.unipotentPart *
        constantUnipotentSolution q hq C := by
  apply Units.ext
  set N : Matrix n n 𝓜 := (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)
  have hN : IsNilpotent N := isNilpotent_mapped_log C
  have hmapN : N.map (rescale q : 𝓜 →+* 𝓜) = N := by
    ext i j
    simp [N]
  have hmap_smul : (qLogFun q hq • N).map (rescale q : 𝓜 →+* 𝓜) = N + qLogFun q hq • N := by
    rw [Matrix.map_smul' (rescale q : 𝓜 →+* 𝓜) _ _ (map_mul _), hmapN]
    exact Matrix.ext fun i j ↦ by simp [rescale_qLogFun, add_mul, add_comm]
  have hcomm : Commute N (qLogFun q hq • N) :=
    commute_smul_matrix (Commute.refl N) (qLogFun q hq)
  have hCu : IsNilpotent.exp N = (C.unipotentPart : Matrix n n ℂ).map (algebraMap ℂ 𝓜) := by
    have hlog := IsNilpotent.map_exp
      (IsNilpotent.isNilpotent_log (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C))
      (algebraMap ℂ 𝓜).mapMatrix
    rw [IsNilpotent.exp_log (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)] at hlog
    exact hlog.symm
  rw [GeneralLinearGroup.val_map_apply, Units.val_mul, GeneralLinearGroup.val_map_apply,
    coe_constantUnipotentSolution, ← RingHom.mapMatrix_apply,
    IsNilpotent.map_exp (hN.smul (qLogFun q hq)) (rescale q : 𝓜 →+* 𝓜).mapMatrix,
    RingHom.mapMatrix_apply, hmap_smul,
    IsNilpotent.exp_add_of_commute hcomm hN (hN.smul (qLogFun q hq)), hCu]

/-! ### The fundamental solution `E_C` -/

/-- The meromorphic fundamental solution `E_C = E_{Cₛ} E_{Cᵤ}` of the constant `q`-difference
system `σ_q Y = C Y`. -/
def constantFundamentalSolution (C : GL n ℂ) : GL n 𝓜 :=
  constantSemisimpleSolution q hq C * constantUnipotentSolution q hq C

/-- Defining formula for `constantFundamentalSolution`. -/
theorem constantFundamentalSolution_def (C : GL n ℂ) :
    constantFundamentalSolution q hq C =
      constantSemisimpleSolution q hq C * constantUnipotentSolution q hq C :=
  (rfl)

private theorem commute_scalarOn_constantUnipotentSolution (C : GL n ℂ) {A : Matrix n n ℂ}
    (h : Commute (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)) A) (φ : ℂ → 𝓜) :
    Commute (A.scalarOn φ) (constantUnipotentSolution q hq C : Matrix n n 𝓜) := by
  rw [coe_constantUnipotentSolution]
  exact (commute_smul_matrix (Matrix.commute_map_scalarOn h φ).symm
    (qLogFun q hq)).nilpotentExp_right

/-- The semisimple and unipotent factors of `constantFundamentalSolution` commute. -/
theorem commute_constantSemisimpleSolution_constantUnipotentSolution (C : GL n ℂ) :
    Commute (constantSemisimpleSolution q hq C) (constantUnipotentSolution q hq C) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_constantSemisimpleSolution]
  exact commute_scalarOn_constantUnipotentSolution q hq C
    (GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).symm _

/-- `constantFundamentalSolution q hq C` solves `σ_q E_C = C E_C`. -/
@[simp]
theorem map_rescale_constantFundamentalSolution (C : GL n ℂ) :
    GeneralLinearGroup.map (rescale q) (constantFundamentalSolution q hq C) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) C * constantFundamentalSolution q hq C := by
  have hcomm : Commute (constantSemisimpleSolution q hq C)
      (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.unipotentPart) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_constantSemisimpleSolution,
      GeneralLinearGroup.val_map_apply]
    exact (Matrix.commute_map_scalarOn
      ((GeneralLinearGroup.commute_semisimplePart_unipotentPart C).symm.map
        (Units.coeHom (Matrix n n ℂ))) _).symm
  rw [constantFundamentalSolution_def, map_mul, map_rescale_constantSemisimpleSolution,
    map_rescale_constantUnipotentSolution]
  simp only [mul_assoc, hcomm.left_comm]
  rw [← mul_assoc, ← map_mul, GeneralLinearGroup.semisimplePart_mul_unipotentPart]

/-- If `F` changes the constant system `C` to `B`, multiplying `F` by the constant
fundamental solution for `C` gives a fundamental solution of `σ_q Y = B Y`. -/
theorem map_rescale_mul_constantFundamentalSolution
    {F B : GL n 𝓜} {C : GL n ℂ}
    (h : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) F *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) C = B * F) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
      (F * constantFundamentalSolution q hq C) = B * (F * constantFundamentalSolution q hq C) := by
  simpa only [mul_one] using GeneralLinearGroup.map_mul_mul_eq_mul_mul
    (σ := (rescale q : 𝓜 →+* 𝓜)) (A := 1)
    ((mul_one _).trans (map_rescale_constantFundamentalSolution q hq C)) h

/-- The fundamental solution for the identity matrix is the identity matrix. -/
@[simp]
theorem constantFundamentalSolution_one :
    constantFundamentalSolution q hq (1 : GL n ℂ) = 1 := by
  simp [constantFundamentalSolution_def]

/-- For a semisimple matrix, `E_C` reduces to its semisimple factor. -/
theorem constantFundamentalSolution_of_isSemisimple {C : GL n ℂ}
    (hC : IsSemisimple (C : Matrix n n ℂ).mulVecLin) :
    constantFundamentalSolution q hq C = constantSemisimpleSolution q hq C := by
  rw [constantFundamentalSolution_def, constantUnipotentSolution_eq_one_of_isSemisimple q hq hC,
    mul_one]

/-- For a unipotent matrix, `E_C` reduces to its unipotent factor. -/
theorem constantFundamentalSolution_of_isUnipotent {C : GL n ℂ}
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) :
    constantFundamentalSolution q hq C = constantUnipotentSolution q hq C := by
  rw [constantFundamentalSolution_def, constantSemisimpleSolution_eq_one_of_isUnipotent q hq hC,
    one_mul]

/-- The fundamental solution of a diagonal constant system is the diagonal matrix of
`q`-characters. -/
@[simp]
theorem constantFundamentalSolution_diagonal (d : n → ℂˣ) :
    constantFundamentalSolution q hq (GeneralLinearGroup.diagonal d) =
      GeneralLinearGroup.diagonal fun i ↦
        Units.mk0 (qCharFun q hq (d i)) (qCharFun_ne_zero q hq _) := by
  have hss : IsSemisimple (GeneralLinearGroup.diagonal d : Matrix n n ℂ).mulVecLin :=
    TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (iSup_eigenspace_mulVecLin_diagonal_eq_top _)
  rw [constantFundamentalSolution_of_isSemisimple q hq hss]
  apply Units.ext
  rw [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_eq_self hss,
    GeneralLinearGroup.coe_diagonal_apply, Matrix.scalarOn_diagonal,
    GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext i
  exact qCharOrZero_coe q hq (d i)

/-- The fundamental solution of a scalar constant system is the scalar matrix of the
corresponding `q`-character. -/
@[simp]
theorem constantFundamentalSolution_scalar (c : ℂˣ) :
    constantFundamentalSolution q hq (GeneralLinearGroup.scalar n c) =
      GeneralLinearGroup.scalar n (Units.mk0 (qCharFun q hq c) (qCharFun_ne_zero q hq c)) := by
  rw [← TauCeti.diagGL_const, constantFundamentalSolution_diagonal, TauCeti.diagGL_const]

/-- For a unipotent matrix `C` with `(C - 1) ^ 2 = 0` (for example a `2 × 2` unipotent Jordan
block), `E_C = 1 + ℓ_q • (C - 1)`. -/
theorem coe_constantFundamentalSolution_of_sub_one_sq_eq_zero {C : GL n ℂ}
    (hC : ((C : Matrix n n ℂ) - 1) ^ 2 = 0) :
    (constantFundamentalSolution q hq C : Matrix n n 𝓜) =
      1 + qLogFun q hq • ((C : Matrix n n ℂ) - 1).map (algebraMap ℂ 𝓜) := by
  have hnil : IsNilpotent ((C : Matrix n n ℂ) - 1) := ⟨2, hC⟩
  have hlog : IsNilpotent.log (C.unipotentPart : Matrix n n ℂ) = (C : Matrix n n ℂ) - 1 := by
    rw [GeneralLinearGroup.unipotentPart_eq_self hnil, IsNilpotent.log_eq_sum hC]
    simp [Finset.sum_range_succ]
  rw [constantFundamentalSolution_of_isUnipotent q hq hnil, coe_constantUnipotentSolution, hlog]
  have hsq : (qLogFun q hq • ((C : Matrix n n ℂ) - 1).map (algebraMap ℂ 𝓜)) ^ 2 = 0 := by
    rw [sq_smul_matrix, ← Matrix.map_pow, hC, Matrix.map_zero _ (map_zero _), smul_zero_matrix]
  rw [IsNilpotent.exp_eq_sum hsq]; simp [Finset.sum_range_succ]

/-! ### Conjugacy and direct sums -/

/-- `constantSemisimpleSolution` is conjugation-equivariant. -/
@[simp]
theorem constantSemisimpleSolution_conj (P C : GL n ℂ) :
    constantSemisimpleSolution q hq (P * C * P⁻¹) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) P * constantSemisimpleSolution q hq C *
        (GeneralLinearGroup.map (algebraMap ℂ 𝓜) P)⁻¹ := by
  apply Units.ext
  simp only [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_conj,
    Units.val_mul, ← map_inv, GeneralLinearGroup.val_map_apply, Matrix.scalarOn_conj]

/-- `constantUnipotentSolution` is conjugation-equivariant. -/
@[simp]
theorem constantUnipotentSolution_conj (P C : GL n ℂ) :
    constantUnipotentSolution q hq (P * C * P⁻¹) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) P * constantUnipotentSolution q hq C *
        (GeneralLinearGroup.map (algebraMap ℂ 𝓜) P)⁻¹ := by
  apply Units.ext
  let Pm : GL n 𝓜 := GeneralLinearGroup.map (algebraMap ℂ 𝓜) P
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_conj,
    Units.val_mul, Units.val_mul, Units.log_conj, Matrix.map_mul, Matrix.map_mul]
  have hinv : ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).map (algebraMap ℂ 𝓜) =
      ((Pm⁻¹ : GL n 𝓜) : Matrix n n 𝓜) := by
    rw [← GeneralLinearGroup.val_map_apply, map_inv]
  have hPm : (P : Matrix n n ℂ).map (algebraMap ℂ 𝓜) = (Pm : Matrix n n 𝓜) :=
    (GeneralLinearGroup.val_map_apply _ _).symm
  set L : Matrix n n 𝓜 := (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)
  have hsmul := smul_mul_middle (qLogFun q hq) (Pm : Matrix n n 𝓜) L
    ((Pm⁻¹ : GL n 𝓜) : Matrix n n 𝓜)
  rw [hPm, hinv, hsmul, Units.val_mul, Units.val_mul, coe_constantUnipotentSolution]
  exact (IsNilpotent.exp_smul (ConjAct.toConjAct Pm)
    (isNilpotent_log_unipotentPart_map q hq C))

/-- `constantFundamentalSolution` is conjugation-equivariant. -/
@[simp]
theorem constantFundamentalSolution_conj (P C : GL n ℂ) :
    constantFundamentalSolution q hq (P * C * P⁻¹) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) P * constantFundamentalSolution q hq C *
        (GeneralLinearGroup.map (algebraMap ℂ 𝓜) P)⁻¹ := by
  rw [constantFundamentalSolution_def, constantSemisimpleSolution_conj,
    constantUnipotentSolution_conj, constantFundamentalSolution_def]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- `constantSemisimpleSolution` is computed blockwise on block-diagonal matrices. -/
@[simp]
theorem constantSemisimpleSolution_fromBlocksGL (C : GL m ℂ) (D : GL n ℂ) :
    constantSemisimpleSolution q hq (TauCeti.fromBlocksGL (C, D)) =
      TauCeti.fromBlocksGL (constantSemisimpleSolution q hq C,
        constantSemisimpleSolution q hq D) := by
  apply Units.ext
  rw [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_fromBlocksGL,
    TauCeti.coe_fromBlocksGL,
    Matrix.scalarOn_fromBlocks (iSup_maxGenEigenspace_eq_top _) (iSup_maxGenEigenspace_eq_top _),
    TauCeti.coe_fromBlocksGL, coe_constantSemisimpleSolution, coe_constantSemisimpleSolution]

/-- `constantUnipotentSolution` is computed blockwise on block-diagonal matrices. -/
@[simp]
theorem constantUnipotentSolution_fromBlocksGL (C : GL m ℂ) (D : GL n ℂ) :
    constantUnipotentSolution q hq (TauCeti.fromBlocksGL (C, D)) =
      TauCeti.fromBlocksGL (constantUnipotentSolution q hq C,
        constantUnipotentSolution q hq D) := by
  apply Units.ext
  have hC := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C
  have hD := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one D
  have hlogC := isNilpotent_log_unipotentPart_map q hq C
  have hlogD := isNilpotent_log_unipotentPart_map q hq D
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_fromBlocksGL,
    TauCeti.coe_fromBlocksGL, IsNilpotent.log_fromBlocks_diagonal hC hD, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.fromBlocks_smul]
  simp only [smul_zero_matrix, IsNilpotent.exp_fromBlocks_diagonal hlogC hlogD,
    TauCeti.coe_fromBlocksGL, coe_constantUnipotentSolution]

/-- `constantFundamentalSolution` is computed blockwise on block-diagonal matrices. -/
@[simp]
theorem constantFundamentalSolution_fromBlocksGL (C : GL m ℂ) (D : GL n ℂ) :
    constantFundamentalSolution q hq (TauCeti.fromBlocksGL (C, D)) =
      TauCeti.fromBlocksGL (constantFundamentalSolution q hq C,
        constantFundamentalSolution q hq D) := by
  simp only [constantFundamentalSolution_def, constantSemisimpleSolution_fromBlocksGL,
    constantUnipotentSolution_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

/-! ### Scalar scaling -/

/-- The constant matrix `C.semisimplePart`, viewed over `𝓜`, commutes with the unipotent
fundamental solution. -/
theorem commute_map_semisimplePart_constantUnipotentSolution (C : GL n ℂ) :
    Commute (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart)
      (constantUnipotentSolution q hq C) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply,
    coe_constantUnipotentSolution]
  exact (commute_smul_matrix
    ((GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).map
      (algebraMap ℂ 𝓜).mapMatrix) (qLogFun q hq)).nilpotentExp_right

/-- The constant matrix `C.semisimplePart`, viewed over `𝓜`, commutes with the full fundamental
solution. -/
theorem commute_map_semisimplePart_constantFundamentalSolution (C : GL n ℂ) :
    Commute (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart)
      (constantFundamentalSolution q hq C) := by
  have hs : Commute (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart)
      (constantSemisimpleSolution q hq C) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply,
      coe_constantSemisimpleSolution]
    exact Matrix.commute_map_scalarOn (Commute.refl (C.semisimplePart : Matrix n n ℂ)) _
  rw [constantFundamentalSolution_def]
  exact hs.mul_right (commute_map_semisimplePart_constantUnipotentSolution q hq C)

/-- Scaling a constant matrix does not change its unipotent fundamental solution. -/
@[simp]
theorem constantUnipotentSolution_scalar_mul (c : ℂˣ) (C : GL n ℂ) :
    constantUnipotentSolution q hq (GeneralLinearGroup.scalar n c * C) =
      constantUnipotentSolution q hq C := by
  apply Units.ext
  rw [coe_constantUnipotentSolution, coe_constantUnipotentSolution,
    GeneralLinearGroup.unipotentPart_scalar_mul]

/-- Scaling a constant matrix by `q` multiplies its semisimple fundamental solution by
`z` and by `C.semisimplePart`. -/
theorem constantSemisimpleSolution_scalar_q_mul (C : GL n ℂ) :
    constantSemisimpleSolution q hq (GeneralLinearGroup.scalar n q * C) =
      GeneralLinearGroup.scalar n
          (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero) *
        constantSemisimpleSolution q hq C *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart := by
  apply Units.ext
  have hmem (c : ℂˣ) (v : n → ℂ)
      (hv : v ∈ maxGenEigenspace
        ((GeneralLinearGroup.scalar n q * C : GL n ℂ) : Matrix n n ℂ).mulVecLin (c : ℂ)) :
      v ∈ maxGenEigenspace (C : Matrix n n ℂ).mulVecLin ((q⁻¹ * c : ℂˣ) : ℂ) := by
    have hsmul : ((GeneralLinearGroup.scalar n q * C : GL n ℂ) : Matrix n n ℂ).mulVecLin =
        (q : ℂ) • (C : Matrix n n ℂ).mulVecLin := by
      ext x i; simp
    rw [hsmul, maxGenEigenspace, Module.End.genEigenspace_smul_eq_div _ q.ne_zero] at hv
    simpa only [maxGenEigenspace, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_inv_mul] using hv
  rw [eq_comm, eq_constantSemisimpleSolution_iff]
  intro c v hv
  have hv' := hmem c v hv
  have h1 := coe_constantSemisimpleSolution_mulVec_of_mem_maxGenEigenspace q hq C hv'
  have h2 : ((GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart : GL n 𝓜) :
      Matrix n n 𝓜) *ᵥ (algebraMap ℂ 𝓜 ∘ v) =
      algebraMap ℂ 𝓜 ((q⁻¹ * c : ℂˣ) : ℂ) • (algebraMap ℂ 𝓜 ∘ v) := by
    have hcs := GeneralLinearGroup.semisimplePart_mulVec_eq_smul_of_mem_maxGenEigenspace C hv'
    funext i
    rw [GeneralLinearGroup.val_map_apply, ← RingHom.map_mulVec, hcs]
    simp [Pi.smul_apply]
  have hmul : algebraMap ℂ 𝓜 ((q⁻¹ * c : ℂˣ) : ℂ) * restrictRatFunc RatFunc.X *
      qCharFun q hq (q⁻¹ * c) = qCharFun q hq c := by
    have hps := qCharFun_mul_param_left q hq (q⁻¹ * c)
    rw [mul_inv_cancel_left] at hps
    exact hps.symm
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
  simp only [h2, h1, Matrix.mulVec_smul]
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, Matrix.mulVec_diagonal,
    Function.comp_apply]
  rw [← hmul]
  ring

/-- Scaling a constant matrix by `q` multiplies its fundamental solution by `z` and by
`C.semisimplePart`. -/
theorem constantFundamentalSolution_scalar_q_mul (C : GL n ℂ) :
    constantFundamentalSolution q hq (GeneralLinearGroup.scalar n q * C) =
      GeneralLinearGroup.scalar n
          (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero) *
        constantFundamentalSolution q hq C *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart := by
  have hcu := (commute_map_semisimplePart_constantUnipotentSolution q hq C).symm
  rw [constantFundamentalSolution_def, constantSemisimpleSolution_scalar_q_mul,
    constantUnipotentSolution_scalar_mul, constantFundamentalSolution_def]
  simp only [mul_assoc, hcu.eq]

/-! ### Tensor (Kronecker) comparison -/

/-- `constantUnipotentSolution` preserves Kronecker products. -/
@[simp]
theorem constantUnipotentSolution_kroneckerHom (C : GL m ℂ) (D : GL n ℂ) :
    constantUnipotentSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) =
      GeneralLinearGroup.kroneckerHom (constantUnipotentSolution q hq C,
        constantUnipotentSolution q hq D) := by
  apply Units.ext
  have hC := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C
  have hD := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one D
  have hlogC := isNilpotent_log_unipotentPart_map q hq C
  have hlogD := isNilpotent_log_unipotentPart_map q hq D
  have hdist {K : Type} [Field K] (z : K) (L : Matrix m m K) (R : Matrix n n K) :
      z • (L ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ R) =
        (z • L) ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ (z • R) := by
    rw [smul_add, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_kroneckerHom,
    GeneralLinearGroup.coe_kroneckerHom, Matrix.nilpotentLog_kronecker hC hD,
    Matrix.map_add _ (map_add _)]
  simp only [Matrix.map_kronecker, Matrix.map_one _ (map_zero _) (map_one _),
    hdist (qLogFun q hq), Matrix.nilpotentExp_kronecker_one_add_one_kronecker hlogC hlogD,
    GeneralLinearGroup.coe_kroneckerHom, coe_constantUnipotentSolution]

/-- The elliptic comparison matrix relating `E_C ⊗ₖ E_D` and `E_{C ⊗ₖ D}`. -/
def constantTensorEllipticFactor (C : GL m ℂ) (D : GL n ℂ) : GL (m × n) 𝓜 :=
  GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
    constantSemisimpleSolution q hq D) *
    (constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))⁻¹

/-- Defining formula for `constantTensorEllipticFactor`. -/
theorem constantTensorEllipticFactor_def (C : GL m ℂ) (D : GL n ℂ) :
    constantTensorEllipticFactor q hq C D =
      GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
        constantSemisimpleSolution q hq D) *
        (constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))⁻¹ :=
  (rfl)

private theorem kroneckerHom_semisimpleSolutions_mulVec
    (C : GL m ℂ) (D : GL n ℂ) {c d : ℂˣ} {v : m → ℂ} {w : n → ℂ}
    (hv : v ∈ maxGenEigenspace (C : Matrix m m ℂ).mulVecLin (c : ℂ))
    (hw : w ∈ maxGenEigenspace (D : Matrix n n ℂ).mulVecLin (d : ℂ)) :
    (GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
      constantSemisimpleSolution q hq D) : Matrix (m × n) (m × n) 𝓜) *ᵥ
      (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
    (qCharFun q hq c * qCharFun q hq d) • (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) := by
  rw [GeneralLinearGroup.coe_kroneckerHom, coe_constantSemisimpleSolution,
    coe_constantSemisimpleSolution, GeneralLinearGroup.scalarOn_semisimplePart,
    GeneralLinearGroup.scalarOn_semisimplePart,
    Matrix.kronecker_scalarOn_mulVec (iSup_maxGenEigenspace_eq_top _)
      (iSup_maxGenEigenspace_eq_top _) _ _ hv hw, qCharOrZero_coe, qCharOrZero_coe]

private theorem semisimpleSolution_kroneckerHom_mulVec
    (C : GL m ℂ) (D : GL n ℂ) {c d : ℂˣ} {v : m → ℂ} {w : n → ℂ}
    (hv : v ∈ maxGenEigenspace (C : Matrix m m ℂ).mulVecLin (c : ℂ))
    (hw : w ∈ maxGenEigenspace (D : Matrix n n ℂ).mulVecLin (d : ℂ)) :
    (constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) :
      Matrix (m × n) (m × n) 𝓜) *ᵥ (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
      qCharFun q hq (c * d) • (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) := by
  rw [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_kroneckerHom,
    GeneralLinearGroup.coe_kroneckerHom, ← qCharOrZero_coe q hq (c * d), Units.val_mul]
  exact Matrix.scalarOn_kronecker_mulVec (iSup_maxGenEigenspace_eq_top _) _
    (C.semisimplePart_mulVec_eq_smul_of_mem_maxGenEigenspace hv)
    (D.semisimplePart_mulVec_eq_smul_of_mem_maxGenEigenspace hw)

/-- On the tensor product of generalized `c`- and `d`-eigenvectors of `C` and `D`, the tensor
elliptic comparison factor acts by `qCharEllipticFactorFun q hq c d`. -/
theorem coe_constantTensorEllipticFactor_mulVec_of_mem_maxGenEigenspace
    (C : GL m ℂ) (D : GL n ℂ) {c d : ℂˣ} {v : m → ℂ} {w : n → ℂ}
    (hv : v ∈ maxGenEigenspace (C : Matrix m m ℂ).mulVecLin (c : ℂ))
    (hw : w ∈ maxGenEigenspace (D : Matrix n n ℂ).mulVecLin (d : ℂ)) :
    (constantTensorEllipticFactor q hq C D : Matrix (m × n) (m × n) 𝓜) *ᵥ
        (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
      qCharEllipticFactorFun q hq c d •
        fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2) := by
  have hkr := semisimpleSolution_kroneckerHom_mulVec q hq C D hv hw
  have hinv := congrArg (fun u ↦ (qCharFun q hq (c * d))⁻¹ •
    ((((constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))⁻¹ :
      GL (m × n) 𝓜) : Matrix (m × n) (m × n) 𝓜) *ᵥ u)) hkr
  simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
    mulVec_smul, smul_smul, inv_mul_cancel₀ (qCharFun_ne_zero q hq (c * d)), one_smul] at hinv
  rw [constantTensorEllipticFactor_def, Units.val_mul, ← mulVec_mulVec, ← hinv, mulVec_smul,
    kroneckerHom_semisimpleSolutions_mulVec q hq C D hv hw, smul_smul,
    qCharEllipticFactorFun_def, div_eq_inv_mul]

/-- A matrix equals `constantTensorEllipticFactor q hq C D` if and only if it acts by
`qCharEllipticFactorFun q hq c d` on all tensor products of generalized eigenvectors. -/
theorem eq_constantTensorEllipticFactor_iff (C : GL m ℂ) (D : GL n ℂ)
    (M : Matrix (m × n) (m × n) 𝓜) :
    M = (constantTensorEllipticFactor q hq C D : Matrix (m × n) (m × n) 𝓜) ↔
      ∀ (c d : ℂˣ) (v : m → ℂ) (w : n → ℂ),
        v ∈ maxGenEigenspace (C : Matrix m m ℂ).mulVecLin (c : ℂ) →
        w ∈ maxGenEigenspace (D : Matrix n n ℂ).mulVecLin (d : ℂ) →
          M *ᵥ (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
            qCharEllipticFactorFun q hq c d •
              fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2) := by
  refine ⟨fun h c d v w hv hw ↦ h ▸
    coe_constantTensorEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C D hv hw, fun h ↦ ?_⟩
  refine Matrix.eq_of_mulVec_kronecker_eq_of_isUnit C.isUnit D.isUnit
    (iSup_maxGenEigenspace_eq_top _) (iSup_maxGenEigenspace_eq_top _) fun c d v hv w hw ↦ ?_
  exact (h c d v w hv hw).trans
    (coe_constantTensorEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C D
      (c := c) (d := d) hv hw).symm

private theorem commute_kronecker_constantSemisimpleSolution (C : GL m ℂ) (D : GL n ℂ) :
    Commute
      (GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
        constantSemisimpleSolution q hq D))
      (constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D))) := by
  apply Units.ext
  refine Matrix.eq_of_mulVec_kronecker_eq_of_isUnit C.isUnit D.isUnit
    (iSup_maxGenEigenspace_eq_top _) (iSup_maxGenEigenspace_eq_top _) fun c d v hv w hw ↦ ?_
  have h1 := kroneckerHom_semisimpleSolutions_mulVec q hq C D hv hw
  have h2 := semisimpleSolution_kroneckerHom_mulVec q hq C D hv hw
  simp only [Units.val_mul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h2, mulVec_smul, h1, mulVec_smul, h2,
    smul_smul, smul_smul, mul_comm]

private theorem commute_unipotent_constantTensorEllipticFactor (C : GL m ℂ) (D : GL n ℂ) :
    Commute
      (constantUnipotentSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))
      (constantTensorEllipticFactor q hq C D) := by
  have h2 : Commute
      (constantUnipotentSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))
      (GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
        constantSemisimpleSolution q hq D)) := by
    rw [constantUnipotentSolution_kroneckerHom]
    apply Commute.map
    exact Prod.ext (commute_constantSemisimpleSolution_constantUnipotentSolution q hq C).symm.eq
      (commute_constantSemisimpleSolution_constantUnipotentSolution q hq D).symm.eq
  exact h2.mul_right
    (commute_constantSemisimpleSolution_constantUnipotentSolution q hq _).symm.inv_right

/-- The tensor elliptic comparison factor commutes with `E_{C ⊗ₖ D}`. -/
theorem commute_constantFundamentalSolution_kroneckerHom_constantTensorEllipticFactor
    (C : GL m ℂ) (D : GL n ℂ) :
    Commute (constantFundamentalSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))
      (constantTensorEllipticFactor q hq C D) :=
  ((commute_kronecker_constantSemisimpleSolution q hq C D).symm.mul_right
    (Commute.refl _).inv_right).mul_left
    (commute_unipotent_constantTensorEllipticFactor q hq C D)

/-- Tensor (Kronecker) comparison for constant-system fundamental solutions:
`E_C ⊗ₖ E_D = E_{C ⊗ₖ D} * constantTensorEllipticFactor q hq C D`. -/
theorem kroneckerHom_constantFundamentalSolution (C : GL m ℂ) (D : GL n ℂ) :
    GeneralLinearGroup.kroneckerHom (constantFundamentalSolution q hq C,
        constantFundamentalSolution q hq D) =
      constantFundamentalSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) *
        constantTensorEllipticFactor q hq C D := by
  have hcomm_u := commute_unipotent_constantTensorEllipticFactor q hq C D
  have hcomm_s := (commute_kronecker_constantSemisimpleSolution q hq C D).symm
  calc
    GeneralLinearGroup.kroneckerHom (constantFundamentalSolution q hq C,
        constantFundamentalSolution q hq D)
        = GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
            constantSemisimpleSolution q hq D) *
            GeneralLinearGroup.kroneckerHom (constantUnipotentSolution q hq C,
              constantUnipotentSolution q hq D) := by
          simp only [constantFundamentalSolution_def, ← map_mul, Prod.mk_mul_mk]
    _ = constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) *
          constantTensorEllipticFactor q hq C D *
          constantUnipotentSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) := by
          rw [constantTensorEllipticFactor_def, ← mul_assoc, hcomm_s.eq,
            mul_assoc (GeneralLinearGroup.kroneckerHom _), mul_inv_cancel, mul_one,
            constantUnipotentSolution_kroneckerHom]
    _ = constantFundamentalSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) *
          constantTensorEllipticFactor q hq C D := by
          rw [mul_assoc, hcomm_u.symm.eq, ← mul_assoc, constantFundamentalSolution_def]

/-- The tensor elliptic comparison factor is fixed by `rescale q`. -/
@[simp]
theorem map_rescale_constantTensorEllipticFactor (C : GL m ℂ) (D : GL n ℂ) :
    GeneralLinearGroup.map (rescale q) (constantTensorEllipticFactor q hq C D) =
      constantTensorEllipticFactor q hq C D := by
  have h1 := map_rescale_constantFundamentalSolution q hq (GeneralLinearGroup.kroneckerHom (C, D))
  have h2 : GeneralLinearGroup.map (rescale q)
      (GeneralLinearGroup.kroneckerHom (constantFundamentalSolution q hq C,
        constantFundamentalSolution q hq D)) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) (GeneralLinearGroup.kroneckerHom (C, D)) *
        GeneralLinearGroup.kroneckerHom (constantFundamentalSolution q hq C,
          constantFundamentalSolution q hq D) := by
    simp only [RingHom.map_kroneckerHom, map_rescale_constantFundamentalSolution,
      ← Prod.mk_mul_mk, map_mul]
  rw [kroneckerHom_constantFundamentalSolution] at h2
  simpa only [inv_mul_cancel_left] using
    (GeneralLinearGroup.map (n := (m × n)) (rescale q : 𝓜 →+* 𝓜)).map_inv_mul_eq_self_of_map_eq_mul
      h1 h2

/-- The tensor elliptic comparison factor descends to the elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem constantTensorEllipticFactor_mem_range_map_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL m ℂ) (D : GL n ℂ) :
    constantTensorEllipticFactor q Fact.out C D ∈
      (GeneralLinearGroup.map (n := m × n) (comapQuotientZPowers q).toRingHom).range :=
  (mem_range_map_comapQuotientZPowers_iff q _).2
    (map_rescale_constantTensorEllipticFactor q Fact.out C D)

/-! ### Dual (inverse transpose) comparison -/

/-- `constantUnipotentSolution` commutes with inverse transpose. -/
@[simp]
theorem constantUnipotentSolution_inverseTranspose (C : GL n ℂ) :
    constantUnipotentSolution q hq (GeneralLinearGroup.inverseTranspose C) =
      GeneralLinearGroup.inverseTranspose (constantUnipotentSolution q hq C) := by
  apply Units.ext
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, Matrix.nilpotentLog_transpose,
    Units.log_inv _ (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)]
  rw [Matrix.transpose_neg, Matrix.map_neg _ (map_neg _), Matrix.transpose_map, smul_neg,
    ← Matrix.transpose_smul, ← Matrix.transpose_neg, Matrix.nilpotentExp_transpose]
  simp only [GeneralLinearGroup.coe_inverseTranspose, coe_inv_constantUnipotentSolution]

/-- The elliptic comparison matrix relating `E_{C⁻ᵀ}` and `(E_C)⁻ᵀ`. -/
def constantDualEllipticFactor (C : GL n ℂ) : GL n 𝓜 :=
  (GeneralLinearGroup.inverseTranspose (constantSemisimpleSolution q hq C))⁻¹ *
    constantSemisimpleSolution q hq (GeneralLinearGroup.inverseTranspose C)

/-- Defining formula for `constantDualEllipticFactor`. -/
theorem constantDualEllipticFactor_def (C : GL n ℂ) :
    constantDualEllipticFactor q hq C =
      (GeneralLinearGroup.inverseTranspose (constantSemisimpleSolution q hq C))⁻¹ *
        constantSemisimpleSolution q hq (GeneralLinearGroup.inverseTranspose C) :=
  (rfl)

private theorem coe_constantDualEllipticFactor_eq_scalarOn (C : GL n ℂ) :
    (constantDualEllipticFactor q hq C : Matrix n n 𝓜) =
      (C.semisimplePart : Matrix n n ℂ)ᵀ.scalarOn
        fun μ ↦ qCharOrZero q hq μ * qCharOrZero q hq μ⁻¹ := by
  have hinv_s : ((((C.semisimplePart)⁻¹ : GL n ℂ) : Matrix n n ℂ)ᵀ).scalarOn (qCharOrZero q hq) =
      (C.semisimplePart : Matrix n n ℂ)ᵀ.scalarOn (fun μ ↦ qCharOrZero q hq μ⁻¹) := by
    rw [← Matrix.transpose_scalarOn, GeneralLinearGroup.scalarOn_inv, Matrix.transpose_scalarOn]
  rw [constantDualEllipticFactor_def, Units.val_mul, GeneralLinearGroup.coe_inv_inverseTranspose,
    coe_constantSemisimpleSolution, coe_constantSemisimpleSolution, Matrix.transpose_scalarOn,
    GeneralLinearGroup.semisimplePart_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, hinv_s, ← Matrix.scalarOn_mul]
  rw [Pi.mul_def]

/-- On each generalized `c`-eigenvector of `Cᵀ`, the dual elliptic comparison factor acts by
`qCharEllipticFactorFun q hq c c⁻¹`. -/
theorem coe_constantDualEllipticFactor_mulVec_of_mem_maxGenEigenspace (C : GL n ℂ) {c : ℂˣ}
    {w : n → ℂ} (hw : w ∈ maxGenEigenspace (C : Matrix n n ℂ)ᵀ.mulVecLin (c : ℂ)) :
    (constantDualEllipticFactor q hq C : Matrix n n 𝓜) *ᵥ (algebraMap ℂ 𝓜 ∘ w) =
      qCharEllipticFactorFun q hq c c⁻¹ • (algebraMap ℂ 𝓜 ∘ w) := by
  have hgen := C.maxGenEigenspace_transpose_semisimplePart (c : ℂ)
  rw [coe_constantDualEllipticFactor_eq_scalarOn,
    Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace (iSup_maxGenEigenspace_eq_top _) _
      (hgen.symm ▸ hw)]
  have hval : qCharOrZero q hq (c : ℂ) * qCharOrZero q hq (c : ℂ)⁻¹ =
      qCharEllipticFactorFun q hq c c⁻¹ := by
    rw [← Units.val_inv_eq_inv_val, qCharOrZero_coe, qCharOrZero_coe,
      qCharFun_mul_qCharFun, mul_inv_cancel, qCharFun_one, mul_one]
  rw [hval]

/-- A matrix equals `constantDualEllipticFactor q hq C` if and only if it acts by
`qCharEllipticFactorFun q hq c c⁻¹` on every generalized `c`-eigenvector of `Cᵀ`. -/
theorem eq_constantDualEllipticFactor_iff (C : GL n ℂ) (M : Matrix n n 𝓜) :
    M = (constantDualEllipticFactor q hq C : Matrix n n 𝓜) ↔
      ∀ (c : ℂˣ) (w : n → ℂ),
        w ∈ maxGenEigenspace (C : Matrix n n ℂ)ᵀ.mulVecLin (c : ℂ) →
          M *ᵥ (algebraMap ℂ 𝓜 ∘ w) =
            qCharEllipticFactorFun q hq c c⁻¹ • (algebraMap ℂ 𝓜 ∘ w) := by
  refine ⟨fun h c w hw ↦ h ▸
    coe_constantDualEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C hw, fun h ↦ ?_⟩
  refine Matrix.eq_of_mulVec_comp_eq_of_isUnit ((Matrix.isUnit_transpose _).mpr C.isUnit)
    (iSup_maxGenEigenspace_eq_top _) fun c w hw ↦ ?_
  exact (h c w hw).trans
    (coe_constantDualEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C (c := c) hw).symm

private theorem commute_unipotent_constantDualEllipticFactor (C : GL n ℂ) :
    Commute (constantUnipotentSolution q hq (GeneralLinearGroup.inverseTranspose C))
      (constantDualEllipticFactor q hq C) := by
  apply Units.ext
  have hcomm_log : Commute
      (IsNilpotent.log ((GeneralLinearGroup.inverseTranspose C).unipotentPart : Matrix n n ℂ))
      (C.semisimplePart : Matrix n n ℂ)ᵀ := by
    rw [GeneralLinearGroup.unipotentPart_inverseTranspose,
      GeneralLinearGroup.coe_inverseTranspose, Matrix.nilpotentLog_transpose,
      Units.log_inv _ (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C),
      Matrix.transpose_neg]
    exact (Matrix.commute_transpose_iff.mpr
      (GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).symm).neg_left
  rw [Units.val_mul, Units.val_mul, coe_constantDualEllipticFactor_eq_scalarOn]
  exact (commute_scalarOn_constantUnipotentSolution q hq _ hcomm_log _).symm

/-- The dual elliptic comparison factor commutes with `E_{C⁻ᵀ}`. -/
theorem commute_constantFundamentalSolution_inverseTranspose_constantDualEllipticFactor
    (C : GL n ℂ) :
    Commute (constantFundamentalSolution q hq (GeneralLinearGroup.inverseTranspose C))
      (constantDualEllipticFactor q hq C) := by
  have h1 : Commute (constantSemisimpleSolution q hq (GeneralLinearGroup.inverseTranspose C))
      (constantDualEllipticFactor q hq C) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_constantSemisimpleSolution,
      coe_constantDualEllipticFactor_eq_scalarOn,
      GeneralLinearGroup.semisimplePart_inverseTranspose,
      GeneralLinearGroup.coe_inverseTranspose, ← Matrix.transpose_scalarOn,
      GeneralLinearGroup.scalarOn_inv, Matrix.transpose_scalarOn,
      ← Matrix.scalarOn_mul, ← Matrix.scalarOn_mul, mul_comm]
  exact h1.mul_left (commute_unipotent_constantDualEllipticFactor q hq C)

/-- Dual (inverse transpose) comparison for constant-system fundamental solutions:
`E_{C⁻ᵀ} = (E_C)⁻ᵀ * constantDualEllipticFactor q hq C`. -/
theorem constantFundamentalSolution_inverseTranspose (C : GL n ℂ) :
    constantFundamentalSolution q hq (GeneralLinearGroup.inverseTranspose C) =
      GeneralLinearGroup.inverseTranspose (constantFundamentalSolution q hq C) *
        constantDualEllipticFactor q hq C := by
  have hcomm_u : Commute
      (GeneralLinearGroup.inverseTranspose (constantUnipotentSolution q hq C))
      (constantDualEllipticFactor q hq C) := by
    rw [← constantUnipotentSolution_inverseTranspose]
    exact commute_unipotent_constantDualEllipticFactor q hq C
  rw [constantFundamentalSolution_def, constantFundamentalSolution_def, map_mul,
    constantUnipotentSolution_inverseTranspose, mul_assoc, hcomm_u.eq, ← mul_assoc,
    constantDualEllipticFactor_def, mul_inv_cancel_left]

/-- Inverse-transpose form of the dual comparison for constant-system fundamental solutions. -/
theorem inverseTranspose_constantFundamentalSolution (C : GL n ℂ) :
    GeneralLinearGroup.inverseTranspose (constantFundamentalSolution q hq C) =
      constantFundamentalSolution q hq (GeneralLinearGroup.inverseTranspose C) *
        (constantDualEllipticFactor q hq C)⁻¹ :=
  eq_mul_inv_of_mul_eq (constantFundamentalSolution_inverseTranspose q hq C).symm

/-- The dual elliptic comparison factor is fixed by `rescale q`. -/
@[simp]
theorem map_rescale_constantDualEllipticFactor (C : GL n ℂ) :
    GeneralLinearGroup.map (rescale q) (constantDualEllipticFactor q hq C) =
      constantDualEllipticFactor q hq C := by
  have h1 := map_rescale_constantFundamentalSolution q hq (GeneralLinearGroup.inverseTranspose C)
  have h2 : GeneralLinearGroup.map (rescale q)
      (GeneralLinearGroup.inverseTranspose (constantFundamentalSolution q hq C)) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) (GeneralLinearGroup.inverseTranspose C) *
        GeneralLinearGroup.inverseTranspose (constantFundamentalSolution q hq C) := by
    simp only [GeneralLinearGroup.map_inverseTranspose, map_rescale_constantFundamentalSolution,
      map_mul]
  rw [constantFundamentalSolution_inverseTranspose] at h1
  simpa only [inv_mul_cancel_left] using
    (GeneralLinearGroup.map (n := n) (rescale q : 𝓜 →+* 𝓜)).map_inv_mul_eq_self_of_map_eq_mul
      h2 h1

/-- The dual elliptic comparison factor descends to the elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem constantDualEllipticFactor_mem_range_map_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) :
    constantDualEllipticFactor q Fact.out C ∈
      (GeneralLinearGroup.map (n := n) (comapQuotientZPowers q).toRingHom).range :=
  (mem_range_map_comapQuotientZPowers_iff q _).2
    (map_rescale_constantDualEllipticFactor q Fact.out C)

local notation "𝓔" q => MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)

/-- The elliptic tensor comparison factor descended to `ℂˣ ⧸ Subgroup.zpowers q`. -/
def tensorEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL m ℂ) (D : GL n ℂ) :
    GL (m × n) (𝓔 q) :=
  (constantTensorEllipticFactor_mem_range_map_comapQuotientZPowers q C D).choose

@[simp] theorem map_comapQuotientZPowers_tensorEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL m ℂ) (D : GL n ℂ) :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) (tensorEllipticFactor q C D) =
      constantTensorEllipticFactor q Fact.out C D :=
  (constantTensorEllipticFactor_mem_range_map_comapQuotientZPowers q C D).choose_spec

/-- The pullback to `ℂˣ` characterizes the descended tensor comparison factor. -/
theorem eq_tensorEllipticFactor_iff (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL m ℂ) (D : GL n ℂ) (P : GL (m × n) (𝓔 q)) :
    P = tensorEllipticFactor q C D ↔
      GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P =
        constantTensorEllipticFactor q Fact.out C D := by
  rw [← map_comapQuotientZPowers_tensorEllipticFactor, ← AlgHom.toRingHom_eq_coe,
    (GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective).eq_iff]

/-- The elliptic dual comparison factor descended to `ℂˣ ⧸ Subgroup.zpowers q`. -/
def dualEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) : GL n (𝓔 q) :=
  (constantDualEllipticFactor_mem_range_map_comapQuotientZPowers q C).choose

@[simp] theorem map_comapQuotientZPowers_dualEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL n ℂ) :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) (dualEllipticFactor q C) =
      constantDualEllipticFactor q Fact.out C :=
  (constantDualEllipticFactor_mem_range_map_comapQuotientZPowers q C).choose_spec

/-- The pullback to `ℂˣ` characterizes the descended dual comparison factor. -/
theorem eq_dualEllipticFactor_iff (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL n ℂ) (P : GL n (𝓔 q)) :
    P = dualEllipticFactor q C ↔
      GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P =
        constantDualEllipticFactor q Fact.out C := by
  rw [← map_comapQuotientZPowers_dualEllipticFactor, ← AlgHom.toRingHom_eq_coe,
    (GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective).eq_iff]

end TauCeti.RiemannSurface.MeromorphicFunction
