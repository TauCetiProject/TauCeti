/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.MultiplicativeTheta
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.JordanChevalley
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Exponential.Block
import TauCeti.LinearAlgebra.Matrix.Exponential.JordanChevalley
import TauCeti.LinearAlgebra.Matrix.Exponential.Kronecker
import TauCeti.LinearAlgebra.Matrix.Exponential.Transpose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.Nilpotent.Exp.Basic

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
* equivariance under conjugation (`constantFundamentalSolution_conj`) and compatibility with
  block-diagonal sums (`constantFundamentalSolution_fromBlocksGL`);
* tensor (Kronecker) comparison with the explicit elliptic character factor
  `constantTensorEllipticFactor q hq C D`, which acts on `v ⊗ w` for generalized eigenvectors
  with eigenvalues `c, d` by `qCharEllipticFactorFun q hq c d` and descends to the elliptic
  quotient `ℂˣ ⧸ Subgroup.zpowers q`;
* dual (inverse transpose) comparison with the explicit elliptic character factor
  `constantDualEllipticFactor q hq C`, which acts on generalized `c`-eigenvectors of `Cᵀ` by
  `qCharEllipticFactorFun q hq c c⁻¹` and descends to the elliptic quotient
  `ℂˣ ⧸ Subgroup.zpowers q`.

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

/-! ### Auxiliary character function -/

private def qCharOrZero (c : ℂ) : 𝓜 :=
  if hc : c = 0 then 0 else qCharFun q hq (Units.mk0 c hc)

private theorem qCharOrZero_coe (c : ℂˣ) : qCharOrZero q hq (c : ℂ) = qCharFun q hq c := by
  simp [qCharOrZero, c.ne_zero]

private theorem rescale_qCharOrZero (c : ℂ) :
    rescale q (qCharOrZero q hq c) = algebraMap ℂ 𝓜 c * qCharOrZero q hq c := by
  by_cases hc : c = 0
  · simp [qCharOrZero, hc]
  · simp only [qCharOrZero, hc, ↓reduceDIte, rescale_qCharFun]
    rfl

private theorem isUnit_qCharOrZero_of_hasEigenvalue (C : GL n ℂ) {μ : ℂ}
    (hμ : HasEigenvalue (C : Matrix n n ℂ).mulVecLin μ) : IsUnit (qCharOrZero q hq μ) := by
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    exact hv0 (Matrix.mulVec_injective_of_isUnit C.isUnit
      (by simpa [mem_eigenspace_iff] using hv))
  rw [qCharOrZero, dite_eq_right hμ₀]
  exact (qCharFun_ne_zero q hq (Units.mk0 μ hμ₀)).isUnit

private theorem isNilpotent_log_unipotentPart_map (C : GL n ℂ) :
    IsNilpotent (qLogFun q hq • (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map
      (algebraMap ℂ 𝓜)) :=
  ((IsNilpotent.isNilpotent_log (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)).map
    (algebraMap ℂ 𝓜).mapMatrix).smul (qLogFun q hq)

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
  rw [coe_constantSemisimpleSolution, GeneralLinearGroup.scalarOn_semisimplePart,
    Matrix.eq_scalarOn_iff (iSup_maxGenEigenspace_eq_top _)]
  constructor
  · intro h c v hv
    simpa only [qCharOrZero_coe] using h (c : ℂ) v hv
  · intro h μ v hv
    by_cases hμ : μ = 0
    · subst hμ
      rw [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit C.isUnit),
        Submodule.mem_bot] at hv
      subst hv
      ext i
      simp
    · simpa only [qCharOrZero, hμ, ↓reduceDIte, Units.mk0] using h (Units.mk0 μ hμ) v hv

/-- The semisimple factor for the identity matrix is the identity matrix. -/
@[simp]
theorem constantSemisimpleSolution_one :
    constantSemisimpleSolution q hq (1 : GL n ℂ) = 1 := by
  apply Units.ext
  have hss : IsSemisimple ((1 : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
    rw [Units.val_one, Matrix.mulVecLin_one]; exact isSemisimple_id
  have hq1 : qCharOrZero q hq 1 = 1 := (qCharOrZero_coe q hq 1).trans (qCharFun_one q hq)
  rw [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_eq_self hss,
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
  have hres : ⇑(rescale q : 𝓜 →+* 𝓜) = ⇑(rescale q).toAlgHom := (rfl)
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

/-- The unipotent factor for the identity matrix is the identity matrix. -/
@[simp]
theorem constantUnipotentSolution_one :
    constantUnipotentSolution q hq (1 : GL n ℂ) = 1 := by
  apply Units.ext
  have hss : IsSemisimple ((1 : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
    rw [Units.val_one, Matrix.mulVecLin_one]; exact isSemisimple_id
  have h0 : qLogFun q hq • (0 : Matrix n n 𝓜) = 0 := Matrix.ext fun _ _ ↦ mul_zero _
  rw [coe_constantUnipotentSolution,
    GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple hss,
    Units.val_one, IsNilpotent.log_one, Matrix.map_zero _ (map_zero _), h0,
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
  have hN : IsNilpotent N :=
    (IsNilpotent.isNilpotent_log (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C)).map
      (algebraMap ℂ 𝓜).mapMatrix
  have hmapN : N.map (rescale q : 𝓜 →+* 𝓜) = N := by
    ext i j
    simp [N]
  have hmap_smul : (qLogFun q hq • N).map (rescale q : 𝓜 →+* 𝓜) = N + qLogFun q hq • N := by
    rw [Matrix.map_smul' (rescale q : 𝓜 →+* 𝓜) _ _ (map_mul _), hmapN]
    exact Matrix.ext fun i j ↦ by simp [rescale_qLogFun, add_mul, add_comm]
  have hcomm : Commute N (qLogFun q hq • N) :=
    (Matrix.mul_smul N (qLogFun q hq) N).trans (Matrix.smul_mul (qLogFun q hq) N N).symm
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

/-- The semisimple and unipotent factors of `constantFundamentalSolution` commute. -/
theorem commute_constantSemisimpleSolution_constantUnipotentSolution (C : GL n ℂ) :
    Commute (constantSemisimpleSolution q hq C) (constantUnipotentSolution q hq C) := by
  apply Units.ext
  have h1 : Commute ((constantSemisimpleSolution q hq C : Matrix n n 𝓜))
      ((IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)) := by
    rw [coe_constantSemisimpleSolution]
    exact (Matrix.commute_map_scalarOn
      (GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).symm _).symm
  have h2 : Commute ((constantSemisimpleSolution q hq C : Matrix n n 𝓜))
      (qLogFun q hq • (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)) :=
    (Matrix.mul_smul _ (qLogFun q hq) _).trans <|
      (congrArg (qLogFun q hq • ·) h1.eq).trans (Matrix.smul_mul (qLogFun q hq) _ _).symm
  rw [Units.val_mul, Units.val_mul, coe_constantUnipotentSolution]
  exact h2.nilpotentExp_right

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
    map_rescale_constantUnipotentSolution, mul_assoc,
    ← mul_assoc (constantSemisimpleSolution q hq C), hcomm.eq,
    mul_assoc (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.unipotentPart),
    ← mul_assoc (GeneralLinearGroup.map (algebraMap ℂ 𝓜) C.semisimplePart),
    ← map_mul, GeneralLinearGroup.semisimplePart_mul_unipotentPart]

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
    set M : Matrix n n 𝓜 := ((C : Matrix n n ℂ) - 1).map (algebraMap ℂ 𝓜)
    have hMM : M * M = 0 := by rw [← Matrix.map_mul, ← sq, hC, Matrix.map_zero _ (map_zero _)]
    rw [sq]; refine Matrix.ext fun i j ↦ ?_
    calc ((qLogFun q hq • M) * (qLogFun q hq • M)) i j
        = qLogFun q hq * qLogFun q hq * ∑ k, M i k * M k j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [← Matrix.mul_apply, hMM, Matrix.zero_apply, mul_zero]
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
  have hPm : (P : Matrix n n ℂ).map (algebraMap ℂ 𝓜) = (Pm : Matrix n n 𝓜) := rfl
  set L : Matrix n n 𝓜 := (IsNilpotent.log (C.unipotentPart : Matrix n n ℂ)).map (algebraMap ℂ 𝓜)
  have hsmul : qLogFun q hq • ((Pm : Matrix n n 𝓜) * L * ((Pm⁻¹ : GL n 𝓜) : Matrix n n 𝓜)) =
      (Pm : Matrix n n 𝓜) * (qLogFun q hq • L) * ((Pm⁻¹ : GL n 𝓜) : Matrix n n 𝓜) :=
    (Matrix.smul_mul (qLogFun q hq) ((Pm : Matrix n n 𝓜) * L) _).symm.trans <|
      congrArg (· * ((Pm⁻¹ : GL n 𝓜) : Matrix n n 𝓜)) (Matrix.mul_smul (Pm : Matrix n n 𝓜) _ L).symm
  rw [hPm, hinv, hsmul, Units.exp_conj Pm, Units.val_mul, Units.val_mul,
    coe_constantUnipotentSolution]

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
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.fromBlocks_smul,
    (Matrix.ext fun _ _ ↦ mul_zero _ : qLogFun q hq • (0 : Matrix m n 𝓜) = 0),
    (Matrix.ext fun _ _ ↦ mul_zero _ : qLogFun q hq • (0 : Matrix n m 𝓜) = 0),
    IsNilpotent.exp_fromBlocks_diagonal hlogC hlogD, TauCeti.coe_fromBlocksGL,
    coe_constantUnipotentSolution, coe_constantUnipotentSolution]

/-- `constantFundamentalSolution` is computed blockwise on block-diagonal matrices. -/
@[simp]
theorem constantFundamentalSolution_fromBlocksGL (C : GL m ℂ) (D : GL n ℂ) :
    constantFundamentalSolution q hq (TauCeti.fromBlocksGL (C, D)) =
      TauCeti.fromBlocksGL (constantFundamentalSolution q hq C,
        constantFundamentalSolution q hq D) := by
  simp only [constantFundamentalSolution_def, constantSemisimpleSolution_fromBlocksGL,
    constantUnipotentSolution_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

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
  have hdist (L : Matrix m m 𝓜) (R : Matrix n n 𝓜) :
      qLogFun q hq • (L ⊗ₖ (1 : Matrix n n 𝓜) + (1 : Matrix m m 𝓜) ⊗ₖ R) =
        (qLogFun q hq • L) ⊗ₖ (1 : Matrix n n 𝓜) + (1 : Matrix m m 𝓜) ⊗ₖ (qLogFun q hq • R) :=
    Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ by
      simp [Matrix.kroneckerMap_apply, mul_add, mul_left_comm, mul_assoc]
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_kroneckerHom,
    GeneralLinearGroup.coe_kroneckerHom, Matrix.nilpotentLog_kronecker hC hD,
    Matrix.map_add _ (map_add _), Matrix.map_kronecker, Matrix.map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    hdist, Matrix.nilpotentExp_kronecker_one_add_one_kronecker hlogC hlogD,
    GeneralLinearGroup.coe_kroneckerHom, coe_constantUnipotentSolution,
    coe_constantUnipotentSolution]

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
  have hv_s : (C.semisimplePart : Matrix m m ℂ) *ᵥ v = (c : ℂ) • v :=
    mem_eigenspace_iff.mp <| (isFinitelySemisimple_iff_isSemisimple.mpr
      (GeneralLinearGroup.isSemisimple_semisimplePart C)).maxGenEigenspace_eq_eigenspace (c : ℂ) ▸
      ((GeneralLinearGroup.maxGenEigenspace_semisimplePart C _).symm ▸ hv)
  have hw_s : (D.semisimplePart : Matrix n n ℂ) *ᵥ w = (d : ℂ) • w :=
    mem_eigenspace_iff.mp <| (isFinitelySemisimple_iff_isSemisimple.mpr
      (GeneralLinearGroup.isSemisimple_semisimplePart D)).maxGenEigenspace_eq_eigenspace (d : ℂ) ▸
      ((GeneralLinearGroup.maxGenEigenspace_semisimplePart D _).symm ▸ hw)
  have hkr : ((constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) :
      Matrix (m × n) (m × n) 𝓜)) *ᵥ (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
        qCharFun q hq (c * d) • fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2) := by
    rw [coe_constantSemisimpleSolution, GeneralLinearGroup.semisimplePart_kroneckerHom,
      GeneralLinearGroup.coe_kroneckerHom, ← qCharOrZero_coe q hq (c * d), Units.val_mul]
    exact Matrix.scalarOn_kronecker_mulVec (iSup_maxGenEigenspace_eq_top _) _ hv_s hw_s
  have hinv : (((constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))⁻¹ :
      GL (m × n) 𝓜) : Matrix (m × n) (m × n) 𝓜) *ᵥ
        (fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2)) =
          (qCharFun q hq (c * d))⁻¹ • fun p : m × n ↦ algebraMap ℂ 𝓜 (v p.1 * w p.2) := by
    have h := congrArg (fun u ↦ (qCharFun q hq (c * d))⁻¹ •
      ((((constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)))⁻¹ :
        GL (m × n) 𝓜) : Matrix (m × n) (m × n) 𝓜) *ᵥ u)) hkr
    simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_smul, smul_smul, inv_mul_cancel₀ (qCharFun_ne_zero q hq (c * d)), one_smul]
      using h.symm
  rw [constantTensorEllipticFactor_def, Units.val_mul, ← mulVec_mulVec, hinv, mulVec_smul,
    GeneralLinearGroup.coe_kroneckerHom, coe_constantSemisimpleSolution,
    coe_constantSemisimpleSolution,
    Matrix.kronecker_scalarOn_mulVec (iSup_maxGenEigenspace_eq_top _)
      (iSup_maxGenEigenspace_eq_top _) _ _
      ((GeneralLinearGroup.maxGenEigenspace_semisimplePart C _).symm ▸ hv)
      ((GeneralLinearGroup.maxGenEigenspace_semisimplePart D _).symm ▸ hw),
    qCharOrZero_coe, qCharOrZero_coe, smul_smul, qCharEllipticFactorFun_def, div_eq_inv_mul]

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
  refine Matrix.eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top
    (iSup_maxGenEigenspace_eq_top (C : Matrix m m ℂ).mulVecLin)
    (iSup_maxGenEigenspace_eq_top (D : Matrix n n ℂ).mulVecLin) fun μ ν v hv w hw ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    rw [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit C.isUnit),
      Submodule.mem_bot] at hv
    subst hv
    funext p
    simp [mulVec, dotProduct]
  by_cases hν : ν = 0
  · subst hν
    rw [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit D.isUnit),
      Submodule.mem_bot] at hw
    subst hw
    funext p
    simp [mulVec, dotProduct]
  exact (h (Units.mk0 μ hμ) (Units.mk0 ν hν) v w hv hw).trans
    (coe_constantTensorEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C D
      (c := Units.mk0 μ hμ) (d := Units.mk0 ν hν) hv hw).symm

private theorem commute_kronecker_constantSemisimpleSolution (C : GL m ℂ) (D : GL n ℂ) :
    Commute
      (GeneralLinearGroup.kroneckerHom (constantSemisimpleSolution q hq C,
        constantSemisimpleSolution q hq D))
      (constantSemisimpleSolution q hq (GeneralLinearGroup.kroneckerHom (C, D))) := by
  apply Units.ext
  refine Matrix.eq_of_mulVec_kronecker_eq_of_iSup_maxGenEigenspace_eq_top
    (iSup_maxGenEigenspace_eq_top (C.semisimplePart : Matrix m m ℂ).mulVecLin)
    (iSup_maxGenEigenspace_eq_top (D.semisimplePart : Matrix n n ℂ).mulVecLin)
    fun μ ν v hv w hw ↦ ?_
  have hvs : (C.semisimplePart : Matrix m m ℂ) *ᵥ v = μ • v := mem_eigenspace_iff.mp
    ((isFinitelySemisimple_iff_isSemisimple.mpr
      (GeneralLinearGroup.isSemisimple_semisimplePart C)).maxGenEigenspace_eq_eigenspace μ ▸ hv)
  have hws : (D.semisimplePart : Matrix n n ℂ) *ᵥ w = ν • w := mem_eigenspace_iff.mp
    ((isFinitelySemisimple_iff_isSemisimple.mpr
      (GeneralLinearGroup.isSemisimple_semisimplePart D)).maxGenEigenspace_eq_eigenspace ν ▸ hw)
  have h1 := Matrix.kronecker_scalarOn_mulVec (iSup_maxGenEigenspace_eq_top _)
    (iSup_maxGenEigenspace_eq_top _) (qCharOrZero q hq) (qCharOrZero q hq) hv hw
  have h2 := Matrix.scalarOn_kronecker_mulVec
    (iSup_maxGenEigenspace_eq_top
      (C.semisimplePart ⊗ₖ D.semisimplePart : Matrix (m × n) (m × n) ℂ).mulVecLin)
    (qCharOrZero q hq) hvs hws
  simp only [Units.val_mul, GeneralLinearGroup.coe_kroneckerHom, coe_constantSemisimpleSolution,
    GeneralLinearGroup.semisimplePart_kroneckerHom]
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
    rw [constantUnipotentSolution_kroneckerHom, Commute, SemiconjBy, ← map_mul, ← map_mul,
      Prod.mk_mul_mk, Prod.mk_mul_mk,
      (commute_constantSemisimpleSolution_constantUnipotentSolution q hq C).symm.eq,
      (commute_constantSemisimpleSolution_constantUnipotentSolution q hq D).symm.eq]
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
    rw [GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
      ← GeneralLinearGroup.map_eq_unitsMap, ← GeneralLinearGroup.map_eq_unitsMap,
      map_rescale_constantFundamentalSolution, map_rescale_constantFundamentalSolution,
      ← Prod.mk_mul_mk, map_mul]
    congr 1
    rw [GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_eq_unitsMap,
      GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom]
  rw [kroneckerHom_constantFundamentalSolution, map_mul, h1, mul_assoc] at h2
  exact mul_left_cancel (mul_left_cancel h2)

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
  have hlog_inv : IsNilpotent.log ((((C.unipotentPart)⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
      -IsNilpotent.log (C.unipotentPart : Matrix n n ℂ) := by
    simpa only [_root_.zpow_neg_one, neg_one_zsmul] using
      Units.log_zpow C.unipotentPart (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C) (-1)
  rw [coe_constantUnipotentSolution, GeneralLinearGroup.unipotentPart_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, Matrix.nilpotentLog_transpose, hlog_inv,
    Matrix.transpose_neg, Matrix.map_neg _ (map_neg _), Matrix.transpose_map, smul_neg,
    ← Matrix.transpose_smul, ← Matrix.transpose_neg, Matrix.nilpotentExp_transpose,
    GeneralLinearGroup.coe_inverseTranspose, constantUnipotentSolution,
    TauCeti.coe_inv_nilpotentExpUnit]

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
  rfl

/-- On each generalized `c`-eigenvector of `Cᵀ`, the dual elliptic comparison factor acts by
`qCharEllipticFactorFun q hq c c⁻¹`. -/
theorem coe_constantDualEllipticFactor_mulVec_of_mem_maxGenEigenspace (C : GL n ℂ) {c : ℂˣ}
    {w : n → ℂ} (hw : w ∈ maxGenEigenspace (C : Matrix n n ℂ)ᵀ.mulVecLin (c : ℂ)) :
    (constantDualEllipticFactor q hq C : Matrix n n 𝓜) *ᵥ (algebraMap ℂ 𝓜 ∘ w) =
      qCharEllipticFactorFun q hq c c⁻¹ • (algebraMap ℂ 𝓜 ∘ w) := by
  have hgen : maxGenEigenspace (C.semisimplePart : Matrix n n ℂ)ᵀ.mulVecLin (c : ℂ) =
      maxGenEigenspace (C : Matrix n n ℂ)ᵀ.mulVecLin (c : ℂ) := by
    have h1 : (C.semisimplePart : Matrix n n ℂ)ᵀ =
        ((((GeneralLinearGroup.inverseTranspose C).semisimplePart)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
      rw [GeneralLinearGroup.semisimplePart_inverseTranspose,
        GeneralLinearGroup.coe_inv_inverseTranspose]
    have h2 : (C : Matrix n n ℂ)ᵀ =
        (((GeneralLinearGroup.inverseTranspose C)⁻¹ : GL n ℂ) : Matrix n n ℂ) :=
      (GeneralLinearGroup.coe_inv_inverseTranspose C).symm
    rw [h1, h2, maxGenEigenspace, maxGenEigenspace, ← GeneralLinearGroup.coe_toLin,
      ← GeneralLinearGroup.coe_toLin, map_inv, map_inv, ← inv_inv (c : ℂ),
      LinearMap.GeneralLinearGroup.genEigenspace_inv,
      LinearMap.GeneralLinearGroup.genEigenspace_inv,
      GeneralLinearGroup.coe_toLin, GeneralLinearGroup.coe_toLin]
    exact GeneralLinearGroup.maxGenEigenspace_semisimplePart _ _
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
  refine Matrix.eq_of_mulVec_comp_eq_of_iSup_maxGenEigenspace_eq_top
    (iSup_maxGenEigenspace_eq_top (C : Matrix n n ℂ)ᵀ.mulVecLin) fun μ w hw ↦ ?_
  by_cases hμ : μ = 0
  · subst hμ
    have hdet : IsUnit (C : Matrix n n ℂ)ᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr <| by
        simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp C.isUnit
    rw [maxGenEigenspace_zero_eq_bot_of_injective (Matrix.mulVec_injective_of_isUnit hdet),
      Submodule.mem_bot] at hw
    subst hw
    funext i
    simp [mulVec, dotProduct]
  exact (h (Units.mk0 μ hμ) w hw).trans
    (coe_constantDualEllipticFactor_mulVec_of_mem_maxGenEigenspace q hq C
      (c := Units.mk0 μ hμ) hw).symm

private theorem commute_unipotent_constantDualEllipticFactor (C : GL n ℂ) :
    Commute (constantUnipotentSolution q hq (GeneralLinearGroup.inverseTranspose C))
      (constantDualEllipticFactor q hq C) := by
  apply Units.ext
  have hcomm_log : Commute
      (IsNilpotent.log ((GeneralLinearGroup.inverseTranspose C).unipotentPart : Matrix n n ℂ))
      (C.semisimplePart : Matrix n n ℂ)ᵀ := by
    have hlog_inv : IsNilpotent.log ((((C.unipotentPart)⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
        -IsNilpotent.log (C.unipotentPart : Matrix n n ℂ) := by
      simpa only [_root_.zpow_neg_one, neg_one_zsmul] using
        Units.log_zpow C.unipotentPart
          (GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C) (-1)
    rw [GeneralLinearGroup.unipotentPart_inverseTranspose,
      GeneralLinearGroup.coe_inverseTranspose, Matrix.nilpotentLog_transpose, hlog_inv,
      Matrix.transpose_neg]
    exact (Matrix.commute_transpose_iff.mpr
      (GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).symm).neg_left
  have h1 : Commute
      ((IsNilpotent.log ((GeneralLinearGroup.inverseTranspose C).unipotentPart : Matrix n n ℂ)).map
        (algebraMap ℂ 𝓜))
      (constantDualEllipticFactor q hq C : Matrix n n 𝓜) := by
    rw [coe_constantDualEllipticFactor_eq_scalarOn]
    exact Matrix.commute_map_scalarOn hcomm_log _
  have h2 : Commute
      (constantDualEllipticFactor q hq C : Matrix n n 𝓜)
      (qLogFun q hq • (IsNilpotent.log
        ((GeneralLinearGroup.inverseTranspose C).unipotentPart : Matrix n n ℂ)).map
        (algebraMap ℂ 𝓜)) :=
    (Matrix.mul_smul _ (qLogFun q hq) _).trans <|
      (congrArg (qLogFun q hq • ·) h1.symm.eq).trans (Matrix.smul_mul (qLogFun q hq) _ _).symm
  rw [Units.val_mul, Units.val_mul, coe_constantUnipotentSolution]
  exact h2.nilpotentExp_right.symm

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
    rw [GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose,
      ← GeneralLinearGroup.map_eq_unitsMap, map_rescale_constantFundamentalSolution, map_mul,
      GeneralLinearGroup.map_eq_unitsMap, ← GeneralLinearGroup.map_inverseTranspose,
      ← GeneralLinearGroup.map_eq_unitsMap]
  rw [constantFundamentalSolution_inverseTranspose, map_mul, h2, mul_assoc] at h1
  exact mul_left_cancel (mul_left_cancel h1)

/-- The dual elliptic comparison factor descends to the elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem constantDualEllipticFactor_mem_range_map_comapQuotientZPowers
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) :
    constantDualEllipticFactor q Fact.out C ∈
      (GeneralLinearGroup.map (n := n) (comapQuotientZPowers q).toRingHom).range :=
  (mem_range_map_comapQuotientZPowers_iff q _).2
    (map_rescale_constantDualEllipticFactor q Fact.out C)

end TauCeti.RiemannSurface.MeromorphicFunction
