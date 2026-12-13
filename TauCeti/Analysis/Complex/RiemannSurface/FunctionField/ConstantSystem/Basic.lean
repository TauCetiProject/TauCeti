/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.MultiplicativeTheta
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Fundamental solutions of constant q-difference systems

For an invertible constant matrix `C ∈ GLₙ(ℂ)` and a contracting shift `q : ℂˣ` (`‖q‖ < 1`), let
`C = Cₛ Cᵤ` be the multiplicative Jordan decomposition in `GLₙ(ℂ)`. Evaluating the `q`-character
`e_μ` on the `μ`-generalized eigenspace of `Cₛ` (equivalently of `C`) produces a diagonalizable
meromorphic matrix `semisimpleFundamental q hq C`, while the finite nilpotent matrix exponential
`exp(ℓ_q log Cᵤ)` yields `unipotentFundamental q hq C`. Their commuting product

`constantFundamental q hq C = semisimpleFundamental q hq C * unipotentFundamental q hq C`

lies in `GLₙ(MeromorphicFunction ℂˣ)` and solves the constant `q`-difference system
`σ_q E_C = C E_C`.

This file constructs `semisimpleFundamental`, `unipotentFundamental`, and `constantFundamental`
from the matrix Jordan factors `Matrix.GeneralLinearGroup.semisimplePart` and
`Matrix.GeneralLinearGroup.unipotentPart`, and proves the fundamental `q`-difference equation,
special cases (identity, scalar, semisimple, unipotent, and square-zero unipotent matrices), and
conjugacy covariance.

## Main definitions

* `TauCeti.RiemannSurface.MeromorphicFunction.semisimpleFundamental`: the semisimple factor
  acting by `e_μ` on the generalized `μ`-eigenspace of `C`.
* `TauCeti.RiemannSurface.MeromorphicFunction.unipotentFundamental`: the unipotent factor
  `exp(ℓ_q log Cᵤ)`.
* `TauCeti.RiemannSurface.MeromorphicFunction.constantFundamental`: the fundamental solution `E_C`.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier 50 (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. 36
  (2003), §1.2.
-/

public noncomputable section

open Matrix

open Matrix.GeneralLinearGroup (semisimplePart unipotentPart)

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "ι" => algebraMap ℂ 𝓜

/-! ### Construction of `E_C = E_{Cₛ} E_{Cᵤ}` -/

section Core

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
include hq

private def qCharOrOne (μ : ℂ) : 𝓜 :=
  if h : μ = 0 then 1 else qCharFun q hq (Units.mk0 μ h)

private theorem qCharOrOne_ne_zero (μ : ℂ) : qCharOrOne q hq μ ≠ 0 := by
  by_cases h : μ = 0
  · simp [qCharOrOne, h]
  · simp [qCharOrOne, h, qCharFun_ne_zero]

private theorem qCharOrOne_of_ne_zero {μ : ℂ} (hμ : μ ≠ 0) :
    qCharOrOne q hq μ = qCharFun q hq (Units.mk0 μ hμ) := by
  simp [qCharOrOne, hμ]

variable {n : Type*} [Fintype n] [DecidableEq n] (C : GL n ℂ)

/-- The semisimple factor `E_{Cₛ}` of the constant fundamental solution: on the generalized
`μ`-eigenspace of `C`, it acts by multiplication by `qCharFun q hq μ`. -/
def semisimpleFundamental : GL n 𝓜 :=
  Matrix.scalarOnGL (C : Matrix n n ℂ)
    (Module.End.iSup_maxGenEigenspace_eq_top _)
    (qCharOrOne q hq)
    fun μ _ ↦ (qCharOrOne_ne_zero q hq μ).isUnit

/-- The unipotent factor `E_{Cᵤ} = exp(ℓ_q log Cᵤ)` of the constant fundamental solution. -/
def unipotentFundamental : GL n 𝓜 :=
  expSMulHom 𝓜 (GeneralLinearGroup.isNilpotent_map_log_unipotentPart C ι)
    (Multiplicative.ofAdd (qLogFun q hq))

/-- The fundamental solution `E_C = E_{Cₛ} E_{Cᵤ}` of the constant `q`-difference system
`σ_q Y = C Y`. -/
def constantFundamental : GL n 𝓜 :=
  semisimpleFundamental q hq C * unipotentFundamental q hq C

/-- Defining factorization of `constantFundamental` into its semisimple and unipotent factors. -/
theorem constantFundamental_def :
    constantFundamental q hq C = semisimpleFundamental q hq C * unipotentFundamental q hq C :=
  (rfl)

/-- On the generalized `μ`-eigenspace of `C` (`μ ≠ 0`), `semisimpleFundamental q hq C` acts as
multiplication by the `q`-character `qCharFun q hq μ`. -/
theorem semisimpleFundamental_mulVec_of_mem_maxGenEigenspace {μ : ℂ} (hμ : μ ≠ 0) {v : n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (C : Matrix n n ℂ).mulVecLin μ) :
    (semisimpleFundamental q hq C : Matrix n n 𝓜) *ᵥ (ι ∘ v) =
      qCharFun q hq (Units.mk0 μ hμ) • (ι ∘ v) := by
  rw [semisimpleFundamental, Matrix.coe_scalarOnGL]
  simpa [qCharOrOne_of_ne_zero q hq hμ] using
    Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top _)
      (qCharOrOne q hq) hv

/-- Matrix formula for `semisimpleFundamental q hq C` as `C.scalarOn` applied to the
`q`-character `qCharFun`. -/
theorem coe_semisimpleFundamental :
    (semisimpleFundamental q hq C : Matrix n n 𝓜) =
      (C : Matrix n n ℂ).scalarOn
        (fun μ ↦ if h : μ = 0 then 1 else qCharFun q hq (Units.mk0 μ h)) :=
  Matrix.coe_scalarOnGL _ _ _ _

/-- Matrix formula for `(semisimpleFundamental q hq C)⁻¹` as `C.scalarOn` applied to the
inverse `q`-character. -/
theorem coe_inv_semisimpleFundamental :
    (((semisimpleFundamental q hq C)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      (C : Matrix n n ℂ).scalarOn
        (fun μ ↦ if h : μ = 0 then 1 else (qCharFun q hq (Units.mk0 μ h))⁻¹) := by
  rw [semisimpleFundamental, Matrix.coe_inv_scalarOnGL]
  congr 1
  ext μ
  rw [Ring.inverse_eq_inv]
  by_cases h : μ = 0 <;> simp [qCharOrOne, h]

/-- Matrix formula `E_{Cᵤ} = exp(ℓ_q log Cᵤ)` for `unipotentFundamental q hq C`. -/
theorem coe_unipotentFundamental :
    (unipotentFundamental q hq C : Matrix n n 𝓜) =
      IsNilpotent.exp (Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) :=
  by rw [unipotentFundamental, coe_expSMulHom, toAdd_ofAdd,
    Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]

/-- Matrix formula `E_{Cᵤ}⁻¹ = exp(-ℓ_q log Cᵤ)` for the inverse of `unipotentFundamental q hq C`.
-/
theorem coe_inv_unipotentFundamental :
    (((unipotentFundamental q hq C)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      IsNilpotent.exp (-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι)) :=
  by rw [unipotentFundamental, expSMulHom_apply, coe_inv_nilpotentExpUnit,
    toAdd_ofAdd, Matrix.smul_eq_diagonal_mul, Matrix.scalar_apply]

/-- The semisimple and unipotent factors of `constantFundamental` commute. -/
theorem commute_semisimpleFundamental_unipotentFundamental :
    Commute (semisimpleFundamental q hq C) (unipotentFundamental q hq C) := by
  apply Units.ext
  have hnil := GeneralLinearGroup.isNilpotent_scalar_mul_map_log_unipotentPart C ι (qLogFun q hq)
  obtain ⟨k, hk⟩ := hnil
  rw [Units.val_mul, Units.val_mul, semisimpleFundamental, Matrix.coe_scalarOnGL,
    coe_unipotentFundamental, IsNilpotent.exp_eq_sum hk]
  apply Commute.sum_right
  intro i _
  have hcomm_log : Commute ((C : Matrix n n ℂ).scalarOn (qCharOrOne q hq))
      ((IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) := by
    rw [← Matrix.scalarOn_semisimplePart]
    exact (Matrix.commute_map_scalarOn
      (GeneralLinearGroup.commute_semisimplePart_log_unipotentPart C).symm (qCharOrOne q hq)).symm
  have hcomm_sc : Commute ((C : Matrix n n ℂ).scalarOn (qCharOrOne q hq))
      (Matrix.scalar n (qLogFun q hq)) :=
    (Matrix.scalar_commute (qLogFun q hq) (fun _ ↦ Commute.all _ _) _).symm
  exact ((hcomm_sc.mul_right hcomm_log).pow_right i).smul_right _

/-- The `q`-difference equation `σ_q E_{Cₛ} = Cₛ E_{Cₛ}` of the semisimple factor. -/
theorem map_rescale_semisimpleFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (semisimpleFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι (semisimplePart C) * semisimpleFundamental q hq C := by
  apply Units.ext
  rw [Units.val_mul, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply,
    semisimpleFundamental, Matrix.coe_scalarOnGL, ← Matrix.scalarOn_semisimplePart]
  have hcoe : (⇑(rescale q).toRingHom : 𝓜 → 𝓜) = (rescale q).toAlgHom := by
    rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toAlgHom]
  rw [hcoe, Matrix.map_scalarOn]
  have hcongr : (semisimplePart C : Matrix n n ℂ).scalarOn
      ((rescale q).toAlgHom ∘ qCharOrOne q hq) =
      (semisimplePart C : Matrix n n ℂ).scalarOn ((ι : ℂ → 𝓜) * qCharOrOne q hq) := by
    refine Matrix.scalarOn_congr fun μ hμ ↦ ?_
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
      exact hv0 ((Matrix.GeneralLinearGroup.toLin (semisimplePart C)).toLinearEquiv.injective
        (by simpa [Matrix.GeneralLinearGroup.coe_toLin] using hv))
    rw [Function.comp_apply, AlgEquiv.coe_toAlgHom, Pi.mul_apply, qCharOrOne_of_ne_zero q hq hμ0,
      rescale_qCharFun, Units.val_mk0]
  rw [hcongr, Matrix.scalarOn_mul (semisimplePart C : Matrix n n ℂ) (ι : ℂ → 𝓜) (qCharOrOne q hq),
    Matrix.scalarOn_algebraMap_of_isSemisimple (Module.End.iSup_maxGenEigenspace_eq_top _)
      (GeneralLinearGroup.isSemisimple_semisimplePart C)]

/-- The `q`-difference equation `σ_q E_{Cᵤ} = Cᵤ E_{Cᵤ}` of the unipotent factor. -/
theorem map_rescale_unipotentFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (unipotentFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι (unipotentPart C) * unipotentFundamental q hq C := by
  let L : Matrix n n 𝓜 := (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι
  let σ := (rescale q).toRingHom
  have hL : IsNilpotent L := GeneralLinearGroup.isNilpotent_map_log_unipotentPart C ι
  have hfix : σ.mapMatrix L = L := by
    ext i j
    simp [σ, L]
  have hsmul (r : 𝓜) (M : Matrix n n 𝓜) : σ.mapMatrix (r • M) = σ r • σ.mapMatrix M :=
    Matrix.map_smul' σ r M (map_mul σ)
  have hcurve := map_expSMulHom 𝓜 hL σ.mapMatrix σ hsmul
    (Multiplicative.ofAdd (qLogFun q hq))
  have hone : expSMulHom 𝓜 hL (Multiplicative.ofAdd 1) =
      GeneralLinearGroup.map ι (unipotentPart C) := by
    rw [expSMulHom_ofAdd_one]
    apply Units.ext
    have hu := GeneralLinearGroup.isNilpotent_unipotentPart_sub_one C
    simpa only [coe_nilpotentExpUnit, GeneralLinearGroup.val_map_apply, IsNilpotent.exp_log hu,
      RingHom.mapMatrix_apply, L] using
      (IsNilpotent.map_exp (IsNilpotent.isNilpotent_log hu) (ι).mapMatrix).symm
  have hparam : σ (qLogFun q hq) = 1 + qLogFun q hq := by
    dsimp only [σ]
    rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, rescale_qLogFun, add_comm]
  rw [unipotentFundamental, GeneralLinearGroup.map_eq_unitsMap]
  calc
    _ = expSMulHom 𝓜 hL (Multiplicative.ofAdd (1 + qLogFun q hq)) := by
      apply Units.ext
      simpa only [Units.coe_map, RingHom.coe_toMonoidHom, MonoidHom.coe_ofClass, coe_expSMulHom,
        toAdd_ofAdd, hfix, hparam] using congrArg Units.val hcurve
    _ = _ := by
      rw [ofAdd_add, map_mul, hone]

/-- Fundamental `q`-difference equation: `rescale q (constantFundamental q hq C) =
map (algebraMap ℂ 𝓜) C * constantFundamental q hq C`. -/
theorem map_rescale_constantFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (constantFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι C * constantFundamental q hq C := by
  have hcomm : Commute (semisimpleFundamental q hq C)
      (Matrix.GeneralLinearGroup.map ι (unipotentPart C)) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, semisimpleFundamental, Matrix.coe_scalarOnGL,
      GeneralLinearGroup.val_map_apply, ← Matrix.scalarOn_semisimplePart]
    have hc : Commute (unipotentPart C : Matrix n n ℂ) (semisimplePart C : Matrix n n ℂ) :=
      (GeneralLinearGroup.commute_semisimplePart_unipotentPart C).symm.map (Units.coeHom _)
    exact (Matrix.commute_map_scalarOn hc (qCharOrOne q hq)).symm
  rw [constantFundamental_def, map_mul, map_rescale_semisimpleFundamental,
    map_rescale_unipotentFundamental, mul_assoc, ← mul_assoc (semisimpleFundamental q hq C),
    hcomm.eq, mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.map ι _), ← map_mul,
    GeneralLinearGroup.semisimplePart_mul_unipotentPart]

end Core

/-! ### Special cases -/

section SpecialCases

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {n : Type*} [Fintype n] [DecidableEq n]
include hq

/-- On a semisimple matrix `C`, `unipotentFundamental q hq C = 1`. -/
theorem unipotentFundamental_of_isSemisimple {C : GL n ℂ}
    (hC : Module.End.IsSemisimple (C : Matrix n n ℂ).mulVecLin) :
    unipotentFundamental q hq C = 1 := by
  apply Units.ext
  rw [coe_unipotentFundamental, GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple hC,
    Units.val_one, IsNilpotent.log_one]
  simp [Matrix.map_zero (f := ι) (map_zero ι)]

/-- On a semisimple matrix `C`, `constantFundamental q hq C = semisimpleFundamental q hq C`. -/
theorem constantFundamental_of_isSemisimple {C : GL n ℂ}
    (hC : Module.End.IsSemisimple (C : Matrix n n ℂ).mulVecLin) :
    constantFundamental q hq C = semisimpleFundamental q hq C := by
  rw [constantFundamental_def, unipotentFundamental_of_isSemisimple q hq hC, mul_one]

/-- On a unipotent matrix `C`, `semisimpleFundamental q hq C = 1`. -/
theorem semisimpleFundamental_of_isUnipotent {C : GL n ℂ}
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) :
    semisimpleFundamental q hq C = 1 := by
  apply Units.ext
  rw [semisimpleFundamental, Matrix.coe_scalarOnGL, ← Matrix.scalarOn_semisimplePart,
    GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent hC, Units.val_one, Units.val_one,
    ← map_one (Matrix.scalar n), Matrix.scalarOn_scalar,
    qCharOrOne_of_ne_zero q hq one_ne_zero, Units.mk0_one, qCharFun_one, map_one]

/-- On a unipotent matrix `C`, `constantFundamental q hq C = unipotentFundamental q hq C`. -/
theorem constantFundamental_of_isUnipotent {C : GL n ℂ}
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) :
    constantFundamental q hq C = unipotentFundamental q hq C := by
  rw [constantFundamental_def, semisimpleFundamental_of_isUnipotent q hq hC, one_mul]

/-- Explicit finite-sum exponential formula for `unipotentFundamental q hq C` when
`(Cᵤ - I) ^ m = 0`. -/
theorem coe_unipotentFundamental_of_pow_sub_one_eq_zero {C : GL n ℂ} {m : ℕ}
    (hm : ((unipotentPart C : Matrix n n ℂ) - 1) ^ m = 0) :
    (unipotentFundamental q hq C : Matrix n n 𝓜) =
      ∑ k ∈ Finset.range m,
        (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
          (IsNilpotent.log (unipotentPart C : Matrix n n ℂ) ^ k).map ι := by
  have hlog : (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)) ^ m = 0 :=
    IsNilpotent.pow_log_eq_zero hm
  have hcomm : Commute (Matrix.scalar n (qLogFun q hq))
      ((IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) :=
    Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _
  have hterm (k : ℕ) : (Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) ^ k =
      Matrix.scalar n (qLogFun q hq ^ k) *
        (IsNilpotent.log (unipotentPart C : Matrix n n ℂ) ^ k).map ι := by
    rw [hcomm.mul_pow, ← map_pow (Matrix.scalar n), ← RingHom.mapMatrix_apply, ← map_pow,
      RingHom.mapMatrix_apply]
  have hpow : (Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) ^ m = 0 := by
    rw [hterm m, hlog]; simp [Matrix.map_zero (f := ι) (map_zero ι)]
  rw [coe_unipotentFundamental, IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqsmul : ∀ (c : ℚ) (M : Matrix n n 𝓜), c • M = (algebraMap ℚ 𝓜 c) • M := fun c M ↦ by
    ext i j; simp [Rat.smul_def]
  rw [hterm k, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, hqsmul, smul_smul,
    mul_comm _ (qLogFun q hq ^ k)]
  congr 1; simp [map_inv₀, map_natCast]

/-- Explicit finite-sum exponential formula for a unipotent matrix `C` with `(C - I)^m = 0`. -/
theorem coe_constantFundamental_of_pow_sub_one_eq_zero {C : GL n ℂ} {m : ℕ}
    (hm : ((C : Matrix n n ℂ) - 1) ^ m = 0) :
    (constantFundamental q hq C : Matrix n n 𝓜) =
      ∑ k ∈ Finset.range m,
        (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
          (IsNilpotent.log (C : Matrix n n ℂ) ^ k).map ι := by
  have hnil : IsNilpotent ((C : Matrix n n ℂ) - 1) := ⟨m, hm⟩
  have hu : unipotentPart C = C := GeneralLinearGroup.unipotentPart_eq_self hnil
  rw [constantFundamental_of_isUnipotent q hq hnil,
    coe_unipotentFundamental_of_pow_sub_one_eq_zero q hq (by rwa [hu]), hu]

@[simp]
theorem semisimpleFundamental_one :
    semisimpleFundamental q hq (1 : GL n ℂ) = 1 :=
  semisimpleFundamental_of_isUnipotent q hq (by simp)

@[simp]
theorem unipotentFundamental_one :
    unipotentFundamental q hq (1 : GL n ℂ) = 1 :=
  unipotentFundamental_of_isSemisimple q hq <| by
    rw [Units.val_one, Matrix.mulVecLin_one]
    exact Module.End.isSemisimple_id

@[simp]
theorem constantFundamental_one :
    constantFundamental q hq (1 : GL n ℂ) = 1 := by
  rw [constantFundamental_def, semisimpleFundamental_one, unipotentFundamental_one, mul_one]

/-- On a scalar matrix `c • 1`, `constantFundamental q hq` is the scalar matrix `e_c • 1`. -/
theorem constantFundamental_scalar (c : ℂˣ) :
    constantFundamental q hq (Matrix.GeneralLinearGroup.scalar n c) =
      Matrix.GeneralLinearGroup.scalar n
        (Units.mk0 (qCharFun q hq c) (qCharFun_ne_zero q hq c)) := by
  have hss : Module.End.IsSemisimple
      ((Matrix.GeneralLinearGroup.scalar n c : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    exact TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
      (Matrix.iSup_eigenspace_mulVecLin_diagonal_eq_top _)
  rw [constantFundamental_of_isSemisimple q hq hss]
  apply Units.ext
  rw [semisimpleFundamental, Matrix.coe_scalarOnGL, GeneralLinearGroup.coe_scalar,
    Matrix.scalarOn_scalar, GeneralLinearGroup.coe_scalar, Units.val_mk0,
    qCharOrOne_of_ne_zero q hq c.ne_zero, Units.mk0_val]

/-- Explicit formula `I + ℓ_q (C - I)` when `(C - I)^2 = 0`
(e.g. a `2 × 2` unipotent Jordan block). -/
theorem coe_constantFundamental_of_sq_sub_one_eq_zero {C : GL n ℂ}
    (hsq : ((C : Matrix n n ℂ) - 1) ^ 2 = 0) :
    (constantFundamental q hq C : Matrix n n 𝓜) =
      1 + qLogFun q hq • ((C : Matrix n n ℂ) - 1).map ι := by
  have hlog : IsNilpotent.log (C : Matrix n n ℂ) = (C : Matrix n n ℂ) - 1 := by
    rw [IsNilpotent.log_eq_sum hsq, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [coe_constantFundamental_of_pow_sub_one_eq_zero q hq hsq, Finset.sum_range_succ,
    Finset.sum_range_one, hlog]
  simp [Matrix.map_one]

end SpecialCases

/-! ### Conjugacy covariance -/

section Conjugacy

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) {n : Type*} [Fintype n] [DecidableEq n]
include hq

/-- Conjugacy covariance for `semisimpleFundamental`. -/
theorem semisimpleFundamental_conj (P C : GL n ℂ) :
    semisimpleFundamental q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map ι P * semisimpleFundamental q hq C *
        (Matrix.GeneralLinearGroup.map ι P)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, semisimpleFundamental, semisimpleFundamental,
    Matrix.coe_scalarOnGL, Matrix.coe_scalarOnGL]
  have hconj_val : ((P * C * P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      (P : Matrix n n ℂ) * (C : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp [Units.val_mul]
  rw [hconj_val, Matrix.scalarOn_conj (Module.End.iSup_maxGenEigenspace_eq_top _),
    GeneralLinearGroup.val_map_apply, ← map_inv,
    GeneralLinearGroup.val_map_apply]

/-- Conjugacy covariance for `unipotentFundamental`. -/
theorem unipotentFundamental_conj (P C : GL n ℂ) :
    unipotentFundamental q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map ι P * unipotentFundamental q hq C *
        (Matrix.GeneralLinearGroup.map ι P)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental, coe_unipotentFundamental,
    GeneralLinearGroup.unipotentPart_conj P C]
  have hconj_val : ((P * unipotentPart C * P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      (P : Matrix n n ℂ) * (unipotentPart C : Matrix n n ℂ) *
        ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp [Units.val_mul]
  have hlog : (IsNilpotent.log ((P * unipotentPart C * P⁻¹ : GL n ℂ) : Matrix n n ℂ)).map ι =
      GeneralLinearGroup.innerAut (Matrix.GeneralLinearGroup.map ι P)
        ((IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) := by
    rw [hconj_val, Units.log_conj, Matrix.map_mul, Matrix.map_mul,
      GeneralLinearGroup.innerAut_apply, GeneralLinearGroup.val_map_apply, ← map_inv,
      GeneralLinearGroup.val_map_apply]
  have hsc : ((Matrix.GeneralLinearGroup.map ι P : GL n 𝓜) : Matrix n n 𝓜) *
      Matrix.scalar n (qLogFun q hq) *
      (((Matrix.GeneralLinearGroup.map ι P)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      Matrix.scalar n (qLogFun q hq) := by
    rw [(Matrix.scalar_commute (qLogFun q hq) (fun _ ↦ Commute.all _ _) _).symm.eq, mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hconj_sc : Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log ((P * unipotentPart C * P⁻¹ : GL n ℂ) : Matrix n n ℂ)).map ι =
      GeneralLinearGroup.innerAut (Matrix.GeneralLinearGroup.map ι P)
        (Matrix.scalar n (qLogFun q hq) *
          (IsNilpotent.log (unipotentPart C : Matrix n n ℂ)).map ι) := by
    rw [hlog, map_mul, GeneralLinearGroup.innerAut_apply _ (Matrix.scalar n _), hsc]
  rw [hconj_sc, ← IsNilpotent.map_exp
    (GeneralLinearGroup.isNilpotent_scalar_mul_map_log_unipotentPart C ι (qLogFun q hq)),
    GeneralLinearGroup.innerAut_apply]

/-- Conjugacy covariance: `E_{P C P⁻¹} = P E_C P⁻¹`. -/
theorem constantFundamental_conj (P C : GL n ℂ) :
    constantFundamental q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map ι P * constantFundamental q hq C *
        (Matrix.GeneralLinearGroup.map ι P)⁻¹ := by
  rw [constantFundamental_def, semisimpleFundamental_conj, unipotentFundamental_conj,
    constantFundamental_def]
  simp only [mul_assoc, inv_mul_cancel_left]

end Conjugacy

end TauCeti.RiemannSurface.MeromorphicFunction
