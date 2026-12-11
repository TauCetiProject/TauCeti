/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.MultiplicativeTheta
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.ScalarOn
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.RingTheory.Nilpotent.Exp.Basic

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

This file constructs `semisimpleFundamental`, `unipotentFundamental`, and `constantFundamental`,
proves the fundamental `q`-difference equation, special cases (identity, scalar, semisimple,
unipotent, and square-zero unipotent matrices), conjugacy covariance, elliptic descent on matrices,
and the general right-multiplication freedom for fundamental solutions.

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

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "ι" => algebraMap ℂ 𝓜

private instance charZero_meromorphic : CharZero 𝓜 :=
  charZero_of_injective_algebraMap (algebraMap ℂ 𝓜).injective

private theorem coe_mapGL {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (f : R →+* S) (g : GL n R) :
    ((Matrix.GeneralLinearGroup.map f g : GL n S) : Matrix n n S) =
      (g : Matrix n n R).map f := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

private lemma scalar_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    (r : 𝓜) (M : Matrix n n 𝓜) : Matrix.scalar n r * M = r • M := by
  ext i j
  simp [Matrix.scalar_apply]

private def conjRingHom {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (U : GL n R) : Matrix n n R →+* Matrix n n R where
  toFun X := (U : Matrix n n R) * X * ((U⁻¹ : GL n R) : Matrix n n R)
  map_one' := by simp [← Units.val_mul]
  map_mul' X Y := by
    have hinv : ((U⁻¹ : GL n R) : Matrix n n R) * (U : Matrix n n R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      (U : Matrix n n R) * (X * Y) * ((U⁻¹ : GL n R) : Matrix n n R)
          = (U : Matrix n n R) * X * (((U⁻¹ : GL n R) : Matrix n n R) * (U : Matrix n n R)) *
              Y * ((U⁻¹ : GL n R) : Matrix n n R) := by
        rw [hinv]
        simp [mul_assoc]
      _ = ((U : Matrix n n R) * X * ((U⁻¹ : GL n R) : Matrix n n R)) *
            ((U : Matrix n n R) * Y * ((U⁻¹ : GL n R) : Matrix n n R)) := by
        simp [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, add_mul]

section JordanFactors

variable {n : Type*} [Fintype n] [DecidableEq n]

private def semisimpleFactor (C : GL n ℂ) : GL n ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.semisimplePart (Matrix.GeneralLinearGroup.toLin C))

private def unipotentFactor (C : GL n ℂ) : GL n ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.unipotentPart (Matrix.GeneralLinearGroup.toLin C))

private theorem semisimpleFactor_mul_unipotentFactor (C : GL n ℂ) :
    semisimpleFactor C * unipotentFactor C = C := by
  simp only [semisimpleFactor, unipotentFactor, ← map_mul,
    LinearMap.GeneralLinearGroup.semisimplePart_mul_unipotentPart, MulEquiv.symm_apply_apply]

private theorem commute_semisimpleFactor_unipotentFactor (C : GL n ℂ) :
    Commute (semisimpleFactor C) (unipotentFactor C) := by
  rw [Commute, SemiconjBy, semisimpleFactor, unipotentFactor, ← map_mul, ← map_mul,
    (LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart _).eq]

private theorem isSemisimple_semisimpleFactor (C : GL n ℂ) :
    Module.End.IsSemisimple (semisimpleFactor C : Matrix n n ℂ).mulVecLin := by
  have hs := LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart
    (Matrix.GeneralLinearGroup.toLin C)
  rw [LinearMap.GeneralLinearGroup.isSemisimple_def] at hs
  rw [← Matrix.GeneralLinearGroup.coe_toLin (semisimpleFactor C)]
  unfold semisimpleFactor
  rwa [MulEquiv.apply_symm_apply]

private theorem isNilpotent_unipotentFactor_sub_one (C : GL n ℂ) :
    IsNilpotent ((unipotentFactor C : Matrix n n ℂ) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  simpa only [unipotentFactor, MulEquiv.apply_symm_apply] using
    LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart (Matrix.GeneralLinearGroup.toLin C)

private theorem eq_jordanFactors_iff (C s u : GL n ℂ)
    (hs : Module.End.IsSemisimple (s : Matrix n n ℂ).mulVecLin)
    (hu : IsNilpotent ((u : Matrix n n ℂ) - 1)) (hc : Commute s u) (hmul : s * u = C) :
    s = semisimpleFactor C ∧ u = unipotentFactor C := by
  have hs' : LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin s) := by
    rwa [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]
  have hu' : LinearMap.GeneralLinearGroup.IsUnipotent (Matrix.GeneralLinearGroup.toLin u) := by
    rwa [LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  have hjd := (LinearMap.GeneralLinearGroup.eq_jordanDecomposition_iff
    (Matrix.GeneralLinearGroup.toLin C) (Matrix.GeneralLinearGroup.toLin s)
    (Matrix.GeneralLinearGroup.toLin u)).2
    ⟨hs', hu', hc.map Matrix.GeneralLinearGroup.toLin.toMonoidHom, by rw [← map_mul, hmul]⟩
  have h1 := congrArg (fun x ↦ Matrix.GeneralLinearGroup.toLin.symm x.1) hjd
  have h2 := congrArg (fun x ↦ Matrix.GeneralLinearGroup.toLin.symm x.2) hjd
  dsimp only at h1 h2
  rw [MulEquiv.symm_apply_apply] at h1 h2
  unfold semisimpleFactor unipotentFactor
  rw [LinearMap.GeneralLinearGroup.semisimplePart_def,
    LinearMap.GeneralLinearGroup.unipotentPart_def]
  exact ⟨h1, h2⟩

private theorem commute_semisimpleFactor_log (C : GL n ℂ) :
    Commute (semisimpleFactor C : Matrix n n ℂ)
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)) := by
  have hcu : Commute (semisimpleFactor C : Matrix n n ℂ) (unipotentFactor C : Matrix n n ℂ) :=
    (commute_semisimpleFactor_unipotentFactor C).map (Units.coeHom (Matrix n n ℂ))
  have hsub : Commute (semisimpleFactor C : Matrix n n ℂ)
      ((unipotentFactor C : Matrix n n ℂ) - 1) :=
    hcu.sub_right (Commute.one_right _)
  rw [IsNilpotent.log_def]
  exact Commute.sum_right _ _ _ fun i _ ↦ (hsub.pow_right i).smul_right _

private theorem semisimpleFactor_of_isSemisimple (C : GL n ℂ)
    (hC : Module.End.IsSemisimple (C : Matrix n n ℂ).mulVecLin) : semisimpleFactor C = C := by
  have hs : LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin C) := by
    rwa [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]
  simpa only [semisimpleFactor, LinearMap.GeneralLinearGroup.semisimplePart_eq_self hs] using
    Matrix.GeneralLinearGroup.toLin.symm_apply_apply C

private theorem unipotentFactor_of_isSemisimple (C : GL n ℂ)
    (hC : Module.End.IsSemisimple (C : Matrix n n ℂ).mulVecLin) : unipotentFactor C = 1 := by
  have hs : LinearMap.GeneralLinearGroup.IsSemisimple (Matrix.GeneralLinearGroup.toLin C) := by
    rwa [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]
  simp [unipotentFactor, LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple hs]

private theorem semisimpleFactor_of_isUnipotent (C : GL n ℂ)
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) : semisimpleFactor C = 1 := by
  have hu : LinearMap.GeneralLinearGroup.IsUnipotent (Matrix.GeneralLinearGroup.toLin C) := by
    rwa [LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  simp [semisimpleFactor, LinearMap.GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent hu]

private theorem unipotentFactor_of_isUnipotent (C : GL n ℂ)
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) : unipotentFactor C = C := by
  have hu : LinearMap.GeneralLinearGroup.IsUnipotent (Matrix.GeneralLinearGroup.toLin C) := by
    rwa [LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  simpa only [unipotentFactor, LinearMap.GeneralLinearGroup.unipotentPart_eq_self hu] using
    Matrix.GeneralLinearGroup.toLin.symm_apply_apply C

private theorem semisimpleFactor_conj (P C : GL n ℂ) :
    semisimpleFactor (P * C * P⁻¹) = P * semisimpleFactor C * P⁻¹ := by
  refine (eq_jordanFactors_iff (P * C * P⁻¹) (P * semisimpleFactor C * P⁻¹)
    (P * unipotentFactor C * P⁻¹) ?_ ?_ ?_ ?_).1.symm
  · have hconj := (LinearMap.GeneralLinearGroup.isSemisimple_conj_iff
      (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C))
      (Matrix.GeneralLinearGroup.toLin P)).mpr <| by
        rw [LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin]
        exact isSemisimple_semisimpleFactor C
    rwa [← map_inv, ← map_mul, ← map_mul, LinearMap.GeneralLinearGroup.isSemisimple_def,
      Matrix.GeneralLinearGroup.coe_toLin] at hconj
  · have hsub : ((P * unipotentFactor C * P⁻¹ : GL n ℂ) : Matrix n n ℂ) - 1 =
        conjRingHom P ((unipotentFactor C : Matrix n n ℂ) - 1) := by
      simp [conjRingHom, mul_sub, sub_mul, mul_assoc]
    rw [hsub]; exact (isNilpotent_unipotentFactor_sub_one C).map (conjRingHom P)
  · rw [Commute, SemiconjBy]; simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (semisimpleFactor C), (commute_semisimpleFactor_unipotentFactor C).eq,
      mul_assoc]
  · simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (semisimpleFactor C), semisimpleFactor_mul_unipotentFactor]

private theorem unipotentFactor_conj (P C : GL n ℂ) :
    unipotentFactor (P * C * P⁻¹) = P * unipotentFactor C * P⁻¹ := by
  have h1 := semisimpleFactor_mul_unipotentFactor (P * C * P⁻¹)
  rw [semisimpleFactor_conj] at h1
  have h2 : (P * semisimpleFactor C * P⁻¹) * (P * unipotentFactor C * P⁻¹) = P * C * P⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (semisimpleFactor C), semisimpleFactor_mul_unipotentFactor]
  exact mul_left_cancel (h1.trans h2.symm)

private lemma mul_pow_sub_of_semisimple_mul_unipotent (C : GL n ℂ) (μ : ℂ) {v : n → ℂ}
    (hv : (semisimpleFactor C : Matrix n n ℂ).mulVecLin v = μ • v) (k : ℕ) :
    (((C : Matrix n n ℂ).mulVecLin - μ • 1) ^ k) v =
      μ ^ k • (((unipotentFactor C : Matrix n n ℂ).mulVecLin - 1) ^ k) v := by
  have hcomm_u : Commute (semisimpleFactor C : Matrix n n ℂ).mulVecLin
      ((unipotentFactor C : Matrix n n ℂ).mulVecLin - 1) := by
    have hc : Commute (semisimpleFactor C : Matrix n n ℂ) (unipotentFactor C : Matrix n n ℂ) :=
      (commute_semisimpleFactor_unipotentFactor C).map (Units.coeHom (Matrix n n ℂ))
    have hcLin : Commute (semisimpleFactor C : Matrix n n ℂ).mulVecLin
        (unipotentFactor C : Matrix n n ℂ).mulVecLin := by
      rw [commute_iff_eq]
      refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
      simp only [mul_apply_eq_comp, mulVecLin_apply, mulVec_mulVec, hc.eq]
    exact hcLin.sub_right (Commute.one_right _)
  have hstep (w : n → ℂ) (hw : (semisimpleFactor C : Matrix n n ℂ).mulVecLin w = μ • w) :
      ((C : Matrix n n ℂ).mulVecLin - μ • 1) w =
        μ • ((unipotentFactor C : Matrix n n ℂ).mulVecLin - 1) w := by
    have hC : (C : Matrix n n ℂ) =
        (unipotentFactor C : Matrix n n ℂ) * (semisimpleFactor C : Matrix n n ℂ) := by
      have hcomm : unipotentFactor C * semisimpleFactor C = C := by
        rw [(commute_semisimpleFactor_unipotentFactor C).symm.eq,
          semisimpleFactor_mul_unipotentFactor]
      simpa [Units.val_mul] using congrArg Units.val hcomm.symm
    have hsw : (semisimpleFactor C : Matrix n n ℂ) *ᵥ w = μ • w := by
      simpa [mulVecLin_apply] using hw
    ext i
    simp only [LinearMap.sub_apply, mulVecLin_apply, LinearMap.smul_apply, one_apply_eq_self,
      hC, ← mulVec_mulVec, hsw, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk : (semisimpleFactor C : Matrix n n ℂ).mulVecLin
        ((((unipotentFactor C : Matrix n n ℂ).mulVecLin - 1) ^ k) v) =
        μ • ((((unipotentFactor C : Matrix n n ℂ).mulVecLin - 1) ^ k) v) := by
      have h1 := LinearMap.congr_fun (hcomm_u.pow_right k).eq v
      simp only [mul_apply_eq_comp] at h1
      rw [h1, hv, map_smul]
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep _ hsk, smul_smul, pow_succ, pow_succ',
      mul_apply_eq_comp]

private theorem maxGenEigenspace_semisimpleFactor_eq (C : GL n ℂ) (μ : ℂ) :
    Module.End.maxGenEigenspace (semisimpleFactor C : Matrix n n ℂ).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n ℂ).mulVecLin μ := by
  have hle (ν : ℂ) :
      Module.End.maxGenEigenspace (semisimpleFactor C : Matrix n n ℂ).mulVecLin ν ≤
        Module.End.maxGenEigenspace (C : Matrix n n ℂ).mulVecLin ν := by
    intro v hv
    rw [(isSemisimple_semisimpleFactor C).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at hv
    obtain ⟨k, hk⟩ :=
      (Matrix.isNilpotent_mulVecLin_iff _).mpr (isNilpotent_unipotentFactor_sub_one C)
    have hsub_lin : (unipotentFactor C : Matrix n n ℂ).mulVecLin - 1 =
        ((unipotentFactor C : Matrix n n ℂ) - 1).mulVecLin := by
      ext x i; simp
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by rw [mul_pow_sub_of_semisimple_mul_unipotent C ν hv k, hsub_lin, hk]; simp⟩
  refine le_antisymm (hle μ) ?_
  let S := (semisimpleFactor C : Matrix n n ℂ).mulVecLin
  let T := (C : Matrix n n ℂ).mulVecLin
  let R := ⨆ ν ∈ ({μ}ᶜ : Set ℂ), Module.End.maxGenEigenspace S ν
  have hsup : Module.End.maxGenEigenspace S μ ⊔ R = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top S, iSup_le_iff]
    intro ν
    rcases eq_or_ne ν μ with rfl | hne
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂ (f := fun ν (_ : ν ∈ ({μ}ᶜ : Set ℂ)) ↦
        Module.End.maxGenEigenspace S ν) ν hne)
  have hdisj : Disjoint (Module.End.maxGenEigenspace T μ) R :=
    ((Module.End.independent_maxGenEigenspace T).disjoint_biSup
      (x := μ) (y := ({μ}ᶜ : Set ℂ)) (by simp)).mono_right (iSup₂_mono fun ν _ ↦ hle ν)
  calc
    Module.End.maxGenEigenspace T μ
        = (Module.End.maxGenEigenspace S μ ⊔ R) ⊓ Module.End.maxGenEigenspace T μ := by
      rw [hsup, top_inf_eq]
    _ = Module.End.maxGenEigenspace S μ ⊔ (R ⊓ Module.End.maxGenEigenspace T μ) :=
      sup_inf_assoc_of_le _ (hle μ)
    _ ≤ Module.End.maxGenEigenspace S μ := by rw [hdisj.symm.eq_bot, sup_bot_eq]

/-- The generalized `μ`-eigenspace of the semisimple Jordan part of `C` equals the generalized
`μ`-eigenspace of `C`. -/
theorem maxGenEigenspace_semisimplePart_eq (C : GL n ℂ) (μ : ℂ) :
    Module.End.maxGenEigenspace
        (LinearMap.GeneralLinearGroup.semisimplePart (Matrix.GeneralLinearGroup.toLin C) :
          Module.End ℂ (n → ℂ)) μ =
      Module.End.maxGenEigenspace (C : Matrix n n ℂ).mulVecLin μ := by
  have h := maxGenEigenspace_semisimpleFactor_eq C μ
  unfold semisimpleFactor at h
  rwa [← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply] at h

private theorem scalarOn_semisimpleFactor_eq (C : GL n ℂ) (φ : ℂ → 𝓜) :
    (semisimpleFactor C : Matrix n n ℂ).scalarOn φ = (C : Matrix n n ℂ).scalarOn φ := by
  refine (Matrix.eq_scalarOn_iff (Module.End.iSup_maxGenEigenspace_eq_top _) φ _).2 fun μ v hv ↦ ?_
  rw [← maxGenEigenspace_semisimpleFactor_eq] at hv
  exact Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top _)
    φ hv

end JordanFactors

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

omit hq in
private theorem isNilpotent_scalar_mul_log {n : Type*} [Fintype n] [DecidableEq n]
    (r : 𝓜) (C : GL n ℂ) :
    IsNilpotent (Matrix.scalar n r *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
  obtain ⟨k, hk⟩ := (IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C)).map
    (algebraMap ℂ 𝓜).mapMatrix
  simp only [RingHom.mapMatrix_apply] at hk
  refine ⟨k, ?_⟩
  rw [(Matrix.scalar_commute r (fun _ ↦ Commute.all _ _) _).mul_pow, hk, mul_zero]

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
  TauCeti.nilpotentExpUnit (isNilpotent_scalar_mul_log (qLogFun q hq) C)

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

private theorem coe_unipotentFundamental :
    (unipotentFundamental q hq C : Matrix n n 𝓜) =
      IsNilpotent.exp (Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) :=
  TauCeti.coe_nilpotentExpUnit _

/-- The semisimple and unipotent factors of `constantFundamental` commute. -/
theorem commute_semisimpleFundamental_unipotentFundamental :
    Commute (semisimpleFundamental q hq C) (unipotentFundamental q hq C) := by
  apply Units.ext
  have hnil := isNilpotent_scalar_mul_log (qLogFun q hq) C
  obtain ⟨k, hk⟩ := hnil
  rw [Units.val_mul, Units.val_mul, semisimpleFundamental, Matrix.coe_scalarOnGL,
    coe_unipotentFundamental, IsNilpotent.exp_eq_sum hk]
  apply Commute.sum_right
  intro i _
  have hcomm_log : Commute ((C : Matrix n n ℂ).scalarOn (qCharOrOne q hq))
      ((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
    rw [← scalarOn_semisimpleFactor_eq]
    exact (Matrix.commute_scalarOn_map (Module.End.iSup_maxGenEigenspace_eq_top _)
      (commute_semisimpleFactor_log C).symm (qCharOrOne q hq)).symm
  have hcomm_sc : Commute ((C : Matrix n n ℂ).scalarOn (qCharOrOne q hq))
      (Matrix.scalar n (qLogFun q hq)) :=
    (Matrix.scalar_commute (qLogFun q hq) (fun _ ↦ Commute.all _ _) _).symm
  exact ((hcomm_sc.mul_right hcomm_log).pow_right i).smul_right _

private theorem map_rescale_semisimpleFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (semisimpleFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι (semisimpleFactor C) * semisimpleFundamental q hq C := by
  apply Units.ext
  rw [Units.val_mul, coe_mapGL, coe_mapGL, semisimpleFundamental, Matrix.coe_scalarOnGL,
    ← scalarOn_semisimpleFactor_eq]
  change ((semisimpleFactor C : Matrix n n ℂ).scalarOn (qCharOrOne q hq)).map
      (rescale q).toAlgHom = _
  rw [Matrix.map_scalarOn (rescale q).toAlgHom (semisimpleFactor C : Matrix n n ℂ)
    (qCharOrOne q hq)]
  have hcongr : (semisimpleFactor C : Matrix n n ℂ).scalarOn
      ((rescale q).toAlgHom ∘ qCharOrOne q hq) =
      (semisimpleFactor C : Matrix n n ℂ).scalarOn ((ι : ℂ → 𝓜) * qCharOrOne q hq) := by
    refine Matrix.scalarOn_congr fun μ hμ ↦ ?_
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
      exact hv0 ((Matrix.GeneralLinearGroup.toLin (semisimpleFactor C)).toLinearEquiv.injective
        (by simpa [Matrix.GeneralLinearGroup.coe_toLin] using hv))
    change rescale q (qCharOrOne q hq μ) = ι μ * qCharOrOne q hq μ
    rw [qCharOrOne_of_ne_zero q hq hμ0, rescale_qCharFun]
    rfl
  rw [hcongr, Matrix.scalarOn_mul (A := (semisimpleFactor C : Matrix n n ℂ))
      (Module.End.iSup_maxGenEigenspace_eq_top _) (ι : ℂ → 𝓜) (qCharOrOne q hq),
    Matrix.scalarOn_algebraMap_of_isSemisimple (Module.End.iSup_maxGenEigenspace_eq_top _)
      (isSemisimple_semisimpleFactor C)]

private theorem map_rescale_unipotentFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (unipotentFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι (unipotentFactor C) * unipotentFundamental q hq C := by
  apply Units.ext
  rw [Units.val_mul, coe_mapGL, coe_unipotentFundamental, coe_mapGL]
  let L : Matrix n n 𝓜 := (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι
  have hnilL : IsNilpotent L :=
    (IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C)).map
      (algebraMap ℂ 𝓜).mapMatrix
  have hnil := isNilpotent_scalar_mul_log (qLogFun q hq) C
  have hexp := IsNilpotent.map_exp hnil (rescale q).toRingHom.mapMatrix
  have hqlog : rescale q (qLogFun q hq) = 1 + qLogFun q hq := by rw [rescale_qLogFun, add_comm]
  have hmap_sc : (Matrix.scalar n (qLogFun q hq) * L).map (rescale q).toRingHom =
      L + Matrix.scalar n (qLogFun q hq) * L := by
    refine Matrix.ext fun i j ↦ ?_
    have hL_ij : L i j = ι (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) i j) := rfl
    have hsc_ij : (Matrix.scalar n (qLogFun q hq) * L) i j =
        qLogFun q hq * ι (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) i j) := by
      simp [Matrix.scalar_apply, hL_ij]
    rw [Matrix.map_apply, hsc_ij, map_mul]
    change rescale q (qLogFun q hq) *
        rescale q (ι (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) i j)) =
      (L + Matrix.scalar n (qLogFun q hq) * L) i j
    rw [AlgEquiv.commutes, hqlog, add_mul, one_mul, Matrix.add_apply, hsc_ij, hL_ij]
  have hcomm : Commute L (Matrix.scalar n (qLogFun q hq) * L) :=
    Commute.mul_right (Matrix.scalar_commute (qLogFun q hq) (fun _ ↦ Commute.all _ _) L).symm
      (Commute.refl L)
  have hCu : (unipotentFactor C : Matrix n n ℂ).map ι = IsNilpotent.exp L := by
    obtain ⟨k, hk⟩ := IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C)
    have hLpow (x : ℕ) : L ^ x =
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) ^ x).map ι := by
      change ((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) ^ x = _
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    have hLk : L ^ k = 0 := by rw [hLpow, hk, Matrix.map_zero (f := ι) (map_zero ι)]
    rw [IsNilpotent.exp_eq_sum hLk,
      ← IsNilpotent.exp_log (isNilpotent_unipotentFactor_sub_one C), IsNilpotent.exp_eq_sum hk]
    refine Matrix.ext fun i j ↦ ?_
    simp [hLpow, Rat.smul_def, map_sum, map_mul, map_inv₀, map_natCast]
  rw [← RingHom.mapMatrix_apply]
  change (rescale q).toRingHom.mapMatrix (IsNilpotent.exp (Matrix.scalar n (qLogFun q hq) * L)) =
    _
  rw [hexp, RingHom.mapMatrix_apply, hmap_sc,
    IsNilpotent.exp_add_of_commute hcomm hnilL hnil, hCu]

/-- Fundamental `q`-difference equation: `rescale q (constantFundamental q hq C) =
map (algebraMap ℂ 𝓜) C * constantFundamental q hq C`. -/
theorem map_rescale_constantFundamental :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom (constantFundamental q hq C) =
      Matrix.GeneralLinearGroup.map ι C * constantFundamental q hq C := by
  have hcomm : Commute (semisimpleFundamental q hq C)
      (Matrix.GeneralLinearGroup.map ι (unipotentFactor C)) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, semisimpleFundamental, Matrix.coe_scalarOnGL,
      coe_mapGL, ← scalarOn_semisimpleFactor_eq]
    have hc : Commute (unipotentFactor C : Matrix n n ℂ) (semisimpleFactor C : Matrix n n ℂ) :=
      (commute_semisimpleFactor_unipotentFactor C).symm.map (Units.coeHom (Matrix n n ℂ))
    exact (Matrix.commute_scalarOn_map (Module.End.iSup_maxGenEigenspace_eq_top _)
      hc (qCharOrOne q hq)).symm
  rw [constantFundamental_def, map_mul, map_rescale_semisimpleFundamental,
    map_rescale_unipotentFundamental, mul_assoc, ← mul_assoc (semisimpleFundamental q hq C),
    hcomm.eq, mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.map ι _), ← map_mul,
    semisimpleFactor_mul_unipotentFactor]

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
  rw [coe_unipotentFundamental, unipotentFactor_of_isSemisimple C hC, Units.val_one,
    IsNilpotent.log_one]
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
  rw [semisimpleFundamental, Matrix.coe_scalarOnGL, ← scalarOn_semisimpleFactor_eq,
    semisimpleFactor_of_isUnipotent C hC, Units.val_one, Units.val_one]
  refine ((Matrix.eq_scalarOn_iff (Module.End.iSup_maxGenEigenspace_eq_top _)
    (qCharOrOne q hq) 1).2 fun μ v hv ↦ ?_).symm
  have hbot : μ ≠ 1 → Module.End.maxGenEigenspace (1 : Matrix n n ℂ).mulVecLin μ = ⊥ := by
    intro hμ
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Module.End.mem_maxGenEigenspace] at hw
    obtain ⟨k, hk⟩ := hw
    have hlin : ((1 : Matrix n n ℂ).mulVecLin - μ • 1) =
        (1 - μ) • (1 : Module.End ℂ (n → ℂ)) := by
      ext x i
      simp [sub_mul]
    rw [hlin, smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self] at hk
    exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (sub_ne_zero.mpr (Ne.symm hμ)))
  by_cases hμ1 : μ = 1
  · subst hμ1
    simp [qCharOrOne]
  · rw [hbot hμ1, Submodule.mem_bot] at hv
    subst hv
    simp

/-- On a unipotent matrix `C`, `constantFundamental q hq C = unipotentFundamental q hq C`. -/
theorem constantFundamental_of_isUnipotent {C : GL n ℂ}
    (hC : IsNilpotent ((C : Matrix n n ℂ) - 1)) :
    constantFundamental q hq C = unipotentFundamental q hq C := by
  rw [constantFundamental_def, semisimpleFundamental_of_isUnipotent q hq hC, one_mul]

/-- Explicit finite-sum exponential formula for `unipotentFundamental q hq C` when
`(Cᵤ - I) ^ m = 0`. -/
theorem coe_unipotentFundamental_of_pow_sub_one_eq_zero {C : GL n ℂ} {m : ℕ}
    (hm : (((Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.unipotentPart (Matrix.GeneralLinearGroup.toLin C)) :
          GL n ℂ) : Matrix n n ℂ) - 1) ^ m = 0) :
    (unipotentFundamental q hq C : Matrix n n 𝓜) =
      ∑ k ∈ Finset.range m,
        (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
          (IsNilpotent.log
            ((Matrix.GeneralLinearGroup.toLin.symm
              (LinearMap.GeneralLinearGroup.unipotentPart (Matrix.GeneralLinearGroup.toLin C)) :
                GL n ℂ) : Matrix n n ℂ) ^ k).map ι := by
  change (unipotentFundamental q hq C : Matrix n n 𝓜) =
    ∑ k ∈ Finset.range m,
      (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) ^ k).map ι
  have hlog : (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)) ^ m = 0 :=
    IsNilpotent.pow_log_eq_zero hm
  have hcomm : Commute (Matrix.scalar n (qLogFun q hq))
      ((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) :=
    Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _
  have hterm (k : ℕ) : (Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) ^ k =
      Matrix.scalar n (qLogFun q hq ^ k) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) ^ k).map ι := by
    rw [hcomm.mul_pow, ← map_pow (Matrix.scalar n), ← RingHom.mapMatrix_apply, ← map_pow]; rfl
  have hpow : (Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) ^ m = 0 := by
    rw [hterm m, hlog]; simp [Matrix.map_zero (f := ι) (map_zero ι)]
  rw [coe_unipotentFundamental, IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqsmul : ∀ (c : ℚ) (M : Matrix n n 𝓜), c • M = (algebraMap ℚ 𝓜 c) • M := fun c M ↦ by
    ext i j; simp [Rat.smul_def]
  rw [hterm k, scalar_mul_eq_smul, hqsmul, smul_smul, mul_comm _ (qLogFun q hq ^ k)]
  congr 1; simp [map_inv₀, map_natCast]

/-- Explicit finite-sum exponential formula for a unipotent matrix `C` with `(C - I)^m = 0`. -/
theorem coe_constantFundamental_of_pow_sub_one_eq_zero {C : GL n ℂ} {m : ℕ}
    (hm : ((C : Matrix n n ℂ) - 1) ^ m = 0) :
    (constantFundamental q hq C : Matrix n n 𝓜) =
      ∑ k ∈ Finset.range m,
        (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
          (IsNilpotent.log (C : Matrix n n ℂ) ^ k).map ι := by
  have hnil : IsNilpotent ((C : Matrix n n ℂ) - 1) := ⟨m, hm⟩
  have hu : Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.unipotentPart (Matrix.GeneralLinearGroup.toLin C)) = C :=
    unipotentFactor_of_isUnipotent C hnil
  have hm' := hm
  rw [← hu] at hm'
  rw [constantFundamental_of_isUnipotent q hq hnil]
  simpa only [hu] using coe_unipotentFundamental_of_pow_sub_one_eq_zero q hq hm'

@[simp]
theorem semisimpleFundamental_one :
    semisimpleFundamental q hq (1 : GL n ℂ) = 1 :=
  semisimpleFundamental_of_isUnipotent q hq (by simp)

@[simp]
theorem unipotentFundamental_one :
    unipotentFundamental q hq (1 : GL n ℂ) = 1 :=
  unipotentFundamental_of_isSemisimple q hq <| by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X - Polynomial.C 1) (Polynomial.irreducible_X_sub_C 1).squarefree ?_
    ext v i
    simp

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
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X - Polynomial.C (c : ℂ)) (Polynomial.irreducible_X_sub_C _).squarefree ?_
    ext v i
    by_cases h : i = v <;>
      simp [Matrix.GeneralLinearGroup.scalar, Module.algebraMap_end_apply, h]
  rw [constantFundamental_of_isSemisimple q hq hss]
  apply Units.ext
  rw [semisimpleFundamental, Matrix.coe_scalarOnGL]
  refine ((Matrix.eq_scalarOn_iff (Module.End.iSup_maxGenEigenspace_eq_top _)
    (qCharOrOne q hq) _).2 fun μ v hv ↦ ?_).symm
  have hμv : (Matrix.GeneralLinearGroup.scalar n c : Matrix n n ℂ) *ᵥ v = (c : ℂ) • v := by
    ext i
    simp [Matrix.GeneralLinearGroup.scalar]
  have hv' : v ∈ Module.End.maxGenEigenspace
      ((Matrix.GeneralLinearGroup.scalar n c : GL n ℂ) : Matrix n n ℂ).mulVecLin (c : ℂ) :=
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hμv)
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hμ : μ = (c : ℂ) := by
      by_contra hne
      have hdisj := (Module.End.independent_maxGenEigenspace
        ((Matrix.GeneralLinearGroup.scalar n c : GL n ℂ) :
          Matrix n n ℂ).mulVecLin).pairwiseDisjoint hne
      exact hv0 ((Submodule.disjoint_def.mp hdisj) v hv hv')
    subst hμ
    ext i
    simp [qCharOrOne_of_ne_zero q hq c.ne_zero, Matrix.GeneralLinearGroup.scalar]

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
    coe_mapGL, ← map_inv, coe_mapGL]

/-- Conjugacy covariance for `unipotentFundamental`. -/
theorem unipotentFundamental_conj (P C : GL n ℂ) :
    unipotentFundamental q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map ι P * unipotentFundamental q hq C *
        (Matrix.GeneralLinearGroup.map ι P)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental, coe_unipotentFundamental,
    unipotentFactor_conj P C]
  have hconj_val : ((P * unipotentFactor C * P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      (P : Matrix n n ℂ) * (unipotentFactor C : Matrix n n ℂ) *
        ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp [Units.val_mul]
  have hlog : (IsNilpotent.log ((P * unipotentFactor C * P⁻¹ : GL n ℂ) : Matrix n n ℂ)).map ι =
      conjRingHom (Matrix.GeneralLinearGroup.map ι P)
        ((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
    rw [hconj_val, Units.log_conj, Matrix.map_mul, Matrix.map_mul, ← coe_mapGL ι P,
      ← coe_mapGL ι P⁻¹, map_inv]; rfl
  have hsc : ((Matrix.GeneralLinearGroup.map ι P : GL n 𝓜) : Matrix n n 𝓜) *
      Matrix.scalar n (qLogFun q hq) *
      (((Matrix.GeneralLinearGroup.map ι P)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      Matrix.scalar n (qLogFun q hq) := by
    rw [(Matrix.scalar_commute (qLogFun q hq) (fun _ ↦ Commute.all _ _) _).symm.eq, mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hconj_sc : Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log ((P * unipotentFactor C * P⁻¹ : GL n ℂ) : Matrix n n ℂ)).map ι =
      conjRingHom (Matrix.GeneralLinearGroup.map ι P)
        (Matrix.scalar n (qLogFun q hq) *
          (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
    rw [hlog, map_mul]
    congr 1
    exact hsc.symm
  rw [hconj_sc, ← IsNilpotent.map_exp (isNilpotent_scalar_mul_log (qLogFun q hq) C)
    (conjRingHom (Matrix.GeneralLinearGroup.map ι P))]; rfl

/-- Conjugacy covariance: `E_{P C P⁻¹} = P E_C P⁻¹`. -/
theorem constantFundamental_conj (P C : GL n ℂ) :
    constantFundamental q hq (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map ι P * constantFundamental q hq C *
        (Matrix.GeneralLinearGroup.map ι P)⁻¹ := by
  rw [constantFundamental_def, semisimpleFundamental_conj, unipotentFundamental_conj,
    constantFundamental_def]
  simp only [mul_assoc, inv_mul_cancel_left]

end Conjugacy

/-! ### Elliptic descent -/

section EllipticDescent

/-- An invertible matrix over `MeromorphicFunction ℂˣ` comes from the elliptic quotient
`ℂˣ ⧸ Subgroup.zpowers q` if and only if it is fixed by `rescale q`. -/
theorem mem_range_map_comapQuotientZPowers_iff {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (P : GL n 𝓜) :
    P ∈ (Matrix.GeneralLinearGroup.map (n := n) (comapQuotientZPowers q).toRingHom).range ↔
      Matrix.GeneralLinearGroup.map (rescale q).toRingHom P = P := by
  rw [Matrix.GeneralLinearGroup.mem_range_map_iff]
  constructor
  · intro h
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨g, hg⟩ := h i j
    have hfix : rescale q ((P : Matrix n n 𝓜) i j) = (P : Matrix n n 𝓜) i j := by
      have hmem : (P : Matrix n n 𝓜) i j ∈ (comapQuotientZPowers q).fieldRange :=
        AlgHom.mem_fieldRange.mpr ⟨g, hg⟩
      rwa [fieldRange_comapQuotientZPowers, IntermediateField.mem_fixedField_zpowers_iff] at hmem
    rw [coe_mapGL, Matrix.map_apply]
    exact hfix
  · intro hP i j
    have hfix : rescale q ((P : Matrix n n 𝓜) i j) = (P : Matrix n n 𝓜) i j := by
      have h := congrArg (fun M : GL n 𝓜 ↦ (M : Matrix n n 𝓜) i j) hP
      rwa [coe_mapGL, Matrix.map_apply] at h
    have hmem : (P : Matrix n n 𝓜) i j ∈ (comapQuotientZPowers q).fieldRange := by
      rw [fieldRange_comapQuotientZPowers, IntermediateField.mem_fixedField_zpowers_iff]
      exact hfix
    simpa [AlgHom.mem_fieldRange, RingHom.mem_range] using hmem

end EllipticDescent

/-! ### Fundamental-solution freedom -/

section Freedom

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two fundamental solutions of the same `q`-difference system `σ_q Y = A Y` differ by right
multiplication by a `rescale q`-invariant invertible matrix. -/
theorem map_rescale_eq_mul_iff_exists_fixed (q : ℂˣ) {A Y Y' : GL n 𝓜}
    (hY : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y = A * Y) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y' = A * Y' ↔
      ∃ P : GL n 𝓜, Matrix.GeneralLinearGroup.map (rescale q).toRingHom P = P ∧ Y' = Y * P := by
  constructor
  · intro hY'
    refine ⟨Y⁻¹ * Y', ?_, by simp⟩
    rw [map_mul, map_inv, hY, hY', _root_.mul_inv_rev]
    simp [mul_assoc]
  · rintro ⟨P, hP, rfl⟩
    rw [map_mul, hY, hP, mul_assoc]

/-- Two fundamental solutions of `σ_q Y = A Y` differ by right multiplication by an invertible
matrix of meromorphic functions on the elliptic quotient `ℂˣ ⧸ Subgroup.zpowers q`. -/
theorem map_rescale_eq_mul_iff_exists_elliptic
    (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] {A Y Y' : GL n 𝓜}
    (hY : Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y = A * Y) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom Y' = A * Y' ↔
      ∃ P : GL n (MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)),
        Y' = Y * Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom P := by
  rw [map_rescale_eq_mul_iff_exists_fixed q hY]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨Q, rfl⟩ := (mem_range_map_comapQuotientZPowers_iff q P).2 hP
    exact ⟨Q, rfl⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨Matrix.GeneralLinearGroup.map (comapQuotientZPowers q).toRingHom Q,
      (mem_range_map_comapQuotientZPowers_iff q _).1 ⟨Q, rfl⟩, rfl⟩

end Freedom

end TauCeti.RiemannSurface.MeromorphicFunction
