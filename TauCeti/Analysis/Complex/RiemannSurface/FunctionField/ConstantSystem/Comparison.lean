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
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.Prod
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.RingTheory.Nilpotent.Exp.Basic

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

open scoped Kronecker TensorProduct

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

private lemma map_inverseTranspose {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.inverseTranspose g) =
      Matrix.GeneralLinearGroup.inverseTranspose (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext
  rw [coe_mapGL, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.transpose_map, ← coe_mapGL, map_inv]

section Bridge

private def semisimpleFactor {n : Type*} [Fintype n] [DecidableEq n] (C : GL n ℂ) : GL n ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.semisimplePart (Matrix.GeneralLinearGroup.toLin C))

private def unipotentFactor {n : Type*} [Fintype n] [DecidableEq n] (C : GL n ℂ) : GL n ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.unipotentPart (Matrix.GeneralLinearGroup.toLin C))

private theorem semisimpleFactor_mul_unipotentFactor {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) : semisimpleFactor C * unipotentFactor C = C := by
  simp only [semisimpleFactor, unipotentFactor, ← map_mul,
    LinearMap.GeneralLinearGroup.semisimplePart_mul_unipotentPart, MulEquiv.symm_apply_apply]

private theorem commute_semisimpleFactor_unipotentFactor {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) : Commute (semisimpleFactor C) (unipotentFactor C) := by
  rw [Commute, SemiconjBy, semisimpleFactor, unipotentFactor, ← map_mul, ← map_mul,
    (LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart _).eq]

private theorem isSemisimple_semisimpleFactor {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) : Module.End.IsSemisimple (semisimpleFactor C : Matrix n n ℂ).mulVecLin := by
  have hs := LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart
    (Matrix.GeneralLinearGroup.toLin C)
  rw [LinearMap.GeneralLinearGroup.isSemisimple_def] at hs
  rw [← Matrix.GeneralLinearGroup.coe_toLin (semisimpleFactor C)]
  unfold semisimpleFactor
  rwa [MulEquiv.apply_symm_apply]

private theorem isNilpotent_unipotentFactor_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) : IsNilpotent ((unipotentFactor C : Matrix n n ℂ) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  simpa only [unipotentFactor, MulEquiv.apply_symm_apply] using
    LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart (Matrix.GeneralLinearGroup.toLin C)

private theorem eq_jordanFactors_iff {n : Type*} [Fintype n] [DecidableEq n] (C s u : GL n ℂ)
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

private theorem maxGenEigenspace_semisimpleFactor_eq {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) (μ : ℂ) :
    Module.End.maxGenEigenspace (semisimpleFactor C : Matrix n n ℂ).mulVecLin μ =
      Module.End.maxGenEigenspace (C : Matrix n n ℂ).mulVecLin μ := by
  rw [← Matrix.GeneralLinearGroup.coe_toLin (semisimpleFactor C)]
  unfold semisimpleFactor
  rw [MulEquiv.apply_symm_apply]
  exact maxGenEigenspace_semisimplePart_eq C μ

private theorem scalarOn_semisimpleFactor_eq {n : Type*} [Fintype n] [DecidableEq n]
    (C : GL n ℂ) (φ : ℂ → 𝓜) :
    (semisimpleFactor C : Matrix n n ℂ).scalarOn φ = (C : Matrix n n ℂ).scalarOn φ := by
  refine (Matrix.eq_scalarOn_iff (Module.End.iSup_maxGenEigenspace_eq_top _) φ _).2 fun μ v hv ↦ ?_
  rw [← maxGenEigenspace_semisimpleFactor_eq] at hv
  exact Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top _)
    φ hv

private theorem isNilpotent_scalar_mul_log {n : Type*} [Fintype n] [DecidableEq n]
    (r : 𝓜) (C : GL n ℂ) :
    IsNilpotent (Matrix.scalar n r *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
  obtain ⟨k, hk⟩ := (IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C)).map
    (algebraMap ℂ 𝓜).mapMatrix
  simp only [RingHom.mapMatrix_apply] at hk
  exact ⟨k, by rw [(Matrix.scalar_commute r (fun _ ↦ Commute.all _ _) _).mul_pow, hk, mul_zero]⟩

private theorem coe_unipotentFundamental {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (C : GL n ℂ) :
    (unipotentFundamental q hq C : Matrix n n 𝓜) =
      IsNilpotent.exp (Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) := by
  obtain ⟨m, hm⟩ := isNilpotent_unipotentFactor_sub_one C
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
  rw [coe_unipotentFundamental_of_pow_sub_one_eq_zero q hq hm, IsNilpotent.exp_eq_sum hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqsmul : ∀ (c : ℚ) (M : Matrix n n 𝓜), c • M = (algebraMap ℚ 𝓜 c) • M := fun c M ↦ by
    ext i j; simp [Rat.smul_def]
  have hsc : ∀ (r : 𝓜) (M : Matrix n n 𝓜), Matrix.scalar n r * M = r • M := fun r M ↦ by
    ext i j; simp [Matrix.scalar_apply]
  change (qLogFun q hq ^ k * ι (k.factorial : ℂ)⁻¹) •
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) ^ k).map ι =
    (k.factorial : ℚ)⁻¹ • (Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι) ^ k
  rw [hterm k, hqsmul, hsc, smul_smul, mul_comm _ (qLogFun q hq ^ k)]
  congr 1; simp [map_inv₀, map_natCast]

private theorem coe_inv_unipotentFundamental {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) (C : GL n ℂ) :
    (((unipotentFundamental q hq C)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) =
      IsNilpotent.exp (-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι)) := by
  have hnil := isNilpotent_scalar_mul_log (qLogFun q hq) C
  have hmul_exp : (unipotentFundamental q hq C : Matrix n n 𝓜) *
      IsNilpotent.exp (-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι)) = 1 := by
    rw [coe_unipotentFundamental, ← IsNilpotent.exp_add_of_commute (Commute.neg_right
      (Commute.refl _)) hnil hnil.neg, add_neg_cancel, IsNilpotent.exp_zero]
  have hL := congrArg ((((unipotentFundamental q hq C)⁻¹ : GL n 𝓜) : Matrix n n 𝓜) * ·)
    hmul_exp
  simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
    using hL.symm

private lemma dite_eq_of_not {P : Prop} [Decidable P] (hP : ¬ P) {x : 𝓜} (f : ¬ P → 𝓜) :
    (if h : P then x else f h) = f hP := by
  split_ifs
  rfl

end Bridge

/-! ### Direct sum (`fromBlocksGL`) -/

section DirectSum

variable (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
include hq

omit hq in
private lemma fromBlocks_pow_diag {R : Type*} [Ring R] {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (B : Matrix m m R) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 B : Matrix (n ⊕ m) (n ⊕ m) R) ^ k =
      Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

omit hq in
private theorem fromBlocksGL_jordanFactors (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    semisimpleFactor (TauCeti.fromBlocksGL (C₁, C₂)) =
        TauCeti.fromBlocksGL (semisimpleFactor C₁, semisimpleFactor C₂) ∧
      unipotentFactor (TauCeti.fromBlocksGL (C₁, C₂)) =
        TauCeti.fromBlocksGL (unipotentFactor C₁, unipotentFactor C₂) := by
  let e : (n ⊕ m → ℂ) ≃ₗ[ℂ] (n → ℂ) × (m → ℂ) := LinearEquiv.sumArrowLequivProdArrow n m ℂ ℂ
  have hprod := LinearMap.GeneralLinearGroup.IsSemisimple.prodMap
    ((LinearMap.GeneralLinearGroup.isSemisimple_def
      (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₁))).mpr <| by
        rw [Matrix.GeneralLinearGroup.coe_toLin]; exact isSemisimple_semisimpleFactor C₁)
    ((LinearMap.GeneralLinearGroup.isSemisimple_def
      (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₂))).mpr <| by
        rw [Matrix.GeneralLinearGroup.coe_toLin]; exact isSemisimple_semisimpleFactor C₂)
  have hcongr : LinearMap.GeneralLinearGroup.congrLinearEquiv e.symm
      (LinearMap.GeneralLinearGroup.prodMap
        (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₁))
        (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₂))) =
      Matrix.GeneralLinearGroup.toLin
        (TauCeti.fromBlocksGL (semisimpleFactor C₁, semisimpleFactor C₂)) := by
    apply Units.ext; refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rcases i with i | j <;>
      simp [e, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply, TauCeti.coe_fromBlocksGL,
        Matrix.mulVec, dotProduct]
  have hs' := (LinearMap.GeneralLinearGroup.isSemisimple_congrLinearEquiv_iff e.symm _).mpr hprod
  rw [← LinearMap.GeneralLinearGroup.congrLinearEquiv_apply, hcongr,
    LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin] at hs'
  have hu : IsNilpotent (((TauCeti.fromBlocksGL
      (unipotentFactor C₁, unipotentFactor C₂) : GL (n ⊕ m) ℂ) :
        Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1) := by
    obtain ⟨k₁, hk₁⟩ := isNilpotent_unipotentFactor_sub_one C₁
    obtain ⟨k₂, hk₂⟩ := isNilpotent_unipotentFactor_sub_one C₂
    have hsub : ((TauCeti.fromBlocksGL (unipotentFactor C₁, unipotentFactor C₂) : GL (n ⊕ m) ℂ) :
          Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1 = Matrix.fromBlocks
          ((unipotentFactor C₁ : Matrix n n ℂ) - 1) 0 0
          ((unipotentFactor C₂ : Matrix m m ℂ) - 1) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [TauCeti.coe_fromBlocksGL, Matrix.one_apply]
    refine ⟨k₁ + k₂, ?_⟩
    rw [hsub, fromBlocks_pow_diag, pow_add, hk₁, zero_mul, add_comm k₁ k₂, pow_add, hk₂, zero_mul]
    ext i j; rcases i with _ | _ <;> rcases j with _ | _ <;> simp
  have heq := eq_jordanFactors_iff _ _ _ hs' hu
    ((Commute.prod (commute_semisimpleFactor_unipotentFactor C₁)
      (commute_semisimpleFactor_unipotentFactor C₂)).map TauCeti.fromBlocksGL)
    (by rw [← map_mul, Prod.mk_mul_mk, semisimpleFactor_mul_unipotentFactor,
      semisimpleFactor_mul_unipotentFactor])
  exact ⟨heq.1.symm, heq.2.symm⟩

/-- Direct-sum compatibility for `semisimpleFundamental`. -/
theorem semisimpleFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    semisimpleFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) := by
  apply Units.ext
  rw [TauCeti.coe_fromBlocksGL, coe_semisimpleFundamental, coe_semisimpleFundamental,
    coe_semisimpleFundamental, TauCeti.coe_fromBlocksGL,
    Matrix.scalarOn_fromBlocks (Module.End.iSup_maxGenEigenspace_eq_top _)
      (Module.End.iSup_maxGenEigenspace_eq_top _)]

omit hq in
private lemma log_fromBlocks_diag {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) :
    IsNilpotent.log (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (IsNilpotent.log A) 0 0 (IsNilpotent.log B) := by
  obtain ⟨k₁, hk₁⟩ := hA
  obtain ⟨k₂, hk₂⟩ := hB
  have hk₁' : (A - 1) ^ (k₁ + k₂) = 0 := by rw [pow_add, hk₁, zero_mul]
  have hk₂' : (B - 1) ^ (k₁ + k₂) = 0 := by rw [pow_add, hk₂, mul_zero]
  have hsub : Matrix.fromBlocks A 0 0 B - 1 = Matrix.fromBlocks (A - 1) 0 0 (B - 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hk12 : (Matrix.fromBlocks A 0 0 B - 1) ^ (k₁ + k₂) = 0 := by
    rw [hsub, fromBlocks_pow_diag, hk₁', hk₂']
    ext i j; rcases i with _ | _ <;> rcases j with _ | _ <;> simp
  rw [IsNilpotent.log_eq_sum hk12, IsNilpotent.log_eq_sum hk₁', IsNilpotent.log_eq_sum hk₂', hsub]
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks_pow_diag, Rat.smul_def]

/-- Direct-sum compatibility for `unipotentFundamental`. -/
theorem unipotentFundamental_fromBlocksGL (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    unipotentFundamental q hq (TauCeti.fromBlocksGL (C₁, C₂)) =
      TauCeti.fromBlocksGL (unipotentFundamental q hq C₁, unipotentFundamental q hq C₂) := by
  apply Units.ext
  rw [TauCeti.coe_fromBlocksGL, coe_unipotentFundamental, coe_unipotentFundamental,
    coe_unipotentFundamental, (fromBlocksGL_jordanFactors C₁ C₂).2, TauCeti.coe_fromBlocksGL,
    log_fromBlocks_diag (isNilpotent_unipotentFactor_sub_one C₁)
      (isNilpotent_unipotentFactor_sub_one C₂)]
  let X₁ := Matrix.scalar n (qLogFun q hq) *
    (IsNilpotent.log (unipotentFactor C₁ : Matrix n n ℂ)).map ι
  let X₂ := Matrix.scalar m (qLogFun q hq) *
    (IsNilpotent.log (unipotentFactor C₂ : Matrix m m ℂ)).map ι
  obtain ⟨k₁, hk₁⟩ := isNilpotent_scalar_mul_log (qLogFun q hq) C₁
  obtain ⟨k₂, hk₂⟩ := isNilpotent_scalar_mul_log (qLogFun q hq) C₂
  have hmul_arg : Matrix.scalar (n ⊕ m) (qLogFun q hq) *
      (Matrix.fromBlocks (IsNilpotent.log (unipotentFactor C₁ : Matrix n n ℂ)) 0 0
        (IsNilpotent.log (unipotentFactor C₂ : Matrix m m ℂ))).map ι =
      Matrix.fromBlocks X₁ 0 0 X₂ := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [X₁, X₂, Matrix.scalar_apply]
  have hk₁' : X₁ ^ (k₁ + k₂) = 0 := by rw [pow_add, hk₁, zero_mul]
  have hk₂' : X₂ ^ (k₁ + k₂) = 0 := by rw [pow_add, hk₂, mul_zero]
  have hk12 : (Matrix.fromBlocks X₁ 0 0 X₂) ^ (k₁ + k₂) = 0 := by
    rw [fromBlocks_pow_diag, hk₁', hk₂']
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  rw [hmul_arg, IsNilpotent.exp_eq_sum hk12, IsNilpotent.exp_eq_sum hk₁',
    IsNilpotent.exp_eq_sum hk₂']
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [fromBlocks_pow_diag, Rat.smul_def]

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

private def kroneckerOneLeftRingHom (R : Type*) [CommSemiring R] :
    Matrix n n R →+* Matrix (n × m) (n × m) R where
  toFun A := A ⊗ₖ (1 : Matrix m m R)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by simp [← Matrix.mul_kronecker_mul]
  map_zero' := by simp
  map_add' A B := by simp [Matrix.add_kronecker]

private def kroneckerOneRightRingHom (R : Type*) [CommSemiring R] :
    Matrix m m R →+* Matrix (n × m) (n × m) R where
  toFun B := (1 : Matrix n n R) ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by simp [← Matrix.mul_kronecker_mul]
  map_zero' := by simp
  map_add' A B := by simp [Matrix.kronecker_add]

omit hq in
private lemma kronecker_isSemisimple (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    Module.End.IsSemisimple ((Matrix.GeneralLinearGroup.kroneckerHom
      (semisimpleFactor C₁, semisimpleFactor C₂) : GL (n × m) ℂ) :
        Matrix (n × m) (n × m) ℂ).mulVecLin := by
  let b₁ := Pi.basisFun ℂ n
  let b₂ := Pi.basisFun ℂ m
  let b₁₂ := Pi.basisFun ℂ (n × m)
  let e : (n → ℂ) ⊗[ℂ] (m → ℂ) ≃ₗ[ℂ] (n × m → ℂ) := (b₁.tensorProduct b₂).equiv b₁₂ (Equiv.refl _)
  have he_inter (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
      e.toLinearMap ∘ₗ TensorProduct.map A.mulVecLin B.mulVecLin =
        (A ⊗ₖ B).mulVecLin ∘ₗ e.toLinearMap := by
    refine (b₁.tensorProduct b₂).ext fun ⟨i, j⟩ ↦ ?_
    have hA : A *ᵥ b₁ i = ∑ a, A a i • b₁ a := by
      ext a; simp [b₁, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    have hB : B *ᵥ b₂ j = ∑ b, B b j • b₂ b := by
      ext b; simp [b₂, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, mulVecLin_apply, mulVecLin_apply,
      hA, hB]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_sum, map_smul, ← Module.Basis.tensorProduct_apply, e,
      Module.Basis.equiv_apply, Equiv.refl_apply]
    ext ⟨a, b⟩
    have hinner : ∀ x, (∑ x₁, if a = x₁ ∧ b = x then A x₁ i else 0) =
        if b = x then A a i else 0 := fun x ↦ by by_cases hx : b = x <;> simp [hx]
    simp [b₁₂, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply, hinner, mul_comm]
  have hcongr : LinearMap.GeneralLinearGroup.congrLinearEquiv e
      (LinearMap.GeneralLinearGroup.tensorProduct
        (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₁))
        (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₂))) =
      Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.kroneckerHom
        (semisimpleFactor C₁, semisimpleFactor C₂)) := by
    apply Units.ext
    refine LinearMap.ext fun v ↦ ?_
    simpa [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
      LinearMap.GeneralLinearGroup.coe_tensorProduct, Matrix.GeneralLinearGroup.coe_toLin] using
      LinearMap.congr_fun (he_inter _ _) (e.symm v)
  have ht := LinearMap.GeneralLinearGroup.IsSemisimple.tensorProduct
    ((LinearMap.GeneralLinearGroup.isSemisimple_def
      (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₁))).mpr <| by
        rw [Matrix.GeneralLinearGroup.coe_toLin]; exact isSemisimple_semisimpleFactor C₁)
    ((LinearMap.GeneralLinearGroup.isSemisimple_def
      (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C₂))).mpr <| by
        rw [Matrix.GeneralLinearGroup.coe_toLin]; exact isSemisimple_semisimpleFactor C₂)
  have hs' := (LinearMap.GeneralLinearGroup.isSemisimple_congrLinearEquiv_iff e _).mpr ht
  rwa [← LinearMap.GeneralLinearGroup.congrLinearEquiv_apply, hcongr,
    LinearMap.GeneralLinearGroup.isSemisimple_def, Matrix.GeneralLinearGroup.coe_toLin] at hs'

omit hq in
private lemma kronecker_jordanFactors (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    semisimpleFactor (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) =
        Matrix.GeneralLinearGroup.kroneckerHom (semisimpleFactor C₁, semisimpleFactor C₂) ∧
      unipotentFactor (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) =
        Matrix.GeneralLinearGroup.kroneckerHom (unipotentFactor C₁, unipotentFactor C₂) := by
  have hu : IsNilpotent (((Matrix.GeneralLinearGroup.kroneckerHom
      (unipotentFactor C₁, unipotentFactor C₂) : GL (n × m) ℂ) :
        Matrix (n × m) (n × m) ℂ) - 1) := by
    have hprod : kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ) *
        kroneckerOneRightRingHom (n := n) ℂ ((unipotentFactor C₂ : Matrix m m ℂ) - 1) =
        (unipotentFactor C₁ : Matrix n n ℂ) ⊗ₖ ((unipotentFactor C₂ : Matrix m m ℂ) - 1) := by
      simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]
    have hsub : ((unipotentFactor C₁ : Matrix n n ℂ) ⊗ₖ (unipotentFactor C₂ : Matrix m m ℂ)) - 1 =
        kroneckerOneLeftRingHom (m := m) ℂ ((unipotentFactor C₁ : Matrix n n ℂ) - 1) +
          kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ) *
            kroneckerOneRightRingHom (n := n) ℂ ((unipotentFactor C₂ : Matrix m m ℂ) - 1) := by
      rw [hprod]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [kroneckerOneLeftRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] <;> ring
    have hcomm1 : Commute (kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ))
        (kroneckerOneRightRingHom (n := n) ℂ ((unipotentFactor C₂ : Matrix m m ℂ) - 1)) := by
      rw [Commute, SemiconjBy]
      simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]
    have hcomm2 : Commute
        (kroneckerOneLeftRingHom (m := m) ℂ ((unipotentFactor C₁ : Matrix n n ℂ) - 1))
        (kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ) *
          kroneckerOneRightRingHom (n := n) ℂ ((unipotentFactor C₂ : Matrix m m ℂ) - 1)) :=
      Commute.mul_right (((Commute.sub_left (Commute.refl _) (Commute.one_left _))).map _)
        (by rw [Commute, SemiconjBy]
            simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul])
    obtain ⟨k, hk⟩ :=
      (isNilpotent_unipotentFactor_sub_one C₂).map (kroneckerOneRightRingHom (n := n) ℂ)
    rw [Matrix.GeneralLinearGroup.coe_kroneckerHom, hsub]
    exact hcomm2.isNilpotent_add
      ((isNilpotent_unipotentFactor_sub_one C₁).map (kroneckerOneLeftRingHom (m := m) ℂ))
      ⟨k, by rw [hcomm1.mul_pow, hk, mul_zero]⟩
  have heq := eq_jordanFactors_iff _ _ _ (kronecker_isSemisimple C₁ C₂) hu
    ((Commute.prod (commute_semisimpleFactor_unipotentFactor C₁)
      (commute_semisimpleFactor_unipotentFactor C₂)).map Matrix.GeneralLinearGroup.kroneckerHom)
    (by rw [← map_mul, Prod.mk_mul_mk, semisimpleFactor_mul_unipotentFactor,
      semisimpleFactor_mul_unipotentFactor])
  exact ⟨heq.1.symm, heq.2.symm⟩

omit hq in
private lemma log_kronecker_map (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    (IsNilpotent.log ((unipotentFactor C₁ : Matrix n n ℂ) ⊗ₖ
        (unipotentFactor C₂ : Matrix m m ℂ))).map ι =
      kroneckerOneLeftRingHom (m := m) 𝓜
          ((IsNilpotent.log (unipotentFactor C₁ : Matrix n n ℂ)).map ι) +
        kroneckerOneRightRingHom (n := n) 𝓜
          ((IsNilpotent.log (unipotentFactor C₂ : Matrix m m ℂ)).map ι) := by
  have hcomm_mat : Commute
      (kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ))
      (kroneckerOneRightRingHom (n := n) ℂ (unipotentFactor C₂ : Matrix m m ℂ)) := by
    rw [Commute, SemiconjBy]
    simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]
  have hmul : (unipotentFactor C₁ : Matrix n n ℂ) ⊗ₖ (unipotentFactor C₂ : Matrix m m ℂ) =
      kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ) *
        kroneckerOneRightRingHom (n := n) ℂ (unipotentFactor C₂ : Matrix m m ℂ) := by
    simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]
  have hn1 : IsNilpotent
      (kroneckerOneLeftRingHom (m := m) ℂ (unipotentFactor C₁ : Matrix n n ℂ) - 1) := by
    rw [← map_one (kroneckerOneLeftRingHom (m := m) ℂ), ← map_sub]
    exact (isNilpotent_unipotentFactor_sub_one C₁).map _
  have hn2 : IsNilpotent
      (kroneckerOneRightRingHom (n := n) ℂ (unipotentFactor C₂ : Matrix m m ℂ) - 1) := by
    rw [← map_one (kroneckerOneRightRingHom (n := n) ℂ), ← map_sub]
    exact (isNilpotent_unipotentFactor_sub_one C₂).map _
  rw [hmul, IsNilpotent.log_mul_of_commute hcomm_mat hn1 hn2,
    ← IsNilpotent.map_log (isNilpotent_unipotentFactor_sub_one C₁)
      (kroneckerOneLeftRingHom (m := m) ℂ),
    ← IsNilpotent.map_log (isNilpotent_unipotentFactor_sub_one C₂)
      (kroneckerOneRightRingHom (n := n) ℂ)]
  refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, h1, h2]

omit hq in
private lemma isNilpotent_scalar_mul_hom {k : Type*} [Fintype k] [DecidableEq k]
    (r : 𝓜) {L : Matrix k k ℂ} (hL : IsNilpotent L)
    (f : Matrix k k 𝓜 →+* Matrix (n × m) (n × m) 𝓜) :
    IsNilpotent (Matrix.scalar (n × m) r * f (L.map ι)) := by
  obtain ⟨d, hd⟩ := (hL.map (algebraMap ℂ 𝓜).mapMatrix).map f
  refine ⟨d, ?_⟩
  rw [(Matrix.scalar_commute r (fun _ ↦ Commute.all _ _) _).mul_pow]
  simpa [RingHom.mapMatrix_apply] using
    congrArg (fun M : Matrix (n × m) (n × m) 𝓜 ↦ Matrix.scalar (n × m) r ^ d * M) hd

/-- The unipotent factor of a tensor product equals the Kronecker product of the unipotent
factors. -/
theorem unipotentFundamental_kroneckerHom (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    unipotentFundamental q hq (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) =
      Matrix.GeneralLinearGroup.kroneckerHom
        (unipotentFundamental q hq C₁, unipotentFundamental q hq C₂) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_kroneckerHom, coe_unipotentFundamental,
    coe_unipotentFundamental, coe_unipotentFundamental, (kronecker_jordanFactors C₁ C₂).2,
    Matrix.GeneralLinearGroup.coe_kroneckerHom, log_kronecker_map C₁ C₂]
  let L₁ := (IsNilpotent.log (unipotentFactor C₁ : Matrix n n ℂ)).map ι
  let L₂ := (IsNilpotent.log (unipotentFactor C₂ : Matrix m m ℂ)).map ι
  let A₁ := Matrix.scalar (n × m) (qLogFun q hq) * kroneckerOneLeftRingHom (m := m) 𝓜 L₁
  let A₂ := Matrix.scalar (n × m) (qLogFun q hq) * kroneckerOneRightRingHom (n := n) 𝓜 L₂
  have hcomm_lr : Commute (kroneckerOneLeftRingHom (m := m) 𝓜 L₁)
      (kroneckerOneRightRingHom (n := n) 𝓜 L₂) := by
    rw [Commute, SemiconjBy]
    simp [kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]
  have hcomm_L : Commute A₁ A₂ := Commute.mul_left
    (Commute.mul_right (Commute.refl _) (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _))
    ((Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _).symm.mul_right hcomm_lr)
  have h1 : IsNilpotent.exp A₁ = kroneckerOneLeftRingHom (m := m) 𝓜
      (IsNilpotent.exp (Matrix.scalar n (qLogFun q hq) * L₁)) := by
    rw [show A₁ = kroneckerOneLeftRingHom (m := m) 𝓜 (Matrix.scalar n (qLogFun q hq) * L₁) by
      refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
      simp [A₁, kroneckerOneLeftRingHom, Matrix.scalar_apply, mul_assoc],
      ← IsNilpotent.map_exp (isNilpotent_scalar_mul_log (qLogFun q hq) C₁) _]
  have h2 : IsNilpotent.exp A₂ = kroneckerOneRightRingHom (n := n) 𝓜
      (IsNilpotent.exp (Matrix.scalar m (qLogFun q hq) * L₂)) := by
    rw [show A₂ = kroneckerOneRightRingHom (n := n) 𝓜 (Matrix.scalar m (qLogFun q hq) * L₂) by
      refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
      simp [A₂, kroneckerOneRightRingHom, Matrix.scalar_apply, mul_left_comm],
      ← IsNilpotent.map_exp (isNilpotent_scalar_mul_log (qLogFun q hq) C₂) _]
  rw [mul_add]; change IsNilpotent.exp (A₁ + A₂) = _
  rw [IsNilpotent.exp_add_of_commute hcomm_L
    (isNilpotent_scalar_mul_hom (qLogFun q hq)
      (IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C₁)) _)
    (isNilpotent_scalar_mul_hom (qLogFun q hq)
      (IsNilpotent.isNilpotent_log (isNilpotent_unipotentFactor_sub_one C₂)) _), h1, h2]
  simp [L₁, L₂, kroneckerOneLeftRingHom, kroneckerOneRightRingHom, ← Matrix.mul_kronecker_mul]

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
  have hv_eig : (semisimpleFactor C₁ : Matrix n n ℂ) *ᵥ v = μ • v := by
    rwa [← maxGenEigenspace_semisimpleFactor_eq,
      (isSemisimple_semisimpleFactor C₁).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at hv
  have hw_eig : (semisimpleFactor C₂ : Matrix m m ℂ) *ᵥ w = ν • w := by
    rwa [← maxGenEigenspace_semisimpleFactor_eq,
      (isSemisimple_semisimpleFactor C₂).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff] at hw
  have h12 : (Matrix.GeneralLinearGroup.kroneckerHom
      (semisimpleFundamental q hq C₁, semisimpleFundamental q hq C₂) :
        Matrix (n × m) (n × m) 𝓜) *ᵥ (fun p ↦ ι (v p.1 * w p.2)) =
      (qCharFun q hq (Units.mk0 μ hμ) * qCharFun q hq (Units.mk0 ν hν)) •
        (fun p ↦ ι (v p.1 * w p.2)) := by
    rw [Matrix.GeneralLinearGroup.coe_kroneckerHom, coe_semisimpleFundamental,
      coe_semisimpleFundamental, ← scalarOn_semisimpleFactor_eq C₁ _,
      ← scalarOn_semisimpleFactor_eq C₂ _]
    have hkron := Matrix.kronecker_scalarOn_mulVec (Module.End.iSup_maxGenEigenspace_eq_top _)
      (Module.End.iSup_maxGenEigenspace_eq_top _)
      (fun α ↦ if h : α = 0 then 1 else qCharFun q hq (Units.mk0 α h))
      (fun α ↦ if h : α = 0 then 1 else qCharFun q hq (Units.mk0 α h)) hv_eig hw_eig
    rw [dite_eq_of_not hμ, dite_eq_of_not hν] at hkron
    exact hkron
  have h_inv_eig : (((semisimpleFundamental q hq
      (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)))⁻¹ : GL (n × m) 𝓜) :
        Matrix (n × m) (n × m) 𝓜) *ᵥ (fun p ↦ ι (v p.1 * w p.2)) =
      (qCharFun q hq (Units.mk0 μ hμ * Units.mk0 ν hν))⁻¹ •
        (fun p ↦ ι (v p.1 * w p.2)) := by
    rw [coe_inv_semisimpleFundamental, ← scalarOn_semisimpleFactor_eq,
      (kronecker_jordanFactors C₁ C₂).1, Matrix.GeneralLinearGroup.coe_kroneckerHom]
    have hkron := Matrix.scalarOn_kronecker_mulVec
      (A := (semisimpleFactor C₁ : Matrix n n ℂ)) (B := (semisimpleFactor C₂ : Matrix m m ℂ))
      (Module.End.iSup_maxGenEigenspace_eq_top _)
      (fun α ↦ if h : α = 0 then 1 else (qCharFun q hq (Units.mk0 α h))⁻¹) hv_eig hw_eig
    have hmn : μ * ν ≠ 0 := mul_ne_zero hμ hν
    rw [dite_eq_of_not hmn,
      show Units.mk0 (μ * ν) hmn = Units.mk0 μ hμ * Units.mk0 ν hν by ext; simp] at hkron
    exact hkron
  rw [constantFundamentalTensorFactor_eq_semisimple, Units.val_mul, ← Matrix.mulVec_mulVec, h12,
    Matrix.mulVec_smul, h_inv_eig, smul_smul, ← div_eq_mul_inv, ← qCharEllipticFactorFun_def]

/-- The tensor comparison factor is invariant under `rescale q`. -/
theorem map_rescale_constantFundamentalTensorFactor (C₁ : GL n ℂ) (C₂ : GL m ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (constantFundamentalTensorFactor q hq C₁ C₂) =
      constantFundamentalTensorFactor q hq C₁ C₂ := by
  have hkron_rescale : ∀ g : GL n 𝓜 × GL m 𝓜,
      Matrix.GeneralLinearGroup.map (rescale q).toRingHom
          (Matrix.GeneralLinearGroup.kroneckerHom g) =
        Matrix.GeneralLinearGroup.kroneckerHom
          (Matrix.GeneralLinearGroup.map (rescale q).toRingHom g.1,
            Matrix.GeneralLinearGroup.map (rescale q).toRingHom g.2) := by
    intro g
    apply Units.ext
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.GeneralLinearGroup.map_apply]
  have hkron_const : Matrix.GeneralLinearGroup.map ι
      (Matrix.GeneralLinearGroup.kroneckerHom (C₁, C₂)) =
      Matrix.GeneralLinearGroup.kroneckerHom
        (Matrix.GeneralLinearGroup.map ι C₁, Matrix.GeneralLinearGroup.map ι C₂) := by
    apply Units.ext
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.GeneralLinearGroup.map_apply]
  rw [constantFundamentalTensorFactor, map_mul, map_inv, map_rescale_constantFundamental,
    hkron_rescale, map_rescale_constantFundamental, map_rescale_constantFundamental,
    ← Prod.mk_mul_mk, Matrix.GeneralLinearGroup.kroneckerHom.map_mul, ← hkron_const,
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

omit hq in
private lemma mulVecLin_aeval {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval M p).mulVecLin = Polynomial.aeval M.mulVecLin p := by
  have hpow : ∀ k : ℕ, (M ^ k).mulVecLin = M.mulVecLin ^ k := fun k ↦ by
    induction k with
    | zero => ext v i; simp
    | succ k ih =>
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      rw [pow_succ', pow_succ', mulVecLin_apply, ← Matrix.mulVec_mulVec]
      change M.mulVecLin ((M ^ k).mulVecLin v) i = _
      rw [ih]; rfl
  induction p using Polynomial.induction_on with
  | C a => ext v i; simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a _ =>
    rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Polynomial.aeval_X_pow]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one, hpow]

omit hq in
private lemma isNilpotent_inv_unipotentFactor_sub_one (C : GL n ℂ) :
    IsNilpotent ((((unipotentFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ) - 1) := by
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff, map_inv, unipotentFactor,
    MulEquiv.apply_symm_apply]
  exact (LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart _).inv

omit hq in
private lemma inverseTranspose_jordanFactors (C : GL n ℂ) :
    semisimpleFactor (Matrix.GeneralLinearGroup.inverseTranspose C) =
        Matrix.GeneralLinearGroup.inverseTranspose (semisimpleFactor C) ∧
      unipotentFactor (Matrix.GeneralLinearGroup.inverseTranspose C) =
        Matrix.GeneralLinearGroup.inverseTranspose (unipotentFactor C) := by
  have hss : Module.End.IsSemisimple ((Matrix.GeneralLinearGroup.inverseTranspose
      (semisimpleFactor C) : GL n ℂ) : Matrix n n ℂ).mulVecLin := by
    have hs_inv : LinearMap.GeneralLinearGroup.IsSemisimple
        (Matrix.GeneralLinearGroup.toLin (semisimpleFactor C)⁻¹) := by
      rw [map_inv]
      exact ((LinearMap.GeneralLinearGroup.isSemisimple_def _).mpr <| by
        rw [Matrix.GeneralLinearGroup.coe_toLin]; exact isSemisimple_semisimpleFactor C).inv
    rw [LinearMap.GeneralLinearGroup.isSemisimple_def,
      Matrix.GeneralLinearGroup.coe_toLin] at hs_inv
    let p := minpoly ℂ (((semisimpleFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVecLin
    have haeval : Polynomial.aeval (((semisimpleFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ) p = 0 := by
      have h : (Polynomial.aeval (((semisimpleFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ) p).mulVecLin =
          0 := by rw [mulVecLin_aeval]; exact minpoly.aeval ℂ _
      ext i j; simpa [Matrix.mulVec_single] using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs_inv.minpoly_squarefree ?_
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← mulVecLin_aeval, Matrix.aeval_transpose,
      haeval, Matrix.transpose_zero]; simp
  obtain ⟨k, hk⟩ := isNilpotent_inv_unipotentFactor_sub_one C
  have hu : IsNilpotent (((Matrix.GeneralLinearGroup.inverseTranspose
      (unipotentFactor C) : GL n ℂ) : Matrix n n ℂ) - 1) := ⟨k, by
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← Matrix.transpose_one,
      ← Matrix.transpose_sub, ← Matrix.transpose_pow, hk, Matrix.transpose_zero]⟩
  have heq := eq_jordanFactors_iff _ _ _ hss hu
    ((commute_semisimpleFactor_unipotentFactor C).map Matrix.GeneralLinearGroup.inverseTranspose)
    (by rw [← map_mul, semisimpleFactor_mul_unipotentFactor])
  exact ⟨heq.1.symm, heq.2.symm⟩

omit hq in
private lemma log_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsNilpotent (A - 1)) :
    IsNilpotent.log Aᵀ = (IsNilpotent.log A)ᵀ := by
  obtain ⟨k, hk⟩ := hA
  have hA1 : Aᵀ - 1 = (A - 1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
  have hpowT (x : ℕ) : (Aᵀ - 1) ^ x = ((A - 1) ^ x)ᵀ := by rw [hA1, ← Matrix.transpose_pow]
  have hkT : (Aᵀ - 1) ^ k = 0 := by rw [hpowT, hk, Matrix.transpose_zero]
  rw [IsNilpotent.log_eq_sum hkT, IsNilpotent.log_eq_sum hk]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, hpowT]

/-- Compatibility of `unipotentFundamental` with `inverseTranspose`. -/
theorem unipotentFundamental_inverseTranspose (C : GL n ℂ) :
    unipotentFundamental q hq (Matrix.GeneralLinearGroup.inverseTranspose C) =
      Matrix.GeneralLinearGroup.inverseTranspose (unipotentFundamental q hq C) := by
  apply Units.ext
  rw [coe_unipotentFundamental, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    (inverseTranspose_jordanFactors C).2, Matrix.GeneralLinearGroup.coe_inverseTranspose]
  have hlog : (IsNilpotent.log (((unipotentFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ)ᵀ).map ι =
      -(((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι)ᵀ) := by
    rw [log_transpose _ (isNilpotent_inv_unipotentFactor_sub_one C)]
    have hlog_inv : IsNilpotent.log (((unipotentFactor C)⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        -IsNilpotent.log (unipotentFactor C : Matrix n n ℂ) := by
      simpa [_root_.zpow_neg_one, neg_one_zsmul] using
        Units.log_zpow (unipotentFactor C) (isNilpotent_unipotentFactor_sub_one C) (-1)
    rw [hlog_inv]; refine Matrix.ext fun i j ↦ ?_; simp
  have harg : Matrix.scalar n (qLogFun q hq) *
      -(((IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι)ᵀ) =
      (-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι))ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.map_apply]
    exact mul_neg _ _
  obtain ⟨k, hk_neg⟩ := (isNilpotent_scalar_mul_log (qLogFun q hq) C).neg
  have hk_negT : ((-(Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι))ᵀ) ^ k = 0 := by
    rw [← Matrix.transpose_pow, hk_neg, Matrix.transpose_zero]
  have hpow_negT (x : ℕ) : ((-(Matrix.scalar n (qLogFun q hq) *
      (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι))ᵀ) ^ x =
      ((-(Matrix.scalar n (qLogFun q hq) *
        (IsNilpotent.log (unipotentFactor C : Matrix n n ℂ)).map ι)) ^ x)ᵀ :=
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
  let φInv : ℂ → 𝓜 := fun ν ↦ if h : ν = 0 then 1 else (qCharFun q hq (Units.mk0 ν h))⁻¹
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
  change (((Matrix.GeneralLinearGroup.inverseTranspose C : GL n ℂ) : Matrix n n ℂ).scalarOn φInv *
      ((C : Matrix n n ℂ).scalarOn φInv)ᵀ) *ᵥ (ι ∘ v) = _
  rw [hT, hinvT, ← Matrix.scalarOn_mul hT_top,
    Matrix.scalarOn_mulVec_of_mem_maxGenEigenspace hT_top _ hv, Pi.mul_apply]
  dsimp only [φInv]
  rw [dite_eq_of_not hμ, dite_eq_of_not (inv_ne_zero hμ), hμ_inv, ← _root_.mul_inv,
    qCharFun_mul_inv_eq]

/-- The dual comparison factor is invariant under `rescale q`. -/
theorem map_rescale_constantFundamentalDualFactor (C : GL n ℂ) :
    Matrix.GeneralLinearGroup.map (rescale q).toRingHom
        (constantFundamentalDualFactor q hq C) =
      constantFundamentalDualFactor q hq C := by
  rw [constantFundamentalDualFactor, map_mul, map_inv, map_rescale_constantFundamental,
    map_inverseTranspose (rescale q).toRingHom, map_rescale_constantFundamental, map_mul,
    ← map_inverseTranspose ι, _root_.mul_inv_rev, mul_assoc,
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
