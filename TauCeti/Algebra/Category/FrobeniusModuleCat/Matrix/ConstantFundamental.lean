/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.SemisimpleEval
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Data.Matrix.Block
import TauCeti.RingTheory.Nilpotent.Pi

/-!
# Fundamental solutions of constant difference systems

For `C : GL ι K` over an algebraically closed field `K` and a commutative `K`-algebra `M` with
character map `e : Kˣ → Mˣ`, the semisimple factor `semisimpleFundamental e C` acts by `e c` on
each `c`-eigenspace of `C.semisimplePart`. When `K` has characteristic zero, `M` is a `ℚ`-algebra,
and `ℓ : M` is a logarithm, `unipotentFundamental ℓ C = exp (ℓ • log C_u)` gives the unipotent
factor, and `constantFundamental e ℓ C = semisimpleFundamental e C * unipotentFundamental ℓ C`
in `GL ι M`.

When `σ : M →ₐ[K] M` satisfies `σ (e c) = c • e c` on eigenvalues of `C.semisimplePart` and
`σ ℓ = ℓ + 1` (when `C.unipotentPart ≠ 1`), we obtain
`σ (constantFundamental e ℓ C) = C * constantFundamental e ℓ C`, along with compatibility under
conjugacy and block-diagonal direct sums and `σ`-invariance of ratios of fundamental solutions.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §1.2.
-/

public section

namespace TauCeti

open Matrix Matrix.GeneralLinearGroup

section Semisimple

variable {K M : Type*} [Field K] [IsAlgClosed K] [CommRing M] [Algebra K M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private theorem iSup_eigenspace_toLin_semisimplePart (C : GL ι K) :
    ⨆ α : K, Module.End.eigenspace (toLin C.semisimplePart : Module.End K (ι → K)) α = ⊤ :=
  ((LinearMap.GeneralLinearGroup.isSemisimple_def _).mp
    (isSemisimple_toLin_semisimplePart C)).iSup_eigenspace_eq_top

private theorem semisimpleEval_extend_mul_eq_one (e₁ e₂ : Kˣ → Mˣ) (C : GL ι K)
    (h : ∀ c, e₁ c * e₂ c = 1) :
    semisimpleEval (Function.extend Units.val (fun c ↦ (e₁ c : M)) 1)
        (toLin C.semisimplePart : Module.End K (ι → K)) *
      semisimpleEval (Function.extend Units.val (fun c ↦ (e₂ c : M)) 1)
        (toLin C.semisimplePart : Module.End K (ι → K)) = 1 := by
  have hS := iSup_eigenspace_toLin_semisimplePart C
  rw [semisimpleEval_mul hS, ← semisimpleEval_one hS]
  refine congrArg (semisimpleEval · _) (funext fun α ↦ ?_)
  by_cases hα : α = 0
  · subst hα
    simp
  · set c := Units.mk0 α hα
    rw [(Units.val_mk0 hα).symm,
      Units.val_injective.extend_apply (fun c ↦ (e₁ c : M)) 1 c,
      Units.val_injective.extend_apply (fun c ↦ (e₂ c : M)) 1 c,
      ← Units.val_mul, h c, Units.val_one]

/-- The semisimple factor of the fundamental solution, acting by `e c` on the `c`-eigenspace of
`C.semisimplePart`. -/
noncomputable def semisimpleFundamental (e : Kˣ → Mˣ) (C : GL ι K) : GL ι M where
  val := semisimpleEval (Function.extend Units.val (fun c ↦ (e c : M)) 1)
    (toLin C.semisimplePart : Module.End K (ι → K))
  inv := semisimpleEval (Function.extend Units.val (fun c ↦ (((e c)⁻¹ : Mˣ) : M)) 1)
    (toLin C.semisimplePart : Module.End K (ι → K))
  val_inv := semisimpleEval_extend_mul_eq_one e (fun c ↦ (e c)⁻¹) C (fun c ↦ mul_inv_cancel (e c))
  inv_val := semisimpleEval_extend_mul_eq_one (fun c ↦ (e c)⁻¹) e C (fun c ↦ inv_mul_cancel (e c))

/-- Underlying matrix of `semisimpleFundamental e C`. -/
@[simp]
theorem coe_semisimpleFundamental (e : Kˣ → Mˣ) (C : GL ι K) :
    (semisimpleFundamental e C : Matrix ι ι M) =
      semisimpleEval (Function.extend Units.val (fun c ↦ (e c : M)) 1)
        (toLin C.semisimplePart : Module.End K (ι → K)) :=
  (rfl)

private theorem commute_semisimpleFundamental_of_commute (e : Kˣ → Mˣ) (C : GL ι K)
    {A : Matrix ι ι K} (hA : Commute A (C.semisimplePart : Matrix ι ι K)) :
    Commute (A.map (algebraMap K M)) (semisimpleFundamental e C : Matrix ι ι M) := by
  rw [coe_semisimpleFundamental]
  exact map_mul_semisimpleEval_eq_of_mul_eq (iSup_eigenspace_toLin_semisimplePart C)
    (iSup_eigenspace_toLin_semisimplePart C) _
    (by rw [coe_toLin, Matrix.toMatrix'_mulVecLin, hA.eq])

/-- On a `c`-eigenvector of `C.semisimplePart`, `semisimpleFundamental e C` acts by `e c`. -/
theorem semisimpleFundamental_mulVec_of_mem_eigenspace (e : Kˣ → Mˣ) (C : GL ι K) (c : Kˣ)
    {v : ι → K}
    (hv : v ∈ Module.End.eigenspace (toLin C.semisimplePart : Module.End K (ι → K)) (c : K)) :
    (semisimpleFundamental e C : Matrix ι ι M) *ᵥ (algebraMap K M ∘ v) =
      (e c : M) • (algebraMap K M ∘ v) := by
  rw [coe_semisimpleFundamental,
    semisimpleEval_mulVec_of_mem_eigenspace (iSup_eigenspace_toLin_semisimplePart C) _ hv,
    Units.val_injective.extend_apply (fun c ↦ (e c : M)) 1 c]

/-- For `e 1 = 1`, the semisimple factor of the identity matrix is the identity. -/
@[simp]
theorem semisimpleFundamental_one {e : Kˣ → Mˣ} (he1 : e 1 = 1) :
    semisimpleFundamental e (1 : GL ι K) = 1 := by
  apply Units.ext
  rw [coe_semisimpleFundamental, semisimplePart_one, map_one]
  refine ((eq_semisimpleEval_iff
    (Module.End.isSemisimple_id (R := K) (M := ι → K)).iSup_eigenspace_eq_top
    (Function.extend Units.val (fun c ↦ (e c : M)) 1)).mpr fun α v hv ↦ ?_).symm
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hv' : (1 : K) • v = α • v := by
    simpa only [Module.End.mem_eigenspace_iff, Units.val_one, Module.End.one_eq_id,
      LinearMap.id_apply, one_smul] using Module.End.mem_eigenspace_iff.mp hv
  have hα : α = 1 := (smul_left_injective K hv₀ hv').symm
  subst hα
  have h1 := Units.val_injective.extend_apply (fun c ↦ (e c : M)) 1 1
  rw [Units.val_one] at h1
  rw [h1, he1]
  simp

/-- Difference equation for `semisimpleFundamental`: `σ (E_{Cₛ}) = Cₛ E_{Cₛ}`. -/
theorem map_semisimpleFundamental (σ : M →ₐ[K] M) {e : Kˣ → Mˣ} {C : GL ι K}
    (he : ∀ c : Kˣ,
      Module.End.HasEigenvalue (toLin C.semisimplePart : Module.End K (ι → K)) (c : K) →
        σ (e c : M) = algebraMap K M c * (e c : M)) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (semisimpleFundamental e C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C.semisimplePart *
        semisimpleFundamental e C := by
  have hS := iSup_eigenspace_toLin_semisimplePart C
  apply Units.ext
  rw [Units.val_mul, val_map_apply, val_map_apply, coe_semisimpleFundamental]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_semisimpleEval σ]
  refine eq_of_mulVec_eigenspace hS fun α v hv ↦ ?_
  rw [semisimpleEval_mulVec_of_mem_eigenspace hS _ hv, ← Matrix.mulVec_mulVec,
    semisimpleEval_mulVec_of_mem_eigenspace hS _ hv, Matrix.mulVec_smul]
  have hmap : (C.semisimplePart : Matrix ι ι K).map (algebraMap K M) *ᵥ (algebraMap K M ∘ v) =
      algebraMap K M ∘ ((C.semisimplePart : Matrix ι ι K) *ᵥ v) :=
    funext fun i ↦ (RingHom.map_mulVec (algebraMap K M) _ _ i).symm
  rw [hmap]
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hα₀ : α ≠ 0 := by
    rintro rfl
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    rw [zero_smul] at hv'
    exact hv₀ ((toLin C.semisimplePart).toLinearEquiv.injective (by simpa using hv'))
  set c := Units.mk0 α hα₀
  have heig : Module.End.HasEigenvalue (toLin C.semisimplePart : Module.End K (ι → K)) (c : K) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩
  have hSv : (C.semisimplePart : Matrix ι ι K) *ᵥ v = (c : K) • v := by
    rw [Units.val_mk0 hα₀]
    simpa only [Module.End.mem_eigenspace_iff, coe_toLin, Matrix.mulVecLin_apply] using hv
  rw [hSv, ← Units.val_mk0 hα₀, Function.comp_apply]
  simp_rw [Units.val_injective.extend_apply (fun c ↦ (e c : M)) 1 (Units.mk0 α hα₀)]
  rw [he c heig]
  ext i
  simp [smul_eq_mul, map_mul]
  ring

/-- Conjugating a constant system conjugates the semisimple factor of its fundamental solution. -/
theorem semisimpleFundamental_conj (e : Kˣ → Mˣ) (P C : GL ι K) :
    semisimpleFundamental e (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * semisimpleFundamental e C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr <| Units.ext <| by
    have hH : (P : Matrix ι ι K) * (C.semisimplePart : Matrix ι ι K) =
        ((P * C * P⁻¹).semisimplePart : Matrix ι ι K) * (P : Matrix ι ι K) := by
      simp [semisimplePart_conj, Matrix.mul_assoc]
    rw [Units.val_mul, Units.val_mul, val_map_apply, coe_semisimpleFundamental,
      coe_semisimpleFundamental]
    exact (map_mul_semisimpleEval_eq_of_mul_eq (iSup_eigenspace_toLin_semisimplePart C)
      (iSup_eigenspace_toLin_semisimplePart (P * C * P⁻¹)) _
      (by rw [coe_toLin, coe_toLin, Matrix.toMatrix'_mulVecLin,
        Matrix.toMatrix'_mulVecLin, hH])).symm

/-- The semisimple factor of a block-diagonal system is block diagonal. -/
theorem semisimpleFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ]
    (e : Kˣ → Mˣ) (C : GL ι K) (D : GL κ K) :
    semisimpleFundamental e (fromBlocksGL (C, D)) =
      fromBlocksGL (semisimpleFundamental e C, semisimpleFundamental e D) := by
  apply Units.ext
  rw [coe_fromBlocksGL, coe_semisimpleFundamental, coe_semisimpleFundamental,
    coe_semisimpleFundamental]
  exact (semisimpleEval_fromBlocks _
    (iSup_eigenspace_toLin_semisimplePart C) (iSup_eigenspace_toLin_semisimplePart D)
    (by rw [semisimplePart_fromBlocksGL, coe_toLin, coe_toLin, coe_toLin,
      Matrix.toMatrix'_mulVecLin, Matrix.toMatrix'_mulVecLin, Matrix.toMatrix'_mulVecLin,
      coe_fromBlocksGL])).symm

end Semisimple

section Unipotent

variable {K M : Type*} [Field K] [CharZero K] [CommRing M] [Algebra K M] [Algebra ℚ M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private theorem isNilpotent_unipotentLog (C : GL ι K) :
    IsNilpotent (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)) :=
  IsNilpotent.isNilpotent_log C.isNilpotent_unipotentPart_sub_one

omit [Algebra ℚ M] in
private theorem isNilpotent_smul_map_unipotentLog (ℓ : M) (C : GL ι K) :
    IsNilpotent (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map (algebraMap K M)) := by
  have h := ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))).smul ℓ
  rwa [RingHom.mapMatrix_apply] at h

/-- The unipotent factor of the fundamental solution: `exp (ℓ • log C_u)`. -/
noncomputable def unipotentFundamental (ℓ : M) (C : GL ι K) : GL ι M :=
  expSMulHom M ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M)))
    (Multiplicative.ofAdd ℓ)

/-- Underlying matrix of `unipotentFundamental ℓ C`. -/
@[simp]
theorem coe_unipotentFundamental (ℓ : M) (C : GL ι K) :
    (unipotentFundamental ℓ C : Matrix ι ι M) =
      IsNilpotent.exp (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map
        (algebraMap K M)) := by
  rw [unipotentFundamental, coe_expSMulHom, toAdd_ofAdd, RingHom.mapMatrix_apply]

/-- The unipotent factor of the identity matrix is the identity. -/
@[simp]
theorem unipotentFundamental_one (ℓ : M) :
    unipotentFundamental ℓ (1 : GL ι K) = 1 :=
  Units.ext <| by simp [coe_unipotentFundamental]

/-- Difference equation for `unipotentFundamental`: `σ (E_{C_u}) = C_u E_{C_u}`. -/
theorem map_unipotentFundamental (σ : M →ₐ[K] M) {ℓ : M} {C : GL ι K}
    (hℓ : C.unipotentPart ≠ 1 → σ ℓ = ℓ + 1) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (unipotentFundamental ℓ C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C.unipotentPart *
        unipotentFundamental ℓ C := by
  by_cases hC : C.unipotentPart = 1
  · have hu : unipotentFundamental ℓ C = 1 := Units.ext <| by
      simp [coe_unipotentFundamental, hC]
    rw [hu, hC, map_one, map_one, mul_one]
  have hℓ' := hℓ hC
  let hL := (isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))
  have hmap : Matrix.GeneralLinearGroup.map σ.toRingHom (unipotentFundamental ℓ C) =
      expSMulHom M hL (Multiplicative.ofAdd (σ ℓ)) := Units.ext <| by
    have h := congrArg Units.val (map_expSMulHom M hL (RingHom.mapMatrix σ.toRingHom) σ.toRingHom
      (fun _ _ ↦ by ext i j; simp) (Multiplicative.ofAdd ℓ))
    simp only [Units.coe_map, coe_expSMulHom, toAdd_ofAdd, RingHom.coe_toMonoidHom,
      RingHom.mapMatrix_apply] at h
    rw [val_map_apply, coe_unipotentFundamental, coe_expSMulHom, toAdd_ofAdd,
      RingHom.mapMatrix_apply, h]
    congr 2; ext i j; simp [AlgHom.commutes]
  rw [hmap, hℓ', add_comm, ofAdd_add, map_mul, expSMulHom_ofAdd_one]
  refine congrArg (· * unipotentFundamental ℓ C) <| Units.ext ?_
  rw [coe_nilpotentExpUnit, val_map_apply, ← RingHom.mapMatrix_apply (algebraMap K M),
    ← IsNilpotent.map_exp (isNilpotent_unipotentLog C) (RingHom.mapMatrix (algebraMap K M)),
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    IsNilpotent.exp_log C.isNilpotent_unipotentPart_sub_one]

/-- Conjugating a constant system conjugates the unipotent factor of its fundamental solution. -/
theorem unipotentFundamental_conj (ℓ : M) (P C : GL ι K) :
    unipotentFundamental ℓ (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * unipotentFundamental ℓ C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ := by
  let Q : GL ι M := Matrix.GeneralLinearGroup.map (algebraMap K M) P
  let φ : Matrix ι ι M →+* Matrix ι ι M :=
    (MulSemiringAction.toRingEquiv (ConjAct (Matrix ι ι M)ˣ) (Matrix ι ι M)
      (ConjAct.toConjAct Q)).toRingHom
  have hφ (X : Matrix ι ι M) :
      φ X = (Q : Matrix ι ι M) * X * ((Q⁻¹ : GL ι M) : Matrix ι ι M) := by
    simp only [φ, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      MulSemiringAction.toRingEquiv_apply_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental, coe_unipotentFundamental,
    unipotentPart_conj, Units.val_mul, Units.val_mul, Units.log_conj P]
  have hexp := IsNilpotent.map_exp (isNilpotent_smul_map_unipotentLog ℓ C) φ
  rw [hφ, hφ] at hexp
  have hQinv : ((Q⁻¹ : GL ι M) : Matrix ι ι M) =
      ((P⁻¹ : GL ι K) : Matrix ι ι K).map (algebraMap K M) := by
    dsimp [Q]; rw [← map_inv, val_map_apply]
  rw [hexp]
  congr 1
  simp only [Q, val_map_apply, hQinv, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The unipotent factor of a block-diagonal system is block diagonal. -/
theorem unipotentFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ]
    (ℓ : M) (C : GL ι K) (D : GL κ K) :
    unipotentFundamental ℓ (fromBlocksGL (C, D)) =
      fromBlocksGL (unipotentFundamental ℓ C, unipotentFundamental ℓ D) := Units.ext <| by
  rw [coe_fromBlocksGL, coe_unipotentFundamental, coe_unipotentFundamental,
    coe_unipotentFundamental, unipotentPart_fromBlocksGL, coe_fromBlocksGL]
  have hn : IsNilpotent
      (((C.unipotentPart : Matrix ι ι K), (D.unipotentPart : Matrix κ κ K)) - 1) :=
    Prod.isNilpotent_iff.2
      ⟨C.isNilpotent_unipotentPart_sub_one, D.isNilpotent_unipotentPart_sub_one⟩
  let fK := (AlgHom.fst K (Matrix ι ι K) (Matrix κ κ K)).fromBlocks
    (AlgHom.snd K (Matrix ι ι K) (Matrix κ κ K))
  let fM := (AlgHom.fst M (Matrix ι ι M) (Matrix κ κ M)).fromBlocks
    (AlgHom.snd M (Matrix ι ι M) (Matrix κ κ M))
  have h1 := IsNilpotent.map_log hn fK
  have h2 := IsNilpotent.map_log hn (RingHom.fst (Matrix ι ι K) (Matrix κ κ K))
  have h3 := IsNilpotent.map_log hn (RingHom.snd (Matrix ι ι K) (Matrix κ κ K))
  have hpair : IsNilpotent
      (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map (algebraMap K M),
       ℓ • (IsNilpotent.log (D.unipotentPart : Matrix κ κ K)).map (algebraMap K M)) :=
    Prod.isNilpotent_iff.2
      ⟨isNilpotent_smul_map_unipotentLog ℓ C, isNilpotent_smul_map_unipotentLog ℓ D⟩
  have hexp := IsNilpotent.map_exp hpair fM
  have hf := IsNilpotent.map_exp hpair (RingHom.fst _ _)
  have hsnd := IsNilpotent.map_exp hpair (RingHom.snd _ _)
  simp only [fK, fM, AlgHom.fromBlocks_apply, AlgHom.fst_apply, AlgHom.snd_apply,
    RingHom.coe_fst, RingHom.coe_snd] at h1 h2 h3 hexp hf hsnd
  rw [← h1, h2, h3, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), fromBlocks_smul, smul_zero, smul_zero, ← hf, ← hsnd]
  exact hexp.symm

end Unipotent

section Fundamental

variable {K M : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing M] [Algebra K M]
  [Algebra ℚ M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The semisimple and unipotent factors of the fundamental solution commute. -/
theorem commute_semisimpleFundamental_unipotentFundamental (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) :
    Commute (semisimpleFundamental e C) (unipotentFundamental ℓ C) := by
  have hcomm : Commute (C.semisimplePart : Matrix ι ι K) (C.unipotentPart : Matrix ι ι K) :=
    congrArg Units.val (commute_semisimplePart_unipotentPart C)
  have hint := commute_semisimpleFundamental_of_commute e C hcomm.isNilpotent_log_right.symm
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental]
  exact (hint.symm.smul_right ℓ).isNilpotent_exp_right

/-- The fundamental solution `E_C = semisimpleFundamental e C * unipotentFundamental ℓ C`
attached to an invertible constant matrix `C` via its multiplicative Jordan decomposition. -/
noncomputable def constantFundamental (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) : GL ι M :=
  semisimpleFundamental e C * unipotentFundamental ℓ C

/-- Defining factorization of `constantFundamental` into its semisimple and unipotent parts. -/
theorem constantFundamental_def (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) :
    constantFundamental e ℓ C = semisimpleFundamental e C * unipotentFundamental ℓ C :=
  (rfl)

/-- For semisimple `C`, `constantFundamental` equals its semisimple factor. -/
theorem constantFundamental_of_isSemisimple (e : Kˣ → Mˣ) (ℓ : M) {C : GL ι K}
    (hC : LinearMap.GeneralLinearGroup.IsSemisimple (toLin C)) :
    constantFundamental e ℓ C = semisimpleFundamental e C := by
  suffices hu : unipotentFundamental ℓ C = 1 by rw [constantFundamental_def, hu, mul_one]
  exact Units.ext <| by rw [coe_unipotentFundamental, unipotentPart_eq_one_of_isSemisimple hC]; simp

/-- For unipotent `C`, `constantFundamental` equals its unipotent factor when `e 1 = 1`. -/
theorem constantFundamental_of_isUnipotent {e : Kˣ → Mˣ} (he1 : e 1 = 1) (ℓ : M) {C : GL ι K}
    (hC : LinearMap.GeneralLinearGroup.IsUnipotent (toLin C)) :
    constantFundamental e ℓ C = unipotentFundamental ℓ C := by
  suffices hs : semisimpleFundamental e C = 1 by rw [constantFundamental_def, hs, one_mul]
  apply Units.ext
  have h1 : semisimpleEval (Function.extend Units.val (fun c ↦ (e c : M)) 1)
      (toLin (1 : GL ι K) : Module.End K (ι → K)) = 1 := by
    simpa [coe_semisimpleFundamental, semisimplePart_one] using
      congrArg Units.val (semisimpleFundamental_one (ι := ι) he1)
  rw [coe_semisimpleFundamental, semisimplePart_eq_one_of_isUnipotent hC]
  exact h1

/-- The fundamental solution of the identity system is the identity matrix. -/
@[simp]
theorem constantFundamental_one {e : Kˣ → Mˣ} (he1 : e 1 = 1) (ℓ : M) :
    constantFundamental e ℓ (1 : GL ι K) = 1 := by
  rw [constantFundamental_def, semisimpleFundamental_one he1, unipotentFundamental_one, mul_one]

/-- **Difference equation for `constantFundamental`**: `σ (E_C) = C E_C`. -/
theorem map_constantFundamental (σ : M →ₐ[K] M) {e : Kˣ → Mˣ} {ℓ : M} {C : GL ι K}
    (he : ∀ c : Kˣ,
      Module.End.HasEigenvalue (toLin C.semisimplePart : Module.End K (ι → K)) (c : K) →
        σ (e c : M) = algebraMap K M c * (e c : M))
    (hℓ : C.unipotentPart ≠ 1 → σ ℓ = ℓ + 1) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (constantFundamental e ℓ C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * constantFundamental e ℓ C := by
  rw [constantFundamental_def, map_mul, map_semisimpleFundamental σ he,
    map_unipotentFundamental σ hℓ]
  have hcomm : Commute (semisimpleFundamental e C)
      (Matrix.GeneralLinearGroup.map (algebraMap K M) C.unipotentPart) :=
    Units.ext (commute_semisimpleFundamental_of_commute e C
      (congrArg Units.val (commute_semisimplePart_unipotentPart C).symm)).symm.eq
  rw [mul_assoc, ← mul_assoc (semisimpleFundamental e C), hcomm.eq, mul_assoc, ← mul_assoc,
    ← map_mul, semisimplePart_mul_unipotentPart]

/-- Conjugating a constant system conjugates its fundamental solution. -/
theorem constantFundamental_conj (e : Kˣ → Mˣ) (ℓ : M) (P C : GL ι K) :
    constantFundamental e ℓ (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * constantFundamental e ℓ C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ := by
  rw [constantFundamental_def, semisimpleFundamental_conj, unipotentFundamental_conj,
    constantFundamental_def]; group

/-- The fundamental solution of a block diagonal system is block diagonal. -/
theorem constantFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ] (e : Kˣ → Mˣ) (ℓ : M)
    (C : GL ι K) (D : GL κ K) :
    constantFundamental e ℓ (fromBlocksGL (C, D)) =
      fromBlocksGL (constantFundamental e ℓ C, constantFundamental e ℓ D) := by
  simp only [constantFundamental_def, semisimpleFundamental_fromBlocksGL,
    unipotentFundamental_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

end Fundamental

section SolutionRatio

variable {K M : Type*} [CommRing K] [CommRing M] [Algebra K M] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Any two invertible fundamental solutions `Y₁, Y₂ : GL ι M` of `σ (Y) = C Y` differ on the
right by a `σ`-invariant matrix. -/
theorem map_inv_mul_eq_self_of_map_eq_mul (σ : M →ₐ[K] M) {C : GL ι K} {Y₁ Y₂ : GL ι M}
    (h₁ : Matrix.GeneralLinearGroup.map σ.toRingHom Y₁ =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * Y₁)
    (h₂ : Matrix.GeneralLinearGroup.map σ.toRingHom Y₂ =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * Y₂) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (Y₁⁻¹ * Y₂) = Y₁⁻¹ * Y₂ := by
  rw [map_mul, map_inv, h₁, h₂, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end SolutionRatio

end TauCeti
