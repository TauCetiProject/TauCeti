/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.PDE.CompressibleEuler.Symmetrizer
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Principal symbol, characteristic roots and sound-cone domination of compressible Euler

At an admissible packed state `U = (ρ, v, s)` of `EquationOfState.quasilinearSystem`, the
upper-triangular congruence `C` satisfying `Cᵀ A⁰(U) C = I` transforms the principal symbol
`σ(U; ζ)` into `η I + c (e₀ zᵀ + z e₀ᵀ)`, where `η = ζ(1, v)`, `c = c(ρ, s)` is the sound speed,
and `z` carries the spatial components of `ζ`.

From this congruence we establish:

* `TauCeti.CompressibleEuler.EquationOfState.det_timeCoefficient_quasilinearSystem`:
  `det A⁰(U) = ρⁿ (∂_ρ P / ρ)`;
* `TauCeti.CompressibleEuler.EquationOfState.det_map_symbol_sub_X_smul_quasilinearSystem` and
  `TauCeti.CompressibleEuler.EquationOfState.roots_det_map_symbol_sub_X_smul_quasilinearSystem`:
  the characteristic polynomial of the pencil `σ(U; ζ) − λ A⁰(U)` factors as
  `det A⁰(U) · (η − λ)ⁿ · (η − c |ζ′| − λ) · (η + c |ζ′| − λ)`, so for `ζ′ ≠ 0` its roots are
  `η` with multiplicity `n` and `η ± c |ζ′|` with multiplicity `1` each;
* `TauCeti.CompressibleEuler.EquationOfState.posSemidef_symbol_quasilinearSystem_iff`,
  `TauCeti.CompressibleEuler.EquationOfState.posDef_symbol_quasilinearSystem_iff`, and
  `TauCeti.CompressibleEuler.EquationOfState.det_symbol_quasilinearSystem_eq_zero_iff`:
  `σ(U; ζ)` is positive semidefinite iff `c |ζ′| ≤ η`, positive definite iff `c |ζ′| < η`, and
  singular iff `|η| = c |ζ′|` or `η = 0`;
* `TauCeti.CompressibleEuler.EquationOfState.acousticalConeMap` and
  `TauCeti.CompressibleEuler.EquationOfState.dominates_quasilinearSystem_iff`:
  in positive space dimension `n ≥ 1`, a round cone `(c′, w)` dominates the system at `U` iff
  `c(U) + ‖v − w‖ ≤ c′`, so the continuous acoustical cone map `U ↦ (c(U), v)` gives the least
  dominating cone at every admissible state.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Springer (1984), Chapter 2, §2.1.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed. (2016), Chapter V,
  §5.1.
-/

public section

open Set Matrix ContinuousLinearMap Polynomial
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.EquationOfState

variable (e : EquationOfState)

/-! ### Congruence reduction of the principal symbol -/

/-- The spatial components of a spacetime covector `ζ`, embedded into the velocity slots of
`Fin (n + 2) → ℝ`. -/
private noncomputable def covectorVelVec {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc (fun i : Fin n ↦ ζ (0, EuclideanSpace.single i 1)) 0)

private theorem covectorVelVec_zero {n : ℕ} (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    covectorVelVec ζ 0 = 0 := by
  simp [covectorVelVec]

private theorem covectorVelVec_castSucc_succ {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (i : Fin n) :
    covectorVelVec ζ i.castSucc.succ = ζ (0, EuclideanSpace.single i 1) := by
  simp [covectorVelVec]

private theorem covectorVelVec_last {n : ℕ} (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    covectorVelVec ζ (Fin.last (n + 1)) = 0 := by
  simp [covectorVelVec, ← Fin.succ_last]

/-- The velocity components of `covectorVelVec ζ` are the coordinates of the Riesz representative
of the spatial part of `ζ`. -/
private theorem covectorVelVec_toDual_symm_apply {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (i : Fin n) :
    covectorVelVec ζ i.castSucc.succ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) i := by
  rw [covectorVelVec_castSucc_succ]
  have hi := InnerProductSpace.inner_toDual_symm_comp_inr ζ (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hi
  exact hi.symm

private theorem sum_smul_single_eq_covectorVelVec {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ∑ i : Fin n,
      ζ (0, EuclideanSpace.single i 1) • (Pi.single i.castSucc.succ (1 : ℝ) : Fin (n + 2) → ℝ) =
      covectorVelVec ζ := by
  ext k
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
  · simp [covectorVelVec_zero]
  · rw [Fin.succ_last, covectorVelVec_last, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : Fin.last (n + 1) ≠ i.castSucc.succ :=
      (Fin.succ_ne_last_of_lt (Fin.castSucc_lt_last i)).symm
    simp [hne]
  · rw [covectorVelVec_castSucc_succ, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      have hne : i.castSucc.succ ≠ l.castSucc.succ :=
        ((Fin.castSucc_injective _).comp (Fin.succ_injective _)).ne hli.symm
      simp [Pi.single_eq_of_ne hne]
    · simp

/-- At an admissible state, the principal symbol splits into the material multiple of `A⁰` plus
the pressure–velocity acoustic coupling. -/
private theorem symbol_quasilinearSystem_of_mem {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (e.quasilinearSystem n).symbol U ζ =
      ζ (1, ((stateEquiv n).symm U).2.1) • (e.quasilinearSystem n).timeCoefficient U +
        vecMulVec (e.pressureVec n U) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (e.pressureVec n U) := by
  have hζ : ζ (1, ((stateEquiv n).symm U).2.1) =
      ζ (1, 0) + ∑ i : Fin n, ζ (0, EuclideanSpace.single i 1) * U i.castSucc.succ := by
    rw [ContinuousLinearMap.prod_apply_eq_smul_add_sum_single ζ 1
      ((stateEquiv n).symm U).2.1]
    have hcomm (i : Fin n) :
        ((stateEquiv n).symm U).2.1 i • ζ (0, EuclideanSpace.single i 1) =
          ζ (0, EuclideanSpace.single i 1) * U i.castSucc.succ := by
      rw [stateEquiv_symm_apply_snd_fst, smul_eq_mul, mul_comm]
    simp only [one_smul, hcomm]
  rw [QuasilinearSystem.symbol_apply, e.timeCoefficient_eq_symmetrizer hU]
  simp_rw [e.spaceCoefficient_eq_symmetrizedCoefficient _ hU, symmetrizedCoefficient_def, smul_add,
    smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [hζ, add_smul, ← add_assoc, ← add_assoc]
  congr 1
  · congr 1
    rw [← sum_smul_single_eq_covectorVelVec ζ]
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
      vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← sum_smul_single_eq_covectorVelVec ζ]
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
      vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- The upper-triangular congruence matrix `C` reducing `A⁰(U)` to `1` and `σ(U; ζ)` to
`η • 1 + c • (e₀ zᵀ + z e₀ᵀ)` at an admissible state `U`. -/
private noncomputable def congruenceMatrix (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  diagonal (Fin.cons (√(U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))))
      (Fin.snoc (fun _ : Fin n ↦ (√(U 0))⁻¹) 1)) -
    (e.entropyDerivative (U 0, U (Fin.last (n + 1))) /
      e.densityDerivative (U 0, U (Fin.last (n + 1)))) •
      vecMulVec (Pi.single 0 1) (Pi.single (Fin.last (n + 1)) 1)

private theorem det_congruenceMatrix {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    (e.congruenceMatrix n U).det =
      √(U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))) * ((√(U 0))⁻¹) ^ n := by
  have htri : (e.congruenceMatrix n U).BlockTriangular id := by
    intro k l hlk
    have hkl : k ≠ l := ne_of_gt hlk
    have hk0 : k ≠ 0 := by
      intro h; subst h; exact Fin.not_lt_zero l hlk
    simp only [congruenceMatrix, Matrix.sub_apply, diagonal_apply_ne _ hkl,
      Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_of_ne hk0, zero_mul, smul_zero, sub_zero]
  rw [det_of_isUpperTriangular htri, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have h0ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp
  simp only [congruenceMatrix, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply,
    vecMulVec_apply, Pi.single_eq_same, Pi.single_eq_of_ne h0ne,
    Pi.single_eq_of_ne (Fin.succ_ne_zero _), Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, mul_zero, zero_mul, smul_zero, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_one]

private theorem isUnit_congruenceMatrix {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) : IsUnit (e.congruenceMatrix n U) := by
  have hU' := e.mem_quasilinearSystem_domain_iff.mp hU
  have hρ : 0 < U 0 := (e.domain_subset hU').1
  have hα : 0 < e.densityDerivative (U 0, U (Fin.last (n + 1))) := e.densityDerivative_pos hU'
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, e.det_congruenceMatrix]
  positivity

/-- The transpose of the congruence matrix acts on a vector through its diagonal factor, corrected
along the entropy direction `e_{n + 1}` by the density component of the vector. -/
private theorem congruenceMatrix_transpose_mulVec {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2)))
    (x : Fin (n + 2) → ℝ) :
    (e.congruenceMatrix n U)ᵀ *ᵥ x =
      diagonal (Fin.cons (√(U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))))
          (Fin.snoc (fun _ : Fin n ↦ (√(U 0))⁻¹) 1)) *ᵥ x -
        (x 0 * (e.entropyDerivative (U 0, U (Fin.last (n + 1))) /
          e.densityDerivative (U 0, U (Fin.last (n + 1))))) • Pi.single (Fin.last (n + 1)) 1 := by
  rw [congruenceMatrix, transpose_sub, diagonal_transpose, transpose_smul, transpose_vecMulVec,
    sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, single_dotProduct, one_mul]
  congr 1
  ext k
  simp [Pi.smul_apply, mul_left_comm, mul_assoc]

private theorem congruenceMatrix_transpose_mulVec_pressureVec {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.congruenceMatrix n U)ᵀ *ᵥ e.pressureVec n U =
      √(U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) • Pi.single 0 1 := by
  have hU' := e.mem_quasilinearSystem_domain_iff.mp hU
  have hρ : 0 < U 0 := (e.domain_subset hU').1
  have hα : 0 < e.densityDerivative (U 0, U (Fin.last (n + 1))) := e.densityDerivative_pos hU'
  rw [e.congruenceMatrix_transpose_mulVec U (e.pressureVec n U), e.pressureVec_zero]
  ext k
  rw [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
  · simp only [Fin.cons_zero, e.pressureVec_zero, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (by simp : (0 : Fin (n + 2)) ≠ Fin.last (n + 1)), mul_zero, sub_zero,
      Real.sqrt_div hρ.le, Real.sqrt_mul hρ.le]
    have hsq : √(e.densityDerivative (U 0, U (Fin.last (n + 1)))) ≠ 0 := by positivity
    calc √(U 0) / √(e.densityDerivative (U 0, U (Fin.last (n + 1)))) *
          e.densityDerivative (U 0, U (Fin.last (n + 1)))
        = √(U 0) / √(e.densityDerivative (U 0, U (Fin.last (n + 1)))) *
          (√(e.densityDerivative (U 0, U (Fin.last (n + 1)))) ^ 2) := by
          rw [Real.sq_sqrt hα.le]
      _ = √(U 0) * √(e.densityDerivative (U 0, U (Fin.last (n + 1)))) := by
          field_simp [hsq]
  · rw [Fin.cons_succ, Fin.snoc_last]
    simp only [Fin.succ_last, e.pressureVec_last, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (by simp : Fin.last (n + 1) ≠ 0), mul_zero]
    field_simp [hα.ne']
    ring
  · simp [e.pressureVec_castSucc_succ]

private theorem congruenceMatrix_transpose_mulVec_covectorVelVec {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2))) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (e.congruenceMatrix n U)ᵀ *ᵥ covectorVelVec ζ = (√(U 0))⁻¹ • covectorVelVec ζ := by
  rw [e.congruenceMatrix_transpose_mulVec U (covectorVelVec ζ), covectorVelVec_zero, zero_mul,
    zero_smul, sub_zero]
  ext k
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
  · simp [covectorVelVec_zero]
  · simp [Fin.succ_last, covectorVelVec_last]
  · simp [covectorVelVec_castSucc_succ]

private theorem congruenceMatrix_transpose_mul_diagonal {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.congruenceMatrix n U)ᵀ * diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) *
        e.congruenceMatrix n U =
      diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) 1)) := by
  have hρ : 0 < U 0 := (e.domain_subset (e.mem_quasilinearSystem_domain_iff.mp hU)).1
  have hD0 : diagonal (Fin.cons (0 : ℝ) (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) *
      vecMulVec (Pi.single (0 : Fin (n + 2)) (1 : ℝ)) (Pi.single (Fin.last (n + 1)) 1) = 0 := by
    rw [mul_vecMulVec]
    convert zero_vecMulVec _
    ext k
    rw [mulVec_diagonal]
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
  have hD_right : diagonal (Fin.cons (0 : ℝ) (Fin.snoc (fun _ : Fin n ↦ U 0) 1)) *
      e.congruenceMatrix n U =
      diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0 * (√(U 0))⁻¹) 1)) := by
    rw [congruenceMatrix, mul_sub, Matrix.mul_smul, hD0, smul_zero, sub_zero,
      diagonal_mul_diagonal]
    congr 1
    ext k
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k <;> simp
  have hD_left : vecMulVec (Pi.single (Fin.last (n + 1)) (1 : ℝ)) (Pi.single 0 1) *
      diagonal (Fin.cons 0 (Fin.snoc (fun _ : Fin n ↦ U 0 * (√(U 0))⁻¹) 1)) = 0 := by
    rw [vecMulVec_mul]
    convert vecMulVec_zero _
    ext k
    rw [vecMul_diagonal]
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
  rw [Matrix.mul_assoc, hD_right, congruenceMatrix, transpose_sub, diagonal_transpose,
    transpose_smul, transpose_vecMulVec, sub_mul, Matrix.smul_mul, hD_left, smul_zero, sub_zero,
    diagonal_mul_diagonal]
  congr 1
  ext k
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
  · simp
  · simp
  · simp only [Fin.cons_succ, Fin.snoc_castSucc]
    calc (√(U 0))⁻¹ * (U 0 * (√(U 0))⁻¹) = U 0 / (√(U 0)) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt hρ.le, div_self hρ.ne']

private theorem congruenceMatrix_transpose_mul_timeCoefficient {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.congruenceMatrix n U)ᵀ * (e.quasilinearSystem n).timeCoefficient U *
        e.congruenceMatrix n U = 1 := by
  have hU' := e.mem_quasilinearSystem_domain_iff.mp hU
  have hρ : 0 < U 0 := (e.domain_subset hU').1
  have hα : 0 < e.densityDerivative (U 0, U (Fin.last (n + 1))) := e.densityDerivative_pos hU'
  have h1 : (e.congruenceMatrix n U)ᵀ *
      vecMulVec (e.pressureVec n U) (e.pressureVec n U) * e.congruenceMatrix n U =
      (U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) •
        vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
    have hv : e.pressureVec n U ᵥ* e.congruenceMatrix n U =
        √(U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) • Pi.single 0 1 := by
      rw [← mulVec_transpose, e.congruenceMatrix_transpose_mulVec_pressureVec hU]
    rw [mul_vecMulVec, vecMulVec_mul, e.congruenceMatrix_transpose_mulVec_pressureVec hU, hv,
      smul_vecMulVec, vecMulVec_smul, smul_smul, Real.mul_self_sqrt (mul_pos hρ hα).le]
  rw [e.timeCoefficient_eq_symmetrizer hU, symmetrizer_def, mul_add, add_mul,
    Matrix.mul_smul, Matrix.smul_mul, h1, e.congruenceMatrix_transpose_mul_diagonal hU,
    ← Matrix.single_eq_single_vecMulVec_single (0 : Fin (n + 2)) 0, smul_smul,
    inv_mul_cancel₀ (mul_pos hρ hα).ne', one_smul]
  ext k l
  by_cases hkl : k = l
  · subst hkl
    refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
    · simp
    · simp
    · simp [(Fin.succ_ne_zero _).symm]
  · have hne : ¬ (0 = k ∧ 0 = l) := fun h ↦ hkl (h.1.symm.trans h.2)
    simp [diagonal_apply_ne _ hkl, hne, Matrix.one_apply_ne hkl]

private theorem congruenceMatrix_transpose_mul_symbol {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (e.congruenceMatrix n U)ᵀ * (e.quasilinearSystem n).symbol U ζ * e.congruenceMatrix n U =
      ζ (1, ((stateEquiv n).symm U).2.1) • 1 +
        e.soundSpeed (U 0, U (Fin.last (n + 1))) •
          (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
            vecMulVec (covectorVelVec ζ) (Pi.single 0 1)) := by
  have hρ : 0 < U 0 := (e.domain_subset (e.mem_quasilinearSystem_domain_iff.mp hU)).1
  have hprod : √(U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) * (√(U 0))⁻¹ =
      e.soundSpeed (U 0, U (Fin.last (n + 1))) := by
    rw [soundSpeed_def, Real.sqrt_mul hρ.le]
    have hs : √(U 0) ≠ 0 := by positivity
    field_simp
  have hw : e.pressureVec n U ᵥ* e.congruenceMatrix n U =
      √(U 0 * e.densityDerivative (U 0, U (Fin.last (n + 1)))) • Pi.single 0 1 := by
    rw [← mulVec_transpose, e.congruenceMatrix_transpose_mulVec_pressureVec hU]
  have hz : covectorVelVec ζ ᵥ* e.congruenceMatrix n U = (√(U 0))⁻¹ • covectorVelVec ζ := by
    rw [← mulVec_transpose, e.congruenceMatrix_transpose_mulVec_covectorVelVec]
  -- Under the congruence, the acoustic coupling becomes `c` times the arrowhead coupling.
  have hcross : (e.congruenceMatrix n U)ᵀ *
      (vecMulVec (e.pressureVec n U) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (e.pressureVec n U)) * e.congruenceMatrix n U =
      e.soundSpeed (U 0, U (Fin.last (n + 1))) •
        (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
          vecMulVec (covectorVelVec ζ) (Pi.single 0 1)) := by
    rw [mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, mul_vecMulVec, vecMulVec_mul,
      e.congruenceMatrix_transpose_mulVec_pressureVec hU,
      e.congruenceMatrix_transpose_mulVec_covectorVelVec, hw, hz, ← hprod]
    simp only [smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, smul_add]
  rw [e.symbol_quasilinearSystem_of_mem hU ζ, add_assoc, mul_add, add_mul, Matrix.mul_smul,
    Matrix.smul_mul, e.congruenceMatrix_transpose_mul_timeCoefficient hU, hcross]

/-! ### Determinants, characteristic polynomial and characteristic roots -/

/-- **Determinant of the Euler symmetrizer.** At an admissible state `U = (ρ, v, s)`,
`det A⁰(U) = ρⁿ (∂_ρ P / ρ)`. -/
theorem det_timeCoefficient_quasilinearSystem {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) :
    ((e.quasilinearSystem n).timeCoefficient U).det =
      U 0 ^ n * (e.densityDerivative (U 0, U (Fin.last (n + 1))) / U 0) := by
  have hU' := e.mem_quasilinearSystem_domain_iff.mp hU
  have hρ : 0 < U 0 := (e.domain_subset hU').1
  have hα : 0 < e.densityDerivative (U 0, U (Fin.last (n + 1))) := e.densityDerivative_pos hU'
  have hdet := congrArg Matrix.det (e.congruenceMatrix_transpose_mul_timeCoefficient hU)
  rw [det_mul, det_mul, det_transpose, det_one, e.det_congruenceMatrix] at hdet
  have hsq : (√(U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))) * ((√(U 0))⁻¹) ^ n) ^ 2 =
      (U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))) * (U 0)⁻¹ ^ n := by
    rw [mul_pow, Real.sq_sqrt (div_pos hρ hα).le, ← pow_mul, mul_comm n 2, pow_mul, inv_pow,
      Real.sq_sqrt hρ.le, inv_pow]
  have hprod : ((U 0 / e.densityDerivative (U 0, U (Fin.last (n + 1)))) * (U 0)⁻¹ ^ n) *
      ((e.quasilinearSystem n).timeCoefficient U).det = 1 := by
    rw [← hsq]
    linarith [hdet]
  rw [eq_inv_of_mul_eq_one_right hprod, mul_inv, inv_div, inv_pow, inv_inv]
  field_simp [hρ.ne', hα.ne']

/-- Reindexing the congruent symbol matrix into density–velocity arrowhead and entropy blocks. -/
private theorem reindex_congruenceSymbol {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (μ c : ℝ) :
    ∃ ι : Fin (n + 2) ≃ (Unit ⊕ Fin n) ⊕ Unit,
      (μ • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
        c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
          vecMulVec (covectorVelVec ζ) (Pi.single 0 1))).reindex ι ι =
        fromBlocks (fromBlocks (of fun _ _ : Unit ↦ μ)
          (replicateRow Unit fun i ↦ c * ζ (0, EuclideanSpace.single i 1))
          (replicateCol Unit fun i ↦ c * ζ (0, EuclideanSpace.single i 1))
          (μ • (1 : Matrix (Fin n) (Fin n) ℝ))) 0 0 (of fun _ _ : Unit ↦ μ) := by
  let g : (Unit ⊕ Fin n) ⊕ Unit → Fin (n + 2) := fun
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr i) => i.castSucc.succ
    | Sum.inr () => Fin.last (n + 1)
  let f : Fin (n + 2) → (Unit ⊕ Fin n) ⊕ Unit := fun k ↦
    Fin.cases (Sum.inl (Sum.inl ())) (Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (Sum.inr i))) k
  let ι : Fin (n + 2) ≃ (Unit ⊕ Fin n) ⊕ Unit :=
    ⟨f, g, fun k ↦ Fin.cases rfl (fun j ↦ Fin.lastCases
      (by dsimp only [f]; rw [Fin.cases_succ, Fin.lastCases_last]; exact (Fin.succ_last n).symm)
      (fun _ ↦ by simp [f, g]) j) k,
      by rintro ((⟨⟩ | i) | ⟨⟩); exacts [rfl, by simp [f, g], by simp [f, g, ← Fin.succ_last]]⟩
  set M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    μ • 1 + c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
      vecMulVec (covectorVelVec ζ) (Pi.single 0 1)) with hMdef
  have hM (k l : Fin (n + 2)) : M k l =
      (if k = l then μ else 0) + (if l = 0 then c * covectorVelVec ζ k else 0) +
        (if k = 0 then c * covectorVelVec ζ l else 0) := by
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> by_cases hkl : k = l <;>
      simp [hMdef, vecMulVec_apply, hk, hl, hkl, Matrix.one_apply] <;> ring
  have h0last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp
  have hvlast (i : Fin n) : i.castSucc.succ ≠ Fin.last (n + 1) :=
    Fin.succ_ne_last_of_lt (Fin.castSucc_lt_last i)
  refine ⟨ι, ?_⟩
  ext a b
  rcases a with (⟨⟩ | i) | ⟨⟩ <;> rcases b with (⟨⟩ | j) | ⟨⟩
  · simp [ι, g, hM, covectorVelVec_zero]
  · simp [ι, g, hM, covectorVelVec_castSucc_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · simp [ι, g, hM, covectorVelVec_last, h0last, h0last.symm]
  · simp [ι, g, hM, covectorVelVec_castSucc_succ, Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij; simp [ι, g, hM, Fin.succ_ne_zero]
    · have hne : i.castSucc.succ ≠ j.castSucc.succ :=
        ((Fin.castSucc_injective _).comp (Fin.succ_injective _)).ne hij
      simp [ι, g, hM, Fin.succ_ne_zero, hij, hne]
  · simp [ι, g, hM, Fin.succ_ne_zero, hvlast i, h0last.symm]
  · simp [ι, g, hM, covectorVelVec_last, h0last.symm]
  · simp [ι, g, hM, Fin.succ_ne_zero, (hvlast j).symm, h0last.symm]
  · simp [ι, g, hM, h0last.symm]

/-- Determinant of the congruent symbol matrix `μ • 1 + c • (e₀ zᵀ + z e₀ᵀ)` for `μ ≠ 0`. -/
private theorem det_congruenceSymbol_of_ne {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) {μ : ℝ} (hμ : μ ≠ 0) (c : ℝ) :
    (μ • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
      c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (Pi.single 0 1))).det =
      μ ^ n * (μ ^ 2 - (c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2) := by
  obtain ⟨ι, hblk⟩ := reindex_congruenceSymbol ζ μ c
  let : Invertible (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨μ⁻¹ • 1, by rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ, one_smul, mul_one],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ, one_smul, mul_one]⟩
  have hinv : ⅟(μ • (1 : Matrix (Fin n) (Fin n) ℝ)) = μ⁻¹ • 1 := rfl
  rw [← det_reindex_self ι, hblk, det_fromBlocks_zero₂₁, det_fromBlocks₂₂, det_smul, det_one,
    Fintype.card_fin, mul_one, det_unique, det_unique]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, hinv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsq : ∑ i : Fin n, ζ (0, EuclideanSpace.single i 1) ^ 2 =
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← covectorVelVec_castSucc_succ, covectorVelVec_toDual_symm_apply ζ i, Real.norm_eq_abs,
      sq_abs]
  have hsum : ∑ i : Fin n, c * ζ (0, EuclideanSpace.single i 1) * μ⁻¹ *
        (c * ζ (0, EuclideanSpace.single i 1)) =
      μ⁻¹ * (c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2 := by
    rw [mul_pow, ← hsq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  field_simp [hμ]

/-- Evaluation of `det (σ(U; ζ) - λ A⁰(U))` away from the material speed `λ = ζ(1, v)`. -/
private theorem det_symbol_sub_smul_of_ne {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) {lam : ℝ}
    (hlam : lam ≠ ζ (1, ((stateEquiv n).symm U).2.1)) :
    ((e.quasilinearSystem n).symbol U ζ - lam • (e.quasilinearSystem n).timeCoefficient U).det =
      ((e.quasilinearSystem n).timeCoefficient U).det *
        (ζ (1, ((stateEquiv n).symm U).2.1) - lam) ^ n *
        ((ζ (1, ((stateEquiv n).symm U).2.1) - lam) ^ 2 -
          (e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2) := by
  set μ := ζ (1, ((stateEquiv n).symm U).2.1) - lam
  set c := e.soundSpeed (U 0, U (Fin.last (n + 1)))
  have hμ : μ ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hC1 := congrArg Matrix.det (e.congruenceMatrix_transpose_mul_timeCoefficient hU)
  rw [det_mul, det_mul, det_transpose, det_one] at hC1
  have hconj : (e.congruenceMatrix n U)ᵀ *
      ((e.quasilinearSystem n).symbol U ζ - lam • (e.quasilinearSystem n).timeCoefficient U) *
      e.congruenceMatrix n U =
      μ • 1 + c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (Pi.single 0 1)) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      e.congruenceMatrix_transpose_mul_symbol hU ζ,
      e.congruenceMatrix_transpose_mul_timeCoefficient hU, sub_eq_add_neg, add_right_comm,
      ← sub_eq_add_neg, ← sub_smul]
  have hC2 := congrArg Matrix.det hconj
  rw [det_mul, det_mul, det_transpose, det_congruenceSymbol_of_ne ζ hμ c] at hC2
  have hCne : (e.congruenceMatrix n U).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (e.isUnit_congruenceMatrix hU))
  apply mul_left_cancel₀ (mul_ne_zero hCne hCne)
  calc (e.congruenceMatrix n U).det * (e.congruenceMatrix n U).det *
        ((e.quasilinearSystem n).symbol U ζ -
          lam • (e.quasilinearSystem n).timeCoefficient U).det
      = μ ^ n * (μ ^ 2 - (c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2) := by
        linarith [hC2]
    _ = ((e.congruenceMatrix n U).det * ((e.quasilinearSystem n).timeCoefficient U).det *
          (e.congruenceMatrix n U).det) *
        (μ ^ n * (μ ^ 2 - (c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2)) := by
        rw [hC1, one_mul]
    _ = _ := by ring

/-- Evaluation of the characteristic polynomial of the symbol pencil at a scalar `lam` is the
determinant of the pencil `σ(U; ζ) - lam • A⁰(U)`. -/
private theorem eval_det_map_symbol_sub_X_smul {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (lam : ℝ) :
    eval lam (((e.quasilinearSystem n).symbol U ζ).map C -
      (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det =
      ((e.quasilinearSystem n).symbol U ζ -
        lam • (e.quasilinearSystem n).timeCoefficient U).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext k l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    coe_evalRingHom, eval_sub, eval_mul, eval_X, eval_C, smul_eq_mul]

/-- **Characteristic polynomial of the full compressible Euler symbol pencil.** At an admissible
state `U = (ρ, v, s)` and covector `ζ`,
`det (σ(U; ζ) - X A⁰(U)) = det A⁰(U) · (η - X)ⁿ · (η - c |ζ′| - X) · (η + c |ζ′| - X)`
with `η = ζ(1, v)` and `c = c(ρ, s)`. -/
theorem det_map_symbol_sub_X_smul_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (((e.quasilinearSystem n).symbol U ζ).map C -
        (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det =
      C ((e.quasilinearSystem n).timeCoefficient U).det *
        (C (ζ (1, ((stateEquiv n).symm U).2.1)) - X) ^ n *
        (C (ζ (1, ((stateEquiv n).symm U).2.1) -
          e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) - X) *
        (C (ζ (1, ((stateEquiv n).symm U).2.1) +
          e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) - X) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (ζ (1, ((stateEquiv n).symm U).2.1)))).mono ?_)
  intro lam hlam
  rw [Set.mem_ofPred_eq, eval_det_map_symbol_sub_X_smul,
    e.det_symbol_sub_smul_of_ne hU ζ (by simpa using hlam)]
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  ring

/-- **Determinant of the symbol pencil at any scalar `λ`.** At an admissible state `U = (ρ, v, s)`,
`det (σ(U; ζ) - λ A⁰(U)) = det A⁰(U) · (η - λ)ⁿ · ((η - λ)² - (c |ζ′|)²)`. -/
theorem det_symbol_sub_smul_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (lam : ℝ) :
    ((e.quasilinearSystem n).symbol U ζ - lam • (e.quasilinearSystem n).timeCoefficient U).det =
      ((e.quasilinearSystem n).timeCoefficient U).det *
        (ζ (1, ((stateEquiv n).symm U).2.1) - lam) ^ n *
        ((ζ (1, ((stateEquiv n).symm U).2.1) - lam) ^ 2 -
          (e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2) := by
  have h := congrArg (eval lam) (e.det_map_symbol_sub_X_smul_quasilinearSystem hU ζ)
  rw [eval_det_map_symbol_sub_X_smul] at h
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X] at h
  linarith [h]

/-- **Roots of the characteristic polynomial with multiplicities.** The multiset of roots of
`det (σ(U; ζ) - X A⁰(U))` consists of `η = ζ(1, v)` repeated `n` times together with
`η - c |ζ′|` and `η + c |ζ′|`. -/
theorem roots_det_map_symbol_sub_X_smul_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((((e.quasilinearSystem n).symbol U ζ).map C -
        (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det).roots =
      Multiset.replicate n (ζ (1, ((stateEquiv n).symm U).2.1)) +
        {ζ (1, ((stateEquiv n).symm U).2.1) -
            e.soundSpeed (U 0, U (Fin.last (n + 1))) *
              ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖,
          ζ (1, ((stateEquiv n).symm U).2.1) +
            e.soundSpeed (U 0, U (Fin.last (n + 1))) *
              ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖} := by
  set d := ((e.quasilinearSystem n).timeCoefficient U).det
  set η := ζ (1, ((stateEquiv n).symm U).2.1)
  set r := e.soundSpeed (U 0, U (Fin.last (n + 1))) *
    ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖
  have hd : d ≠ 0 := ((e.quasilinearSystem n).posDef_timeCoefficient U hU).det_pos.ne'
  have hlin (a : ℝ) : (C a - (X : ℝ[X])).roots = {a} := by
    have : C a - (X : ℝ[X]) = -(X - C a) := by ring
    rw [this, roots_neg, roots_X_sub_C]
  have hne (a : ℝ) : C a - (X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval (a + 1)) h
    simp at this
  rw [e.det_map_symbol_sub_X_smul_quasilinearSystem hU ζ, mul_assoc, mul_assoc,
    roots_C_mul _ hd,
    roots_mul (mul_ne_zero (pow_ne_zero n (hne η)) (mul_ne_zero (hne (η - r)) (hne (η + r)))),
    roots_pow, hlin η, roots_mul (mul_ne_zero (hne (η - r)) (hne (η + r))), hlin, hlin]
  simp [Multiset.nsmul_singleton]

/-- When `ζ′ ≠ 0`, the material root `η = ζ(1, v)` has multiplicity `n` in
`det (σ(U; ζ) - X A⁰(U))`. -/
theorem rootMultiplicity_material_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ((((e.quasilinearSystem n).symbol U ζ).map C -
        (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det).rootMultiplicity
      (ζ (1, ((stateEquiv n).symm U).2.1)) = n := by
  have hr : 0 < e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
    mul_pos (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)) (norm_pos_iff.mpr hζ)
  rw [← count_roots, e.roots_det_map_symbol_sub_X_smul_quasilinearSystem hU ζ]
  have h1 : ζ (1, ((stateEquiv n).symm U).2.1) ≠
      ζ (1, ((stateEquiv n).symm U).2.1) - e.soundSpeed (U 0, U (Fin.last (n + 1))) *
        ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by linarith
  have h2 : ζ (1, ((stateEquiv n).symm U).2.1) ≠
      ζ (1, ((stateEquiv n).symm U).2.1) + e.soundSpeed (U 0, U (Fin.last (n + 1))) *
        ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by linarith
  simp [h1, h2]

/-- When `ζ′ ≠ 0`, the backward sound root `η - c |ζ′|` has multiplicity `1` in
`det (σ(U; ζ) - X A⁰(U))`. -/
theorem rootMultiplicity_sound_sub_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ((((e.quasilinearSystem n).symbol U ζ).map C -
        (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det).rootMultiplicity
      (ζ (1, ((stateEquiv n).symm U).2.1) -
        e.soundSpeed (U 0, U (Fin.last (n + 1))) *
          ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) = 1 := by
  have hr : 0 < e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
    mul_pos (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)) (norm_pos_iff.mpr hζ)
  rw [← count_roots, e.roots_det_map_symbol_sub_X_smul_quasilinearSystem hU ζ]
  have h1 : ζ (1, ((stateEquiv n).symm U).2.1) - e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≠
      ζ (1, ((stateEquiv n).symm U).2.1) := by linarith
  have h2 : ζ (1, ((stateEquiv n).symm U).2.1) - e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≠
      ζ (1, ((stateEquiv n).symm U).2.1) + e.soundSpeed (U 0, U (Fin.last (n + 1))) *
        ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by linarith
  simp [Multiset.count_replicate, h1.symm, h2]

/-- When `ζ′ ≠ 0`, the forward sound root `η + c |ζ′|` has multiplicity `1` in
`det (σ(U; ζ) - X A⁰(U))`. -/
theorem rootMultiplicity_sound_add_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
    (hζ : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ((((e.quasilinearSystem n).symbol U ζ).map C -
        (X : ℝ[X]) • ((e.quasilinearSystem n).timeCoefficient U).map C).det).rootMultiplicity
      (ζ (1, ((stateEquiv n).symm U).2.1) +
        e.soundSpeed (U 0, U (Fin.last (n + 1))) *
          ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) = 1 := by
  have hr : 0 < e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
    mul_pos (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)) (norm_pos_iff.mpr hζ)
  rw [← count_roots, e.roots_det_map_symbol_sub_X_smul_quasilinearSystem hU ζ]
  have h1 : ζ (1, ((stateEquiv n).symm U).2.1) + e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≠
      ζ (1, ((stateEquiv n).symm U).2.1) := by linarith
  have h2 : ζ (1, ((stateEquiv n).symm U).2.1) + e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≠
      ζ (1, ((stateEquiv n).symm U).2.1) - e.soundSpeed (U 0, U (Fin.last (n + 1))) *
        ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by linarith
  simp [Multiset.count_replicate, h1.symm, h2]

/-- **Determinant of the principal symbol.** At an admissible state `U = (ρ, v, s)`,
`det σ(U; ζ) = det A⁰(U) · ηⁿ · (η² - (c |ζ′|)²)`. -/
theorem det_symbol_quasilinearSystem {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol U ζ).det =
      ((e.quasilinearSystem n).timeCoefficient U).det *
        ζ (1, ((stateEquiv n).symm U).2.1) ^ n *
        (ζ (1, ((stateEquiv n).symm U).2.1) ^ 2 -
          (e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) ^ 2) := by
  simpa using e.det_symbol_sub_smul_quasilinearSystem hU ζ 0

/-- **Characteristic variety of the full compressible Euler system.** At an admissible state, the
principal symbol `σ(U; ζ)` is singular if and only if `ζ` lies on the sound sheet
`|ζ(1, v)| = c |ζ′|` or on the material sheet `ζ(1, v) = 0`. -/
theorem det_symbol_quasilinearSystem_eq_zero_iff {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol U ζ).det = 0 ↔
      |ζ (1, ((stateEquiv n).symm U).2.1)| =
          e.soundSpeed (U 0, U (Fin.last (n + 1))) *
            ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ∨
        ζ (1, ((stateEquiv n).symm U).2.1) = 0 := by
  have hd : ((e.quasilinearSystem n).timeCoefficient U).det ≠ 0 :=
    ((e.quasilinearSystem n).posDef_timeCoefficient U hU).det_pos.ne'
  have hr : 0 ≤ e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
    mul_nonneg (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)).le (norm_nonneg _)
  rw [e.det_symbol_quasilinearSystem hU ζ, mul_eq_zero, mul_eq_zero, or_iff_right hd,
    sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hr, pow_eq_zero_iff']
  cases n with
  | zero =>
    have hz : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 0))) = 0 := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx, Prod.mk_zero_zero]
    simp [hz]
  | succ m =>
    simp [or_comm]

/-! ### Symbol positivity and dominating round cones -/

private theorem dotProduct_congruenceSymbol_mulVec {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (η c : ℝ) (x : Fin (n + 2) → ℝ) :
    x ⬝ᵥ (η • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
      c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (Pi.single 0 1))) *ᵥ x =
      η * (x 0 ^ 2 + ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)‖ ^ 2 +
          x (Fin.last (n + 1)) ^ 2) +
        2 * c * x 0 *
          ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
              (ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))),
            WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)⟫ := by
  have hx_norm : ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)‖ ^ 2 =
      ∑ i : Fin n, x i.castSucc.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hzx : covectorVelVec ζ ⬝ᵥ x =
      ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))),
        WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)⟫ := by
    rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last,
      covectorVelVec_zero, covectorVelVec_last, zero_mul, zero_mul, zero_add, add_zero,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [covectorVelVec_toDual_symm_apply ζ i, mul_comm]
  have h1 : x ⬝ᵥ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) *ᵥ x =
      x 0 ^ 2 + ‖WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)‖ ^ 2 +
        x (Fin.last (n + 1)) ^ 2 := by
    rw [one_mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, hx_norm]
    simp only [sq]
    ring
  simp only [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, single_dotProduct,
    one_mul, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul,
    dotProduct_comm x (covectorVelVec ζ), hzx, h1]
  ring

private theorem le_of_posSemidef_congruenceSymbol {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) {η c : ℝ}
    (hpsd : (η • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
      c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (Pi.single 0 1))).PosSemidef) :
    c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ η := by
  set ζ' := ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  set z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ζ'
  have hz_norm : ‖z‖ = ‖ζ'‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map ζ'
  by_cases hζ' : ζ' = 0
  · have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single 0 1)
    rw [star_trivial, dotProduct_congruenceSymbol_mulVec] at h0
    have hv0 : WithLp.toLp 2
        (fun i : Fin n ↦
          (Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) i.castSucc.succ) = 0 := by
      ext i; simp
    have hlast0 :
        (Pi.single (0 : Fin (n + 2)) (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = 0 :=
      Pi.single_eq_of_ne (by simp) _
    simp only [Pi.single_eq_same, hv0, hlast0, norm_zero, inner_zero_right, mul_zero,
      zero_pow two_ne_zero, one_pow, add_zero, mul_one] at h0
    simpa [hζ'] using h0
  · have hzpos : 0 < ‖z‖ := by rw [hz_norm]; exact norm_pos_iff.mpr hζ'
    let x := (stateEquiv n (1, -(‖z‖⁻¹ • z), 0)).ofLp
    have hx := hpsd.dotProduct_mulVec_nonneg x
    rw [star_trivial, dotProduct_congruenceSymbol_mulVec] at hx
    have hxvel : WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ) = -(‖z‖⁻¹ • z) := by
      ext i; simp [x]
    have hx0 : x 0 = 1 := by simp [x]
    have hxlast : x (Fin.last (n + 1)) = 0 := by simp [x]
    rw [hx0, hxlast, hxvel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hzpos), inv_mul_cancel₀ hzpos.ne', inner_neg_right,
      inner_smul_right, real_inner_self_eq_norm_sq] at hx
    have hcancel : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖ζ'‖ := by rw [hz_norm]; field_simp [hz_norm ▸ hzpos.ne']
    rw [hcancel] at hx
    nlinarith [hx]

private theorem posSemidef_congruenceSymbol_of_le {n : ℕ}
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) {η c : ℝ} (hc : 0 < c)
    (hle : c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ η) :
    (η • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
      c • (vecMulVec (Pi.single 0 1) (covectorVelVec ζ) +
        vecMulVec (covectorVelVec ζ) (Pi.single 0 1))).PosSemidef := by
  set ζ' := ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  set z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ζ'
  have hz_norm : ‖z‖ = ‖ζ'‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map ζ'
  have hη : 0 ≤ η := le_trans (mul_nonneg hc.le (norm_nonneg _)) hle
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm]
    ext k l
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      vecMulVec_apply, smul_eq_mul]
    by_cases hkl : k = l <;> simp [hkl, eq_comm, mul_comm, add_comm]
  · rw [star_trivial, dotProduct_congruenceSymbol_mulVec]
    set v := WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc.succ)
    have hcs : |⟪z, v⟫| ≤ ‖ζ'‖ * ‖v‖ := hz_norm ▸ abs_real_inner_le_norm z v
    have h2 : |2 * c * x 0 * ⟪z, v⟫| ≤ 2 * c * |x 0| * (‖ζ'‖ * ‖v‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have ham : 2 * |x 0| * ‖v‖ ≤ x 0 ^ 2 + ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (|x 0| - ‖v‖), sq_abs (x 0)]
    have h3 : 2 * c * |x 0| * (‖ζ'‖ * ‖v‖) ≤ c * ‖ζ'‖ * (x 0 ^ 2 + ‖v‖ ^ 2) := by
      have : 2 * c * |x 0| * (‖ζ'‖ * ‖v‖) = c * ‖ζ'‖ * (2 * |x 0| * ‖v‖) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left ham (mul_nonneg hc.le (norm_nonneg _))
    have h1 : -(c * ‖ζ'‖ * (x 0 ^ 2 + ‖v‖ ^ 2)) ≤ 2 * c * x 0 * ⟪z, v⟫ := by
      linarith [neg_abs_le (2 * c * x 0 * ⟪z, v⟫)]
    nlinarith [h1, mul_nonneg hη (sq_nonneg (x (Fin.last (n + 1)))),
      mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖v‖))]

/-- **Positive semidefiniteness of the Euler symbol.** At an admissible state `U = (ρ, v, s)`,
`σ(U; ζ)` is positive semidefinite if and only if `c |ζ′| ≤ ζ(1, v)`. -/
theorem posSemidef_symbol_quasilinearSystem_iff {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol U ζ).PosSemidef ↔
      e.soundSpeed (U 0, U (Fin.last (n + 1))) *
          ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤
        ζ (1, ((stateEquiv n).symm U).2.1) := by
  rw [← (e.isUnit_congruenceMatrix hU).posSemidef_star_left_conjugate_iff,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    e.congruenceMatrix_transpose_mul_symbol hU ζ]
  exact ⟨le_of_posSemidef_congruenceSymbol ζ,
    posSemidef_congruenceSymbol_of_le ζ
      (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU))⟩

/-- **Positive definiteness of the Euler symbol.** At an admissible state `U = (ρ, v, s)`,
`σ(U; ζ)` is positive definite if and only if `c |ζ′| < ζ(1, v)`. -/
theorem posDef_symbol_quasilinearSystem_iff {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol U ζ).PosDef ↔
      e.soundSpeed (U 0, U (Fin.last (n + 1))) *
          ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ <
        ζ (1, ((stateEquiv n).symm U).2.1) := by
  have hr : 0 ≤ e.soundSpeed (U 0, U (Fin.last (n + 1))) *
      ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ :=
    mul_nonneg (e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)).le (norm_nonneg _)
  constructor
  · intro hpd
    have hle := (e.posSemidef_symbol_quasilinearSystem_iff hU ζ).mp hpd.posSemidef
    have hne := mt (e.det_symbol_quasilinearSystem_eq_zero_iff hU ζ).mpr hpd.det_pos.ne'
    push Not at hne
    have habs : |ζ (1, ((stateEquiv n).symm U).2.1)| = ζ (1, ((stateEquiv n).symm U).2.1) :=
      abs_of_nonneg (hr.trans hle)
    exact lt_of_le_of_ne hle (fun heq ↦ hne.1 (habs.trans heq.symm))
  · intro hlt
    have hpsd := (e.posSemidef_symbol_quasilinearSystem_iff hU ζ).mpr hlt.le
    rw [hpsd.posDef_iff_det_ne_zero, ne_eq, e.det_symbol_quasilinearSystem_eq_zero_iff hU ζ]
    have hpos : 0 < ζ (1, ((stateEquiv n).symm U).2.1) := hr.trans_lt hlt
    rw [abs_of_pos hpos]
    rintro (h | h) <;> linarith

/-- The **acoustical cone map** on the packed state space `ℝ^{n + 2}`, assigning to a state
`U = (ρ, v, s)` its sound speed `c(ρ, s)` and velocity `v`. -/
noncomputable def acousticalConeMap (n : ℕ) (U : EuclideanSpace ℝ (Fin (n + 2))) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (e.soundSpeed (U 0, U (Fin.last (n + 1))), ((stateEquiv n).symm U).2.1)

/-- The first component of the acoustical cone map is the sound speed. -/
@[simp]
theorem acousticalConeMap_fst {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    (e.acousticalConeMap n U).1 = e.soundSpeed (U 0, U (Fin.last (n + 1))) := (rfl)

/-- The second component of the acoustical cone map is the fluid velocity. -/
@[simp]
theorem acousticalConeMap_snd {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2))) :
    (e.acousticalConeMap n U).2 = ((stateEquiv n).symm U).2.1 := (rfl)

/-- On a packed fluid state `(ρ, v, s)`, the acoustical cone map returns `(c(ρ, s), v)`. -/
@[simp]
theorem acousticalConeMap_stateEquiv {n : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.acousticalConeMap n (stateEquiv n u) = (e.soundSpeed (u.1, u.2.2), u.2.1) := by
  ext <;> simp [acousticalConeMap]

/-- At an admissible state, the sound speed component of the acoustical cone map is positive. -/
theorem acousticalConeMap_fst_pos {n : ℕ} {U : EuclideanSpace ℝ (Fin (n + 2))}
    (hU : U ∈ (e.quasilinearSystem n).domain) : 0 < (e.acousticalConeMap n U).1 :=
  e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU)

/-- The acoustical cone map is continuous on the admissible state domain. -/
theorem continuousOn_acousticalConeMap (n : ℕ) :
    ContinuousOn (e.acousticalConeMap n) (e.quasilinearSystem n).domain :=
  (e.contDiffOn_soundSpeed.continuousOn.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + 1))).continuous).continuousOn
      fun _ h ↦ e.mem_quasilinearSystem_domain_iff.mp h).prodMk
    (continuous_fst.comp (continuous_snd.comp (stateEquiv n).symm.continuous)).continuousOn

/-- **Sound-cone domination.** At an admissible state, the sound cone `(c(U), v)` dominates the
full compressible Euler system. -/
theorem dominates_quasilinearSystem_acousticalConeMap {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain) :
    (e.quasilinearSystem n).Dominates U
      (e.acousticalConeMap n U).1 (e.acousticalConeMap n U).2 := by
  rw [QuasilinearSystem.dominates_iff]
  exact ⟨e.soundSpeed_pos (e.mem_quasilinearSystem_domain_iff.mp hU), fun ζ hζ ↦
    (e.posSemidef_symbol_quasilinearSystem_iff hU ζ).mpr hζ⟩

/-- Any round cone `(c′, w)` containing the sound cone, `c(U) + ‖v − w‖ ≤ c′`, dominates the full
compressible Euler system at `U`. -/
theorem dominates_quasilinearSystem_of_add_norm_sub_le {n : ℕ}
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    {c' : ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hc' : (e.acousticalConeMap n U).1 + ‖(e.acousticalConeMap n U).2 - w‖ ≤ c') :
    (e.quasilinearSystem n).Dominates U c' w :=
  QuasilinearSystem.Dominates.mono (e.quasilinearSystem n)
    (e.dominates_quasilinearSystem_acousticalConeMap hU) (by simpa [norm_sub_rev] using hc')

/-- **Exact characterization of dominating round cones.** In positive space dimension `n ≥ 1`, a
round cone `(c′, w)` dominates the full compressible Euler system at an admissible state
`U = (ρ, v, s)` if and only if `c(U) + ‖v − w‖ ≤ c′`. In particular, the acoustical cone
`(c(U), v)` is the least dominating cone. -/
theorem dominates_quasilinearSystem_iff {n : ℕ} [NeZero n]
    {U : EuclideanSpace ℝ (Fin (n + 2))} (hU : U ∈ (e.quasilinearSystem n).domain)
    {c' : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    (e.quasilinearSystem n).Dominates U c' w ↔
      (e.acousticalConeMap n U).1 + ‖(e.acousticalConeMap n U).2 - w‖ ≤ c' := by
  refine ⟨fun hdom ↦ ?_, e.dominates_quasilinearSystem_of_add_norm_sub_le hU⟩
  set v := ((stateEquiv n).symm U).2.1
  obtain ⟨u, hu_norm, hu_inner⟩ :
      ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ⟪u, v - w⟫ = -‖v - w‖ := by
    by_cases hvw : v - w = 0
    · refine ⟨EuclideanSpace.single (0 : Fin n) 1, by simp, by simp [hvw]⟩
    · have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr hvw
      refine ⟨-(‖v - w‖⁻¹ • (v - w)), ?_, ?_⟩
      · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      · rw [inner_neg_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
  let ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (c' - ⟪u, w⟫) • fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) +
      (innerSL ℝ u).comp (snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hζ' : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) = innerSL ℝ u := by
    ext x; simp [ζ]
  have hζ'_norm : ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = 1 := by
    rw [hζ', innerSL_apply_norm, hu_norm]
  have hζw : ζ (1, w) = c' := by simp [ζ]
  have hζv : ζ (1, v) = c' - ‖v - w‖ := by
    have : ⟪u, v⟫ - ⟪u, w⟫ = -‖v - w‖ := by rwa [← inner_sub_right]
    have hval : ζ (1, v) = c' - ⟪u, w⟫ + ⟪u, v⟫ := by simp [ζ]
    linarith
  have hpsd := ((QuasilinearSystem.dominates_iff _ _ _ _).mp hdom).2 ζ
    (by rw [hζ'_norm, hζw, mul_one])
  have hle := (e.posSemidef_symbol_quasilinearSystem_iff hU ζ).mp hpsd
  rw [hζ'_norm, mul_one, hζv] at hle
  simp only [acousticalConeMap_fst, acousticalConeMap_snd]
  linarith

end TauCeti.CompressibleEuler.EquationOfState
