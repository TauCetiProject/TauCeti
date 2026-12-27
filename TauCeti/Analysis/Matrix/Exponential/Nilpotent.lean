/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.LinearAlgebra.Matrix.Intertwining
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.Log
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.ToLin
/-!
# Rectangular transport of nilpotent matrix exponentials

Native exponential monodromy intertwiners vanish between unequal scalar eigenvalues and always
intertwine the nilpotent parts.
-/
public section
open scoped BigOperators Matrix
namespace Matrix
variable {ι κ μ : Type*}
/-! ### Recovering nilpotents from native exponentials -/

/-- For nilpotent square matrices, a rectangular matrix intertwines their native
exponentials exactly when it intertwines the matrices themselves. -/
theorem RectIntertwines.normedSpace_exp_iff [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hN : IsNilpotent N) (hK : IsNilpotent K) :
    RectIntertwines P (NormedSpace.exp N) (NormedSpace.exp K) ↔
      RectIntertwines P N K := by
  constructor
  · intro hP
    have htoN (M : Matrix ι ι ℂ) : Matrix.toLinAlgEquiv' M = M.mulVecLin :=
      LinearMap.ext fun x ↦ Matrix.toLinAlgEquiv'_apply M x
    have htoK (M : Matrix κ κ ℂ) : Matrix.toLinAlgEquiv' M = M.mulVecLin :=
      LinearMap.ext fun x ↦ Matrix.toLinAlgEquiv'_apply M x
    have hNlin : IsNilpotent (Matrix.toLinAlgEquiv' N) := hN.map Matrix.toLinAlgEquiv'
    have hKlin : IsNilpotent (Matrix.toLinAlgEquiv' K) := hK.map Matrix.toLinAlgEquiv'
    have hmatrix : P * IsNilpotent.exp N = IsNilpotent.exp K * P := by
      simpa only [← hN.normedSpace_exp_eq_exp, ← hK.normedSpace_exp_eq_exp] using
        (Matrix.rectIntertwines_iff _ _ _).mp hP
    have hcomp : P.mulVecLin.comp (IsNilpotent.exp (Matrix.toLinAlgEquiv' N)) =
        (IsNilpotent.exp (Matrix.toLinAlgEquiv' K)).comp P.mulVecLin := by
      have hm := congrArg Matrix.mulVecLin hmatrix
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul] at hm
      rw [← hN.map_exp Matrix.toLinAlgEquiv', ← hK.map_exp Matrix.toLinAlgEquiv',
        htoN, htoK]
      exact hm
    have hlin := (Module.End.comp_exp_eq_exp_comp_iff hNlin hKlin).mp hcomp
    rw [htoN, htoK] at hlin
    rw [Matrix.rectIntertwines_iff]
    apply Matrix.mulVecLin_injective
    simpa only [Matrix.mulVecLin_mul] using hlin
  · intro hP
    rw [Matrix.rectIntertwines_iff] at hP ⊢
    simpa only [one_smul] using
      (Matrix.exp_smul_mul_eq_mul_exp_smul_of_mul_eq_mul hP.symm (1 : ℂ)).symm

private theorem exists_aeval_pow_sub_C_eq_zero [Fintype ι] [DecidableEq ι]
    (a : ℂ) (U : Matrix ι ι ℂ) (hU : IsNilpotent (U - 1)) :
    ∃ e, Polynomial.aeval (a • U).mulVecLin ((Polynomial.X - Polynomial.C a) ^ e) = 0 := by
  obtain ⟨e, he⟩ := hU
  have hpow : (a • U - a • 1) ^ e = 0 := by
    rw [← smul_sub, smul_pow, he, smul_zero]
  have hlin : Matrix.toLinAlgEquiv' U = U.mulVecLin :=
    LinearMap.ext fun x ↦ Matrix.toLinAlgEquiv'_apply U x
  refine ⟨e, ?_⟩
  simpa [Algebra.algebraMap_eq_smul_one, hlin] using
    congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) hpow

private theorem exists_aeval_monodromy_pow_sub_C_eq_zero [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (hN : IsNilpotent N) :
    ∃ e, Polynomial.aeval
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N))).mulVecLin
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * r))) ^ e) = 0 := by
  let U := NormedSpace.exp ((2 * Real.pi * Complex.I) • N)
  have hcN : IsNilpotent ((2 * Real.pi * Complex.I) • N) := hN.smul _
  have hU : IsNilpotent (U - 1) := by
    dsimp only [U]
    rw [hcN.normedSpace_exp_eq_exp]
    exact IsNilpotent.isNilpotent_exp_sub_one hcN
  rw [Matrix.exp_smul_smul_one_add]
  exact
    exists_aeval_pow_sub_C_eq_zero (Complex.exp ((2 * Real.pi * Complex.I) * r)) U hU

/-- Unequal scalar eigenvalues force a block to vanish, without diagonalizability. -/
theorem RectIntertwines.eq_zero_of_normedSpace_exp_smul_add_scalar_ne
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} (hN : IsNilpotent N) (hK : IsNilpotent K)
    (hscalar : Complex.exp ((2 * Real.pi * Complex.I) * r)
        ≠ Complex.exp ((2 * Real.pi * Complex.I) * s))
    (hP : RectIntertwines P
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (s • (1 : Matrix κ κ ℂ) + K)))) :
    P = 0 := by
  obtain ⟨e, hp⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero r N hN
  obtain ⟨e', hq⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero s K hK
  have hcomp :
      (NormedSpace.exp
        ((2 * Real.pi * Complex.I) • (s • (1 : Matrix κ κ ℂ) + K))).mulVecLin.comp P.mulVecLin =
      P.mulVecLin.comp
        (NormedSpace.exp
          ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N))).mulVecLin := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin ((rectIntertwines_iff _ _ _).mp hP).symm
  have hc : IsCoprime
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * r))) ^ e)
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * s))) ^ e') :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hscalar).isUnit).pow
  apply Matrix.mulVecLin_injective
  simpa only [Matrix.mulVecLin_zero] using
    Module.End.eq_zero_of_comp_eq_of_isCoprime hcomp hp hq hc

/-- If nilpotent matrices `N` and `K` have monodromies
`exp (2πi (r • 1 + N))` and `exp (2πi (s • 1 + K))` intertwined by `P`, then
`P * N = K * P`, for any `r` and `s`. -/
theorem RectIntertwines.of_normedSpace_exp_smul_add [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix κ ι ℂ}
    {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {r s : ℂ}
    (hN : IsNilpotent N) (hK : IsNilpotent K)
    (hP : RectIntertwines P
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (s • (1 : Matrix κ κ ℂ) + K)))) :
    RectIntertwines P N K := by
  by_cases hs : Complex.exp ((2 * Real.pi * Complex.I) * r) =
      Complex.exp ((2 * Real.pi * Complex.I) * s)
  · have hExp : RectIntertwines P
        (NormedSpace.exp ((2 * Real.pi * Complex.I) • N))
        (NormedSpace.exp ((2 * Real.pi * Complex.I) • K)) := by
      rw [rectIntertwines_iff] at hP ⊢
      rw [Matrix.exp_smul_smul_one_add, Matrix.exp_smul_smul_one_add,
        Matrix.mul_smul, Matrix.smul_mul, hs] at hP
      exact (smul_right_inj (Complex.exp_ne_zero _)).mp hP
    have hScaled :=
      (RectIntertwines.normedSpace_exp_iff (hN.smul _) (hK.smul _)).mp hExp
    rw [rectIntertwines_iff] at hScaled ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul] at hScaled
    exact (smul_right_inj Complex.two_pi_I_ne_zero).mp hScaled
  · rw [hP.eq_zero_of_normedSpace_exp_smul_add_scalar_ne hN hK hs]
    simp


end Matrix
