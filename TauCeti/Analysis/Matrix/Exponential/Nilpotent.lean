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

For nilpotent `N` and `K`, a rectangular matrix intertwines `exp (c • (r • 1 + N))` with
`exp (c • (s • 1 + K))` only if it vanishes when `exp (c * r) ≠ exp (c * s)`, and it always
intertwines `N` with `K` when `c ≠ 0`.
-/
public section
open scoped BigOperators Matrix
namespace Matrix
variable {ι κ μ : Type*}
/-! ### Recovering nilpotents from native exponentials -/

/-- For nilpotent square matrices over a commutative topological `ℚ`-algebra, a rectangular
matrix intertwines their exponentials exactly when it intertwines the matrices themselves. -/
theorem RectIntertwines.normedSpace_exp_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι R} {N : Matrix ι ι R} {K : Matrix κ κ R}
    (hN : IsNilpotent N) (hK : IsNilpotent K) :
    RectIntertwines P (NormedSpace.exp N) (NormedSpace.exp K) ↔
      RectIntertwines P N K := by
  have htoN (M : Matrix ι ι R) : Matrix.toLinAlgEquiv' M = M.mulVecLin :=
    LinearMap.ext fun x ↦ Matrix.toLinAlgEquiv'_apply M x
  have htoK (M : Matrix κ κ R) : Matrix.toLinAlgEquiv' M = M.mulVecLin :=
    LinearMap.ext fun x ↦ Matrix.toLinAlgEquiv'_apply M x
  have hNlin : IsNilpotent (Matrix.toLinAlgEquiv' N) := hN.map Matrix.toLinAlgEquiv'
  have hKlin : IsNilpotent (Matrix.toLinAlgEquiv' K) := hK.map Matrix.toLinAlgEquiv'
  have hiff := Module.End.comp_exp_eq_exp_comp_iff (f := P.mulVecLin) hNlin hKlin
  rw [← hN.map_exp Matrix.toLinAlgEquiv', ← hK.map_exp Matrix.toLinAlgEquiv', htoN, htoK,
    htoN, htoK, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, Matrix.mulVecLin_injective.eq_iff,
    Matrix.mulVecLin_injective.eq_iff] at hiff
  rw [rectIntertwines_iff, rectIntertwines_iff, hN.normedSpace_exp_eq_exp,
    hK.normedSpace_exp_eq_exp]
  exact hiff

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
    (c r : ℂ) (N : Matrix ι ι ℂ) (hN : IsNilpotent N) :
    ∃ e, Polynomial.aeval
      (NormedSpace.exp (c • (r • (1 : Matrix ι ι ℂ) + N))).mulVecLin
      ((Polynomial.X - Polynomial.C (Complex.exp (c * r))) ^ e) = 0 := by
  let U := NormedSpace.exp (c • N)
  have hcN : IsNilpotent (c • N) := hN.smul _
  have hU : IsNilpotent (U - 1) := by
    dsimp only [U]
    rw [hcN.normedSpace_exp_eq_exp]
    exact IsNilpotent.isNilpotent_exp_sub_one hcN
  rw [Matrix.exp_smul_smul_one_add, ← Complex.exp_eq_exp_ℂ]
  exact exists_aeval_pow_sub_C_eq_zero (Complex.exp (c * r)) U hU

/-- Let `N` and `K` be nilpotent. If `P` intertwines `exp (c • (r • 1 + N))` with
`exp (c • (s • 1 + K))` and `exp (c * r) ≠ exp (c * s)`, then `P = 0`. No diagonalizability is
assumed. -/
theorem RectIntertwines.eq_zero_of_normedSpace_exp_smul_add_scalar_ne
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {c r s : ℂ} (hN : IsNilpotent N) (hK : IsNilpotent K)
    (hscalar : Complex.exp (c * r) ≠ Complex.exp (c * s))
    (hP : RectIntertwines P
      (NormedSpace.exp (c • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp (c • (s • (1 : Matrix κ κ ℂ) + K)))) :
    P = 0 := by
  obtain ⟨e, hp⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero c r N hN
  obtain ⟨e', hq⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero c s K hK
  have hcomp :
      (NormedSpace.exp (c • (s • (1 : Matrix κ κ ℂ) + K))).mulVecLin.comp P.mulVecLin =
      P.mulVecLin.comp (NormedSpace.exp (c • (r • (1 : Matrix ι ι ℂ) + N))).mulVecLin := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin ((rectIntertwines_iff _ _ _).mp hP).symm
  have hc : IsCoprime
      ((Polynomial.X - Polynomial.C (Complex.exp (c * r))) ^ e)
      ((Polynomial.X - Polynomial.C (Complex.exp (c * s))) ^ e') :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hscalar).isUnit).pow
  apply Matrix.mulVecLin_injective
  simpa only [Matrix.mulVecLin_zero] using
    Module.End.eq_zero_of_comp_eq_of_isCoprime hcomp hp hq hc

/-- Let `N` and `K` be nilpotent and `c ≠ 0`. If `P` intertwines `exp (c • (r • 1 + N))` with
`exp (c • (s • 1 + K))`, then `P * N = K * P`, for any `r` and `s`. -/
theorem RectIntertwines.of_normedSpace_exp_smul_add [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix κ ι ℂ}
    {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {c r s : ℂ} (hc : c ≠ 0)
    (hN : IsNilpotent N) (hK : IsNilpotent K)
    (hP : RectIntertwines P
      (NormedSpace.exp (c • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp (c • (s • (1 : Matrix κ κ ℂ) + K)))) :
    RectIntertwines P N K := by
  by_cases hs : Complex.exp (c * r) = Complex.exp (c * s)
  · have hExp : RectIntertwines P (NormedSpace.exp (c • N)) (NormedSpace.exp (c • K)) := by
      rw [rectIntertwines_iff] at hP ⊢
      rw [Matrix.exp_smul_smul_one_add, Matrix.exp_smul_smul_one_add, ← Complex.exp_eq_exp_ℂ,
        Matrix.mul_smul, Matrix.smul_mul, hs] at hP
      exact (smul_right_inj (Complex.exp_ne_zero _)).mp hP
    have hScaled :=
      (RectIntertwines.normedSpace_exp_iff (hN.smul _) (hK.smul _)).mp hExp
    rw [rectIntertwines_iff] at hScaled ⊢
    rw [Matrix.mul_smul, Matrix.smul_mul] at hScaled
    exact (smul_right_inj hc).mp hScaled
  · rw [hP.eq_zero_of_normedSpace_exp_smul_add_scalar_ne hN hK hs]
    simp

end Matrix
