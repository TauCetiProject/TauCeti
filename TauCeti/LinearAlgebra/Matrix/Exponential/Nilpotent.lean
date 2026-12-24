/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
public import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.End.Aeval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.RingTheory.Nilpotent.Exp.Basic
/-!
# Rectangular transport of nilpotent matrix exponentials

Intertwining finite exponentials recovers intertwining nilpotent logarithms. Truncation bounds
are used only to compare the polynomial and native exponentials. The native scalar splitting
and nilpotent exponential transport lemmas have no bound parameter.
-/
public section
open scoped BigOperators Matrix
namespace Matrix
variable {ι κ μ : Type*}
/-! ### Recovering nilpotents from finite exponentials -/

/-- The finite exponential at one is the factorial-weighted matrix polynomial. -/
theorem expSeries_at_one_sum [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (d : ℕ) :
    Matrix.expSeries N d (1 : ℂ) = ∑ k ∈ Finset.range d, ((k.factorial : ℂ)⁻¹) • N ^ k := by
  simp only [Matrix.expSeries_def, one_pow, one_mul, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.coe_id, Matrix.map_id]

/-- The finite polynomial at a valid nilpotence bound is the native nilpotent exponential. -/
theorem expSeries_one_eq_exp [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    (Matrix.expSeries N d (1 : ℂ)) = IsNilpotent.exp N := by
  rw [IsNilpotent.exp_eq_sum hN, expSeries_at_one_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← IsScalarTower.algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹)]
  simp

/-- Rectangular intertwining of unipotent matrices passes to their finite logarithms.
A common bound is chosen from the two separate nilpotence proofs. -/
theorem RectIntertwines.nilpotentLog [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : IsNilpotent (U - 1)) (hV : IsNilpotent (V - 1)) (hP : RectIntertwines P U V) :
    RectIntertwines P (IsNilpotent.log U) (IsNilpotent.log V) := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := hV
  let d := max a b
  have hU : (U - 1) ^ d = 0 := pow_eq_zero_of_le (le_max_left _ _) ha
  have hV : (V - 1) ^ d = 0 := pow_eq_zero_of_le (le_max_right _ _) hb
  have hsub : RectIntertwines P (U - 1) (V - 1) := by
    simpa [sub_eq_add_neg] using hP.add_scalar (-1)
  rw [rectIntertwines_iff]
  rw [rectIntertwines_iff] at hsub
  rw [IsNilpotent.log_eq_sum hU, IsNilpotent.log_eq_sum hV, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ ((Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul hsub.symm i).symm)

/-- Finite exponential intertwining forces nilpotent logarithm intertwining. -/
theorem RectIntertwines.of_expSeries [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {d : ℕ}
    (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P ((Matrix.expSeries N d (1 : ℂ))) ((Matrix.expSeries K d (1 : ℂ)))) :
    RectIntertwines P N K := by
  rw [expSeries_one_eq_exp d N hN, expSeries_one_eq_exp d K hK] at hP
  simpa only [IsNilpotent.log_exp ⟨d, hN⟩, IsNilpotent.log_exp ⟨d, hK⟩] using
    hP.nilpotentLog ⟨d, IsNilpotent.pow_exp_sub_one_eq_zero hN⟩
      ⟨d, IsNilpotent.pow_exp_sub_one_eq_zero hK⟩

/-- A rectangular intertwiner of nilpotent parts intertwines their finite exponentials. -/
theorem RectIntertwines.expSeries [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) :
    RectIntertwines P ((Matrix.expSeries N d (1 : ℂ))) ((Matrix.expSeries K d (1 : ℂ))) := by
  classical
  rw [rectIntertwines_iff]
  rw [expSeries_at_one_sum, expSeries_at_one_sum]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (((k.factorial : ℂ)⁻¹) • ·)
    ((Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul ((rectIntertwines_iff _ _ _).mp hP).symm k).symm)
/-- Nilpotent exponential gauges intertwine at every complex parameter. -/
theorem RectIntertwines.expSeries_smul [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c : ℂ) :
    RectIntertwines P (Matrix.expSeries (c • N) d (1 : ℂ))
      (Matrix.expSeries (c • K) d (1 : ℂ)) :=
  (hP.smul_both c).expSeries d

/-- Exact rectangular gauge transport after separating the scalar integer lift. -/
theorem RectIntertwines.mul_smul_expSeries [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c sourceScalar targetScalar qLift : ℂ)
    (hscalar : sourceScalar = targetScalar * qLift) :
    P * (sourceScalar • (Matrix.expSeries (c • N) d (1 : ℂ))) =
      (targetScalar • (Matrix.expSeries (c • K) d (1 : ℂ))) * (qLift • P) := by
  have hExp := hP.expSeries_smul d c
  rw [rectIntertwines_iff] at hExp
  calc
    P * (sourceScalar • (Matrix.expSeries (c • N) d (1 : ℂ))) =
        sourceScalar • (P * (Matrix.expSeries (c • N) d (1 : ℂ))) := Matrix.mul_smul _ _ _
    _ = sourceScalar • ((Matrix.expSeries (c • K) d (1 : ℂ)) * P) := by rw [hExp]
    _ = (targetScalar * qLift) • ((Matrix.expSeries (c • K) d (1 : ℂ)) * P) := by rw [hscalar]
    _ = (targetScalar • (Matrix.expSeries (c • K) d (1 : ℂ))) * (qLift • P) := by
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- The gauge identity acts on actual supplied vectors, not only on formal matrix expressions. -/
theorem RectIntertwines.mulVec_smul_expSeries [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c sourceScalar targetScalar qLift : ℂ)
    (hscalar : sourceScalar = targetScalar * qLift) (v : ι → ℂ) :
    Matrix.mulVec P (Matrix.mulVec (sourceScalar • (Matrix.expSeries (c • N) d (1 : ℂ))) v) =
      Matrix.mulVec (targetScalar • (Matrix.expSeries (c • K) d (1 : ℂ)))
        (Matrix.mulVec (qLift • P) v) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M ↦ Matrix.mulVec M v)
    (hP.mul_smul_expSeries d c sourceScalar targetScalar qLift hscalar)
/-- The finite monodromy exponential of one logarithmic block. -/
noncomputable def nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I) * r) •
    Matrix.expSeries ((2 * Real.pi * Complex.I) • N) d (1 : ℂ)

/-- Characterize the finite scalar-monodromy polynomial. -/
theorem nilpotentBlockMonodromy_def [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) : nilpotentBlockMonodromy d r N =
      Complex.exp ((2 * Real.pi * Complex.I) * r) •
        Matrix.expSeries ((2 * Real.pi * Complex.I) • N) d (1 : ℂ) := by rfl

/-- The native exponential of a logarithmic block is its finite nilpotent exponential. -/
theorem normedSpace_exp_block_eq_nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N)) =
      nilpotentBlockMonodromy d r N := by
  have hd : ((2 * Real.pi * Complex.I) • N) ^ d = 0 := by rw [smul_pow, hN, smul_zero]
  have hnilpotent : NormedSpace.exp ((2 * Real.pi * Complex.I) • N) =
      (Matrix.expSeries ((2 * Real.pi * Complex.I) • N) d (1 : ℂ)) :=
    (IsNilpotent.normedSpace_exp_eq_exp ⟨d, hd⟩).trans (expSeries_one_eq_exp d _ hd).symm
  have hscalar :
      NormedSpace.exp (((2 * Real.pi * Complex.I) * r) • (1 : Matrix ι ι ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I) * r) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext x
    simp only [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hsplit :
      (2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N) =
        ((2 * Real.pi * Complex.I) * r) • (1 : Matrix ι ι ℂ) + (2 * Real.pi * Complex.I) • N := by
    simp [smul_add, smul_smul]
  have hcomm : Commute (((2 * Real.pi * Complex.I) * r) • (1 : Matrix ι ι ℂ))
      ((2 * Real.pi * Complex.I) • N) :=
    (Commute.one_left ((2 * Real.pi * Complex.I) • N)).smul_left ((2 * Real.pi * Complex.I) * r)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm,
    hscalar, hnilpotent, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- Native matrix-exponential monodromy intertwining implies the finite block relation. -/
theorem RectIntertwines.of_normedSpace_exp_blocks [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • (s • (1 : Matrix κ κ ℂ) + K)))) :
    RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K) := by
  rw [normedSpace_exp_block_eq_nilpotentBlockMonodromy d r N hN,
    normedSpace_exp_block_eq_nilpotentBlockMonodromy d s K hK] at hP
  exact hP

/-- Equal scalar eigenvalues force compatibility of the nilpotent logarithms. -/
private theorem rectIntertwines_of_nilpotentBlockMonodromy_of_scalar_eq [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hscalar : Complex.exp ((2 * Real.pi * Complex.I) * r)
        = Complex.exp ((2 * Real.pi * Complex.I) * s))
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) :
    RectIntertwines P N K := by
  have hExp : RectIntertwines P ((Matrix.expSeries ((2 * Real.pi * Complex.I) • N) d (1 : ℂ)))
      ((Matrix.expSeries ((2 * Real.pi * Complex.I) • K) d (1 : ℂ))) := by
    rw [rectIntertwines_iff] at hP ⊢
    simp only [nilpotentBlockMonodromy] at hP
    rw [Matrix.mul_smul, Matrix.smul_mul, hscalar] at hP
    exact (smul_right_inj (Complex.exp_ne_zero _)).mp hP
  have hScaled := hExp.of_expSeries
    (by rw [smul_pow, hN, smul_zero])
    (by rw [smul_pow, hK, smul_zero])
  rw [rectIntertwines_iff] at hScaled ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul] at hScaled
  exact (smul_right_inj Complex.two_pi_I_ne_zero).mp hScaled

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
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    ∃ e, Polynomial.aeval (nilpotentBlockMonodromy d r N).mulVecLin
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * r))) ^ e) = 0 := by
  let U := Matrix.expSeries ((2 * Real.pi * Complex.I) • N) d (1 : ℂ)
  have hU : IsNilpotent (U - 1) := by
    dsimp only [U]
    rw [expSeries_one_eq_exp d _ (by rw [smul_pow, hN, smul_zero])]
    exact IsNilpotent.isNilpotent_exp_sub_one ⟨d, by rw [smul_pow, hN, smul_zero]⟩
  simpa only [nilpotentBlockMonodromy_def] using
    exists_aeval_pow_sub_C_eq_zero (Complex.exp ((2 * Real.pi * Complex.I) * r)) U hU

/-- Unequal scalar eigenvalues force a block to vanish, without diagonalizability. -/
theorem RectIntertwines.eq_zero_of_nilpotentBlockMonodromy_scalar_ne
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hscalar : Complex.exp ((2 * Real.pi * Complex.I) * r)
        ≠ Complex.exp ((2 * Real.pi * Complex.I) * s))
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) :
    P = 0 := by
  obtain ⟨e, hp⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero d r N hN
  obtain ⟨e', hq⟩ := exists_aeval_monodromy_pow_sub_C_eq_zero d s K hK
  have hcomp : (nilpotentBlockMonodromy d s K).mulVecLin.comp P.mulVecLin =
      P.mulVecLin.comp (nilpotentBlockMonodromy d r N).mulVecLin := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin ((rectIntertwines_iff _ _ _).mp hP).symm
  have hc : IsCoprime
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * r))) ^ e)
      ((Polynomial.X - Polynomial.C (Complex.exp ((2 * Real.pi * Complex.I) * s))) ^ e') :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hscalar).isUnit).pow
  apply Matrix.mulVecLin_injective
  simpa only [Matrix.mulVecLin_zero] using
    Module.End.eq_zero_of_comp_eq_of_isCoprime hcomp hp hq hc

/-- Monodromy intertwining always intertwines the nilpotent logarithms: unmatched blocks vanish. -/
theorem RectIntertwines.of_nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix κ ι ℂ}
    {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {r s : ℂ} {d : ℕ}
    (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) : RectIntertwines P N K := by
  by_cases hs : Complex.exp ((2 * Real.pi * Complex.I) * r) =
      Complex.exp ((2 * Real.pi * Complex.I) * s)
  · exact rectIntertwines_of_nilpotentBlockMonodromy_of_scalar_eq hN hK hs hP
  · rw [hP.eq_zero_of_nilpotentBlockMonodromy_scalar_ne hN hK hs]
    exact RectIntertwines.zero

/-- Splitting a scalar matrix from a matrix exponential needs no nilpotence bound. -/
theorem exp_smul_add_scalar_eq [Fintype ι] [DecidableEq ι]
    (c r : ℂ) (N : Matrix ι ι ℂ) :
    NormedSpace.exp (c • (r • (1 : Matrix ι ι ℂ) + N)) =
      Complex.exp (c * r) • NormedSpace.exp (c • N) := by
  have hscalar : NormedSpace.exp ((c * r) • (1 : Matrix ι ι ℂ)) =
      Complex.exp (c * r) • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
    congr 1
    funext x
    simp only [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hcomm := (Commute.one_left (c • N)).smul_left (c * r)
  rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ hcomm, hscalar,
    Matrix.smul_mul, Matrix.one_mul]

/-- Native matrix exponentials of intertwined nilpotents are intertwined. -/
theorem RectIntertwines.normedSpace_exp [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix κ ι ℂ}
    {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (hN : IsNilpotent N) (hK : IsNilpotent K) (c : ℂ) :
    RectIntertwines P (NormedSpace.exp (c • N)) (NormedSpace.exp (c • K)) := by
  obtain ⟨a, ha⟩ := hN
  obtain ⟨b, hb⟩ := hK
  let d := max a b
  have hn : (c • N) ^ d = 0 := by
    rw [smul_pow, pow_eq_zero_of_le (le_max_left _ _) ha, smul_zero]
  have hk : (c • K) ^ d = 0 := by
    rw [smul_pow, pow_eq_zero_of_le (le_max_right _ _) hb, smul_zero]
  rw [IsNilpotent.normedSpace_exp_eq_exp ⟨d, hn⟩,
    IsNilpotent.normedSpace_exp_eq_exp ⟨d, hk⟩,
    ← expSeries_one_eq_exp d _ hn, ← expSeries_one_eq_exp d _ hk]
  exact (hP.smul_both c).expSeries d

/-- The actual matrix-exponential gauge of a logarithmic block, at any real cusp width. -/
noncomputable def blockGauge [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N))

/-- Characterize the gauge by the actual matrix exponential. -/
theorem blockGauge_def [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) :
    blockGauge r N w τ =
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N)) := by rfl

/-- Scalar and nilpotent parts of the gauge separate without a truncation bound. -/
theorem blockGauge_eq [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) :
    blockGauge r N w τ = Complex.exp ((2 * Real.pi * Complex.I) * r * τ / (w : ℂ)) •
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • N) := by
  rw [blockGauge_def, Matrix.exp_smul_add_scalar_eq]
  congr 2
  ring

open scoped Matrix.Norms.Operator in
/-- Every entry of the gauge is continuous in the cusp coordinate. -/
theorem continuous_blockGauge_apply [Fintype ι] [DecidableEq ι]
    (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (x y : ι) :
    Continuous (fun τ ↦ blockGauge r N w τ x y) := by
  simp_rw [blockGauge_def]
  have h : Continuous (fun τ : ℂ ↦
      NormedSpace.exp (((2 * Real.pi * Complex.I) * (τ / (w : ℂ))) • (r • 1 + N))) :=
    NormedSpace.exp_continuous.comp (by fun_prop)
  exact (continuous_apply y).comp ((continuous_apply x).comp h)


end Matrix
