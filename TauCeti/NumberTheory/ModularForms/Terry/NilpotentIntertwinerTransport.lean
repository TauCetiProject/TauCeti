/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.PowerSeries.Order
/-!
# Transport between nilpotent cusp-monodromy blocks

This file develops the algebra used to transport logarithmic Fourier expansions through a
rectangular intertwiner.  In particular, compatibility with the nilpotent parts is recovered
from compatibility with their finite unipotent exponentials; it is not an input.

The rectangular relation is kept separate from `SemiconjBy`, whose three arguments must live in
one type.  This also makes zero-dimensional source and target blocks automatic.
The construction implements the logarithmic-block extension of §2.2 of the vector-valued modular
functions roadmap (TauCetiRoadmap PR 4974).
-/
public section

open scoped BigOperators Matrix PowerSeries
namespace TauCeti.NilpotentIntertwinerTransport
variable {ι κ μ : Type*}

/-- A rectangular matrix `P` intertwines the square matrices `A` and `B` when `P A = B P`. -/
@[expose] public def RectIntertwines [Fintype ι] [Fintype κ] (P : Matrix κ ι ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Prop :=
  P * A = B * P
namespace RectIntertwines
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
variable {P Q : Matrix κ ι ℂ} {R : Matrix μ κ ℂ}
variable {A A' : Matrix ι ι ℂ} {B B' : Matrix κ κ ℂ} {C : Matrix μ μ ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- The zero rectangular matrix intertwines every pair of square matrices. -/
@[simp]
theorem zero : RectIntertwines (0 : Matrix κ ι ℂ) A B := by
  simp [RectIntertwines]
omit [DecidableEq ι] [DecidableEq κ] in
/-- Rectangular intertwining is closed under addition.  This includes mixing repeated blocks. -/
theorem add (hP : RectIntertwines P A B) (hQ : RectIntertwines Q A B) :
    RectIntertwines (P + Q) A B := by
  unfold RectIntertwines at hP hQ ⊢
  rw [Matrix.add_mul, Matrix.mul_add, hP, hQ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A finite sum of rectangular intertwiners is again a rectangular intertwiner. -/
theorem finset_sum {α : Type*} (s : Finset α) (F : α → Matrix κ ι ℂ)
    (hF : ∀ x ∈ s, RectIntertwines (F x) A B) :
    RectIntertwines (∑ x ∈ s, F x) A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simpa [Finset.sum_insert, hx] using
        (hF x (Finset.mem_insert_self x s)).add
          (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy))

omit [DecidableEq ι] [DecidableEq κ] in
/-- Rectangular intertwining is closed under complex scalar multiplication. -/
theorem smul (c : ℂ) (hP : RectIntertwines P A B) : RectIntertwines (c • P) A B := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.smul_mul, Matrix.mul_smul, hP]
/-- A rectangular intertwiner also intertwines every matching positive power. -/
theorem pow (hP : RectIntertwines P A B) (n : ℕ) : RectIntertwines P (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [RectIntertwines]
  | succ n ih =>
      unfold RectIntertwines at ih hP ⊢
      rw [pow_succ, pow_succ]
      calc
        P * (A ^ n * A) = (P * A ^ n) * A := (Matrix.mul_assoc _ _ _).symm
        _ = (B ^ n * P) * A := by rw [ih]
        _ = B ^ n * (P * A) := Matrix.mul_assoc _ _ _
        _ = B ^ n * (B * P) := by rw [hP]
        _ = (B ^ n * B) * P := (Matrix.mul_assoc _ _ _).symm

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- Rectangular intertwiners compose without an invertibility assumption. -/
theorem mul (hP : RectIntertwines P A B) (hR : RectIntertwines R B C) :
    RectIntertwines (R * P) A C := by
  unfold RectIntertwines at hP hR ⊢
  calc
    (R * P) * A = R * (P * A) := Matrix.mul_assoc _ _ _
    _ = R * (B * P) := by rw [hP]
    _ = (R * B) * P := (Matrix.mul_assoc _ _ _).symm
    _ = (C * R) * P := by rw [hR]
    _ = C * (R * P) := Matrix.mul_assoc _ _ _

/-- Intertwining is preserved by adding scalar matrices to both square matrices. -/
theorem add_scalar (c : ℂ) (hP : RectIntertwines P A B) :
    RectIntertwines P (A + c • 1) (B + c • 1) := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hP, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
omit [DecidableEq ι] [DecidableEq κ] in
/-- Intertwining is preserved when both square matrices are multiplied by the same scalar. -/
theorem smul_both (c : ℂ) (hP : RectIntertwines P A B) :
    RectIntertwines P (c • A) (c • B) := by
  unfold RectIntertwines at hP ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, hP]

end RectIntertwines
/-- The exponential polynomial of a nilpotent matrix, truncated at an explicit bound. -/
noncomputable def truncatedExp [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range d, ((k.factorial : ℂ)⁻¹) • N ^ k
/-! ### Recovering nilpotents from finite exponentials -/

/-- The formal quotient `(exp X - 1) / X`, with constant coefficient one. -/
noncomputable def expTail : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (((n + 1).factorial : ℂ)⁻¹)

/-- The formal exponential series, kept local to the finite logarithm construction. -/
noncomputable def expSeries : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹)
@[simp]
theorem coeff_expTail (n : ℕ) :
    PowerSeries.coeff n expTail = (((n + 1).factorial : ℂ)⁻¹) := by
  simp [expTail]

@[simp]
theorem coeff_expSeries (n : ℕ) :
    PowerSeries.coeff n expSeries = (n.factorial : ℂ)⁻¹ := by
  simp [expSeries]

/-- Splitting the constant term from the formal exponential. -/
theorem expSeries_eq_one_add_X_mul_expTail :
    expSeries = 1 + PowerSeries.X * expTail := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
/-- Evaluating the formal exponential at a nilpotent matrix gives exactly `truncatedExp`. -/
theorem aevalOfPowEqZero_expSeries [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    PowerSeries.aevalOfPowEqZero N hN expSeries = truncatedExp d N := by
  rw [PowerSeries.aevalOfPowEqZero_apply, Polynomial.aeval_def,
    PowerSeries.eval₂_trunc_eq_sum_range]
  simp [truncatedExp, Algebra.smul_def]

/-- Consequently `X * expTail` evaluates to the unipotent exponential minus one. -/
theorem aevalOfPowEqZero_X_mul_expTail [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    PowerSeries.aevalOfPowEqZero N hN (PowerSeries.X * expTail) =
      truncatedExp d N - 1 := by
  have hsplit : PowerSeries.X * expTail = expSeries - 1 := by
    rw [expSeries_eq_one_add_X_mul_expTail]
    ring
  rw [hsplit, map_sub, aevalOfPowEqZero_expSeries]
  simp

/-- The nonconstant part of a finite nilpotent exponential has the same nilpotence bound. -/
theorem truncatedExp_sub_one_pow_eq_zero [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    (truncatedExp d N - 1) ^ d = 0 := by
  rw [← aevalOfPowEqZero_X_mul_expTail d N hN, ← map_pow]
  rw [mul_pow, map_mul, map_pow, PowerSeries.aevalOfPowEqZero_X]
  simp [hN]
/-- Successive finite-degree approximation to the compositional inverse of `q`. -/
noncomputable def inverseApprox (q : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧
  | 0 => 0
  | n + 1 =>
      inverseApprox q n +
        PowerSeries.C
          (PowerSeries.coeff n (PowerSeries.X - (inverseApprox q n).subst q)) *
            PowerSeries.X ^ n

/-- The approximation is a left inverse through degree `n - 1` when `q₁ = 1`. -/
theorem coeff_inverseApprox_subst {q : ℂ⟦X⟧}
    (hq₀ : PowerSeries.constantCoeff q = 0) (hq₁ : PowerSeries.coeff 1 q = 1) :
    ∀ {n k : ℕ}, k < n →
      PowerSeries.coeff k ((inverseApprox q n).subst q) = PowerSeries.coeff k PowerSeries.X := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk
      have hq : PowerSeries.HasSubst q := .of_constantCoeff_zero' hq₀
      rw [inverseApprox, PowerSeries.subst_add hq, PowerSeries.subst_mul hq,
        PowerSeries.subst_C, PowerSeries.subst_pow hq, PowerSeries.subst_X hq]
      by_cases hkn : k < n
      · have hpow : PowerSeries.coeff k (q ^ n) = 0 :=
          PowerSeries.coeff_pow_eq_zero_of_lt hq₀ hkn
        rw [map_add]
        change PowerSeries.coeff k ((inverseApprox q n).subst q) +
          PowerSeries.coeff k
            (PowerSeries.C (PowerSeries.coeff n
              (PowerSeries.X - (inverseApprox q n).subst q)) * q ^ n) = _
        rw [PowerSeries.coeff_C_mul, hpow]
        simp [ih hkn]
      · have hkn' : k = n := by omega
        subst k
        have hpow : PowerSeries.coeff n (q ^ n) = 1 := by
          simpa [hq₁] using PowerSeries.coeff_pow_mul_of_le_order (n := 1)
            (PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hq₀) n
        rw [map_add]
        change PowerSeries.coeff n ((inverseApprox q n).subst q) +
          PowerSeries.coeff n
            (PowerSeries.C (PowerSeries.coeff n
              (PowerSeries.X - (inverseApprox q n).subst q)) * q ^ n) = _
        rw [PowerSeries.coeff_C_mul, hpow]
        rw [map_sub]
        ring

/-- The finite inverse relation, expressed in the native jet algebra. -/
theorem jet_inverseApprox_subst (q : ℂ⟦X⟧)
    (hq₀ : PowerSeries.constantCoeff q = 0) (hq₁ : PowerSeries.coeff 1 q = 1) (d : ℕ) :
    PowerSeries.jet ℂ d ((inverseApprox q d).subst q) =
      PowerSeries.jet ℂ d PowerSeries.X := by
  exact PowerSeries.jet_eq_jet_iff.mpr fun k hk ↦ coeff_inverseApprox_subst hq₀ hq₁ hk
@[simp]
theorem constantCoeff_X_mul_expTail :
    PowerSeries.constantCoeff (PowerSeries.X * expTail) = 0 := by
  simp

theorem coeff_one_X_mul_expTail :
    PowerSeries.coeff 1 (PowerSeries.X * expTail) = 1 := by
  simp only [PowerSeries.coeff_succ_X_mul, coeff_expTail, zero_add,
    Nat.factorial_one, Nat.cast_one, inv_one]

/-- The finite formal logarithm of a nilpotent unipotent exponential recovers its exponent. -/
theorem finiteLog_truncatedExp_sub_one [Fintype ι] [DecidableEq ι]
    (d : ℕ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    Polynomial.aeval (truncatedExp d N - 1)
        (PowerSeries.trunc d (inverseApprox (PowerSeries.X * expTail) d)) = N := by
  let q : ℂ⟦X⟧ := PowerSeries.X * expTail
  have htrunc :
      PowerSeries.trunc d ((inverseApprox q d).subst q) =
        PowerSeries.trunc d PowerSeries.X := by
    apply AddMonoidAlgebra.ext
    ext k
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hk
    · exact coeff_inverseApprox_subst (q := q)
        (by simp [q]) (by simp [q, PowerSeries.coeff_succ_X_mul]) hk
    · rfl
  have heval :
      PowerSeries.aevalOfPowEqZero N hN ((inverseApprox q d).subst q) = N := by
    calc
      PowerSeries.aevalOfPowEqZero N hN ((inverseApprox q d).subst q) =
          Polynomial.aeval N (PowerSeries.trunc d ((inverseApprox q d).subst q)) :=
        PowerSeries.aevalOfPowEqZero_apply hN _
      _ = Polynomial.aeval N (PowerSeries.trunc d PowerSeries.X) := by rw [htrunc]
      _ = PowerSeries.aevalOfPowEqZero N hN PowerSeries.X :=
        (PowerSeries.aevalOfPowEqZero_apply hN _).symm
      _ = N := PowerSeries.aevalOfPowEqZero_X hN
  rw [PowerSeries.aevalOfPowEqZero_subst hN (by simp [q]),
    show PowerSeries.aevalOfPowEqZero N hN q = truncatedExp d N - 1 by
      simpa [q] using aevalOfPowEqZero_X_mul_expTail d N hN] at heval
  exact heval
/-- Equal finite power-series evaluations preserve rectangular intertwining. -/
theorem RectIntertwines.aeval_trunc [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (f : ℂ⟦X⟧) (d : ℕ) :
    RectIntertwines P (Polynomial.aeval N (PowerSeries.trunc d f))
      (Polynomial.aeval K (PowerSeries.trunc d f)) := by
  unfold RectIntertwines
  simp only [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Matrix.mul_sum, Matrix.sum_mul, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [Matrix.mul_smul]
  exact congrArg ((PowerSeries.coeff n f) • ·) (hP.pow n)

/-- Finite exponential intertwining forces nilpotent logarithm intertwining. -/
theorem RectIntertwines.of_truncatedExp [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {d : ℕ}
    (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P (truncatedExp d N) (truncatedExp d K)) :
    RectIntertwines P N K := by
  have hU : RectIntertwines P (truncatedExp d N - 1) (truncatedExp d K - 1) := by
    simpa [sub_eq_add_neg] using hP.add_scalar (-1)
  have hlog := hU.aeval_trunc (inverseApprox (PowerSeries.X * expTail) d) d
  simpa only [finiteLog_truncatedExp_sub_one d N hN,
    finiteLog_truncatedExp_sub_one d K hK] using hlog

/-- Powers of a scalar multiple of a matrix separate into scalar and matrix powers. -/
theorem matrix_smul_pow [Fintype ι] [DecidableEq ι]
    (c : ℂ) (N : Matrix ι ι ℂ) : ∀ d : ℕ, (c • N) ^ d = c ^ d • N ^ d
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ, pow_succ, matrix_smul_pow c N d, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      simp [pow_succ]
theorem smul_nilpotent_pow_eq_zero [Fintype ι] [DecidableEq ι]
    (c : ℂ) {N : Matrix ι ι ℂ} {d : ℕ} (hN : N ^ d = 0) :
    (c • N) ^ d = 0 := by
  rw [matrix_smul_pow, hN, smul_zero]

/-- A finite geometric inverse, defined without any matrix inversion operation. -/
def nilpotentGeometricInverse [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | d + 1 => 1 - X * nilpotentGeometricInverse X d

theorem nilpotentGeometricInverse_mul_add_one [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : ∀ d : ℕ,
    nilpotentGeometricInverse X d * (1 + X) = 1 - (-X) ^ d
  | 0 => by simp [nilpotentGeometricInverse]
  | d + 1 => by
      rw [nilpotentGeometricInverse]
      calc
        (1 - X * nilpotentGeometricInverse X d) * (1 + X) =
            1 + X - X * (nilpotentGeometricInverse X d * (1 + X)) := by
          noncomm_ring
        _ = 1 + X - X * (1 - (-X) ^ d) := by
          rw [nilpotentGeometricInverse_mul_add_one X d]
        _ = 1 - (-X) ^ (d + 1) := by
          have hcomm : X * (-X) ^ d = (-X) ^ d * X := by
            induction d with
            | zero => simp
            | succ d ih =>
                rw [pow_succ]
                calc
                  X * ((-X) ^ d * -X) = (X * (-X) ^ d) * -X :=
                    (Matrix.mul_assoc _ _ _).symm
                  _ = ((-X) ^ d * X) * -X := by rw [ih]
                  _ = (-X) ^ d * (X * -X) := Matrix.mul_assoc _ _ _
                  _ = (-X) ^ d * (-X * X) := by congr 1; noncomm_ring
                  _ = ((-X) ^ d * -X) * X := (Matrix.mul_assoc _ _ _).symm
          rw [pow_succ]
          noncomm_ring [hcomm]
/-- A nonzero scalar perturbation of a nilpotent matrix has an explicit left inverse. -/
theorem exists_leftInverse_add_nilpotent [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {d : ℕ} (hX : X ^ d = 0) {c : ℂ} (hc : c ≠ 0) :
    ∃ L : Matrix ι ι ℂ, L * (c • 1 + X) = 1 := by
  let Y : Matrix ι ι ℂ := c⁻¹ • X
  have hY : Y ^ d = 0 := smul_nilpotent_pow_eq_zero c⁻¹ hX
  have hgeom : nilpotentGeometricInverse Y d * (1 + Y) = 1 := by
    rw [nilpotentGeometricInverse_mul_add_one, neg_pow, hY]
    simp
  refine ⟨c⁻¹ • nilpotentGeometricInverse Y d, ?_⟩
  have hfactor : c • 1 + X = c • (1 + Y) := by
    simp [Y, smul_add, smul_smul, hc]
  rw [hfactor, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgeom]
  simp [hc]

/-- A left-invertible square matrix cannot annihilate a rectangular matrix through a power. -/
theorem eq_zero_of_pow_mul_eq_zero_of_leftInverse [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℂ} {P : Matrix ι κ ℂ} {L : Matrix ι ι ℂ}
    (hL : L * Z = 1) : ∀ {d : ℕ}, Z ^ d * P = 0 → P = 0
  | 0, h => by simpa using h
  | d + 1, h => by
      refine eq_zero_of_pow_mul_eq_zero_of_leftInverse (d := d) hL ?_
      calc
        Z ^ d * P = (L * Z) * (Z ^ d * P) := by rw [hL, Matrix.one_mul]
        _ = L * (Z ^ (d + 1) * P) := by rw [pow_succ']; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero]

/-- A rectangular intertwiner of nilpotent parts intertwines their finite exponentials. -/
theorem RectIntertwines.truncatedExp_intertwines [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) :
    RectIntertwines P (truncatedExp d N) (truncatedExp d K) := by
  classical
  unfold RectIntertwines
  change
    P * (∑ k ∈ Finset.range d, ((k.factorial : ℂ)⁻¹) • N ^ k) =
      (∑ k ∈ Finset.range d, ((k.factorial : ℂ)⁻¹) • K ^ k) * P
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (((k.factorial : ℂ)⁻¹) • ·) (hP.pow k)
/-- Nilpotent exponential gauges intertwine at every complex parameter. -/
theorem RectIntertwines.truncatedExp_smul [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c : ℂ) :
    RectIntertwines P (truncatedExp d (c • N)) (truncatedExp d (c • K)) :=
  (hP.smul_both c).truncatedExp_intertwines d

/-- Exact rectangular gauge transport after separating the scalar integer lift. -/
theorem RectIntertwines.gauge_transport [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c sourceScalar targetScalar qLift : ℂ)
    (hscalar : sourceScalar = targetScalar * qLift) :
    P * (sourceScalar • truncatedExp d (c • N)) =
      (targetScalar • truncatedExp d (c • K)) * (qLift • P) := by
  have hExp := hP.truncatedExp_smul d c
  unfold RectIntertwines at hExp
  calc
    P * (sourceScalar • truncatedExp d (c • N)) =
        sourceScalar • (P * truncatedExp d (c • N)) := Matrix.mul_smul _ _ _
    _ = sourceScalar • (truncatedExp d (c • K) * P) := by rw [hExp]
    _ = (targetScalar * qLift) • (truncatedExp d (c • K) * P) := by rw [hscalar]
    _ = (targetScalar • truncatedExp d (c • K)) * (qLift • P) := by
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- The gauge identity acts on actual supplied vectors, not only on formal matrix expressions. -/
theorem RectIntertwines.gauge_transport_mulVec [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (c sourceScalar targetScalar qLift : ℂ)
    (hscalar : sourceScalar = targetScalar * qLift) (v : ι → ℂ) :
    Matrix.mulVec P (Matrix.mulVec (sourceScalar • truncatedExp d (c • N)) v) =
      Matrix.mulVec (targetScalar • truncatedExp d (c • K))
        (Matrix.mulVec (qLift • P) v) := by
  simpa only [← Matrix.mulVec_mulVec] using congrArg (fun M ↦ Matrix.mulVec M v)
    (hP.gauge_transport d c sourceScalar targetScalar qLift hscalar)
/-! ### Finite nilpotent block decompositions -/

/-- Finite nilpotent blocks with arbitrary exponents and one positive common bound. -/
@[ext]
structure NilpotentBlockDecomposition (J : Type*) (ι : J → Type*)
    [Fintype J] [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] where
  /-- The arbitrary complex exponent of each block. -/
  exponent : J → ℂ
  /-- The nilpotent part of each block. -/
  nilpotent : ∀ j, Matrix (ι j) (ι j) ℂ
  /-- A simultaneous nilpotence bound. -/
  nilpotenceBound : ℕ
  /-- The bound is positive, so its truncated exponential contains the constant term. -/
  nilpotenceBound_pos : 0 < nilpotenceBound
  /-- Every nilpotent part vanishes at the explicit bound. -/
  nilpotent_pow_eq_zero : ∀ j, nilpotent j ^ nilpotenceBound = 0

/-- A common explicit bound for a source and target block decomposition. -/
def pairNilpotenceBound {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ) : ℕ :=
  max source.nilpotenceBound target.nilpotenceBound
theorem pairNilpotenceBound_pos {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ) :
    0 < pairNilpotenceBound source target := by
  exact source.nilpotenceBound_pos.trans_le (le_max_left _ _)

theorem source_nilpotent_pow_pairNilpotenceBound {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ) (j : J) :
    source.nilpotent j ^ pairNilpotenceBound source target = 0 := by
  have hbound : source.nilpotenceBound +
      (pairNilpotenceBound source target - source.nilpotenceBound) =
      pairNilpotenceBound source target :=
    Nat.add_sub_of_le (le_max_left _ _)
  rw [← hbound, pow_add, source.nilpotent_pow_eq_zero j, zero_mul]

theorem target_nilpotent_pow_pairNilpotenceBound {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ) (l : L) :
    target.nilpotent l ^ pairNilpotenceBound source target = 0 := by
  have hbound : target.nilpotenceBound +
      (pairNilpotenceBound source target - target.nilpotenceBound) =
      pairNilpotenceBound source target :=
    Nat.add_sub_of_le (le_max_right _ _)
  rw [← hbound, pow_add, target.nilpotent_pow_eq_zero l, zero_mul]
/-- The scalar `2πi` used in cusp monodromy and logarithmic gauges. -/
noncomputable def twoPiI : ℂ := (2 * Real.pi : ℂ) * Complex.I

theorem twoPiI_ne_zero : twoPiI ≠ 0 := by
  simp [twoPiI, Real.pi_ne_zero, Complex.I_ne_zero]

/-- Scalar monodromy eigenvalues agree exactly for integrally differing exponents. -/
theorem exp_twoPiI_mul_eq_iff {r s : ℂ} :
    Complex.exp (twoPiI * r) = Complex.exp (twoPiI * s) ↔
      ∃ m : ℤ, r - s = (m : ℂ) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have hm' : twoPiI * r = twoPiI * (s + (m : ℂ)) := by
      unfold twoPiI at hm ⊢
      linear_combination hm
    have hrs : r = s + (m : ℂ) := by
      exact mul_left_cancel₀ twoPiI_ne_zero hm'
    exact ⟨m, by linear_combination hrs⟩
  · rintro ⟨m, hm⟩
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨m, ?_⟩
    have hrs : r = s + (m : ℂ) := by linear_combination hm
    rw [hrs]
    simp [twoPiI]
    ring
/-- Canonical coefficient lift; its fallback value is used only on proved-zero blocks. -/
noncomputable def exponentLift (r s : ℂ) : ℤ :=
  if h : Complex.exp (twoPiI * r) = Complex.exp (twoPiI * s) then
    Classical.choose (exp_twoPiI_mul_eq_iff.mp h)
  else 0

theorem exponent_sub_eq_exponentLift {r s : ℂ}
    (h : Complex.exp (twoPiI * r) = Complex.exp (twoPiI * s)) :
    r - s = (exponentLift r s : ℂ) := by
  rw [exponentLift, dite_eq_left h]
  exact Classical.choose_spec (exp_twoPiI_mul_eq_iff.mp h)

/-- The cusp parameter `q_w(τ) = exp(2πi τ / w)`. -/
noncomputable def cuspQ (w : ℝ) (τ : ℂ) : ℂ :=
  Complex.exp (twoPiI * τ / (w : ℂ))
theorem continuous_cuspQ (w : ℝ) : Continuous (cuspQ w) := by
  unfold cuspQ; fun_prop
/-- A cusp width together with the positivity required by the analytic expansion layer. -/
abbrev PositiveCuspWidth := {w : ℝ // 0 < w}

@[simp]
theorem cuspQ_ne_zero (w : ℝ) (τ : ℂ) : cuspQ w τ ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- An integral exponent difference produces the corresponding integral cusp power. -/
theorem exp_scalar_eq_mul_cuspQ_zpow {r s : ℂ} {m : ℤ}
    (hm : r - s = (m : ℂ)) (w : ℝ) (τ : ℂ) :
    Complex.exp (twoPiI * r * τ / (w : ℂ)) =
      Complex.exp (twoPiI * s * τ / (w : ℂ)) * cuspQ w τ ^ m := by
  have hrs : r = s + (m : ℂ) := by linear_combination hm
  rw [hrs]
  have hexponent :
      twoPiI * (s + (m : ℂ)) * τ / (w : ℂ) =
        twoPiI * s * τ / (w : ℂ) + (m : ℂ) * (twoPiI * τ / (w : ℂ)) := by
    ring
  rw [hexponent, Complex.exp_add, Complex.exp_intCast_mul]
  rfl
/-- The rectangular gauge identity at `τ / w` and integer lift `q_w(τ) ^ m`. -/
theorem RectIntertwines.gauge_transport_cusp [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    (hP : RectIntertwines P N K) (d : ℕ) (w : ℝ) (τ sourceScalar targetScalar : ℂ)
    (m : ℤ) (hscalar : sourceScalar = targetScalar * cuspQ w τ ^ m) :
    P * (sourceScalar • truncatedExp d ((twoPiI * (τ / (w : ℂ))) • N)) =
      (targetScalar • truncatedExp d ((twoPiI * (τ / (w : ℂ))) • K)) *
        ((cuspQ w τ ^ m) • P) :=
  hP.gauge_transport d (twoPiI * (τ / (w : ℂ))) sourceScalar targetScalar
    (cuspQ w τ ^ m) hscalar

/-- The finite monodromy exponential of one logarithmic block. -/
noncomputable def nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.exp (twoPiI * r) • truncatedExp d (twoPiI • N)

/-- The native exponential of a logarithmic block is its finite nilpotent exponential. -/
theorem normedSpace_exp_block_eq_nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) (hN : N ^ d = 0) :
    NormedSpace.exp (twoPiI • (r • (1 : Matrix ι ι ℂ) + N)) =
      nilpotentBlockMonodromy d r N := by
  have hpow (n : ℕ) (hn : d ≤ n) : (twoPiI • N) ^ n = 0 := by
    have hd : (twoPiI • N) ^ d = 0 := by rw [smul_pow, hN, smul_zero]
    rw [← Nat.sub_add_cancel hn, pow_add, hd, mul_zero]
  have hnilpotent : NormedSpace.exp (twoPiI • N) = truncatedExp d (twoPiI • N) := by
    rw [NormedSpace.exp_eq_tsum ℂ, truncatedExp]
    change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (twoPiI • N) ^ n) = _
    rw [tsum_eq_sum (s := Finset.range d)]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [hpow n hn]
  have hscalar :
      NormedSpace.exp ((twoPiI * r) • (1 : Matrix ι ι ℂ)) =
        Complex.exp (twoPiI * r) • (1 : Matrix ι ι ℂ) := by
    rw [show (twoPiI * r) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal (fun _ ↦ twoPiI * r) by
        ext x y
        by_cases hxy : x = y <;> simp [hxy]]
    rw [Matrix.exp_diagonal]
    ext x y
    by_cases hxy : x = y <;>
      simp [hxy, ← Complex.exp_eq_exp_ℂ]
  have hsplit :
      twoPiI • (r • (1 : Matrix ι ι ℂ) + N) =
        (twoPiI * r) • (1 : Matrix ι ι ℂ) + twoPiI • N := by
    simp [smul_add, smul_smul]
  have hcomm : Commute ((twoPiI * r) • (1 : Matrix ι ι ℂ)) (twoPiI • N) :=
    (Commute.one_left (twoPiI • N)).smul_left (twoPiI * r)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm,
    hscalar, hnilpotent, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- Native matrix-exponential monodromy intertwining implies the finite block relation. -/
theorem RectIntertwines.of_normedSpace_exp_blocks [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P
      (NormedSpace.exp (twoPiI • (r • (1 : Matrix ι ι ℂ) + N)))
      (NormedSpace.exp (twoPiI • (s • (1 : Matrix κ κ ℂ) + K)))) :
    RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K) := by
  rw [normedSpace_exp_block_eq_nilpotentBlockMonodromy d r N hN,
    normedSpace_exp_block_eq_nilpotentBlockMonodromy d s K hK] at hP
  exact hP

/-- A nonzero scalar can be cancelled from two matrices of the same rectangular shape. -/
theorem matrix_smul_left_cancel {c : ℂ} (hc : c ≠ 0) {A B : Matrix κ ι ℂ}
    (h : c • A = c • B) : A = B := by
  have h' := congrArg (fun M : Matrix κ ι ℂ ↦ c⁻¹ • M) h
  simpa [smul_smul, hc] using h'
/-- Equal scalar eigenvalues force compatibility of the nilpotent logarithms. -/
theorem RectIntertwines.of_nilpotentBlockMonodromy [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hscalar : Complex.exp (twoPiI * r) = Complex.exp (twoPiI * s))
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) :
    RectIntertwines P N K := by
  have hExp : RectIntertwines P (truncatedExp d (twoPiI • N))
      (truncatedExp d (twoPiI • K)) := by
    unfold RectIntertwines at hP ⊢
    simp only [nilpotentBlockMonodromy] at hP
    rw [Matrix.mul_smul, Matrix.smul_mul, hscalar] at hP
    exact matrix_smul_left_cancel (Complex.exp_ne_zero _) hP
  have hScaled := hExp.of_truncatedExp
    (smul_nilpotent_pow_eq_zero twoPiI hN)
    (smul_nilpotent_pow_eq_zero twoPiI hK)
  unfold RectIntertwines at hScaled ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul] at hScaled
  exact matrix_smul_left_cancel twoPiI_ne_zero hScaled

/-- Unequal scalar eigenvalues force a block to vanish, without diagonalizability. -/
theorem RectIntertwines.eq_zero_of_nilpotentBlockMonodromy_scalar_ne
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hscalar : Complex.exp (twoPiI * r) ≠ Complex.exp (twoPiI * s))
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) :
    P = 0 := by
  let a := Complex.exp (twoPiI * r)
  let b := Complex.exp (twoPiI * s)
  let U := truncatedExp d (twoPiI • N)
  let V := truncatedExp d (twoPiI • K)
  have hUN : (U - 1) ^ d = 0 := truncatedExp_sub_one_pow_eq_zero d _
    (smul_nilpotent_pow_eq_zero twoPiI hN)
  have hVN : (V - 1) ^ d = 0 := truncatedExp_sub_one_pow_eq_zero d _
    (smul_nilpotent_pow_eq_zero twoPiI hK)
  have hsource : (a • U + (-a) • 1) ^ d = 0 := by
    rw [show a • U + (-a) • 1 = a • (U - 1) by
      simp [sub_eq_add_neg]]
    exact smul_nilpotent_pow_eq_zero a hUN
  have hshift : RectIntertwines P (a • U + (-a) • 1) (b • V + (-a) • 1) := by
    simpa [a, b, U, V, nilpotentBlockMonodromy] using hP.add_scalar (-a)
  have hpow := hshift.pow d
  unfold RectIntertwines at hpow
  rw [hsource, Matrix.mul_zero] at hpow
  have hkill : (b • V + (-a) • 1) ^ d * P = 0 := hpow.symm
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (by simpa [a, b] using hscalar.symm)
  have hX : (b • (V - 1)) ^ d = 0 := smul_nilpotent_pow_eq_zero b hVN
  obtain ⟨L, hL⟩ := exists_leftInverse_add_nilpotent hX hc
  have htarget : b • V + (-a) • 1 = (b - a) • 1 + b • (V - 1) := by
    ext x y
    simp [Matrix.smul_apply]
    ring
  rw [htarget] at hkill
  exact eq_zero_of_pow_mul_eq_zero_of_leftInverse hL hkill

/-- A block vanishes or has an integral lift and intertwines nilpotent logarithms. -/
theorem RectIntertwines.classify_nilpotentBlockMonodromy
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) :
    P = 0 ∨ ∃ m : ℤ, r - s = (m : ℂ) ∧ RectIntertwines P N K := by
  by_cases hscalar : Complex.exp (twoPiI * r) = Complex.exp (twoPiI * s)
  · right
    obtain ⟨m, hm⟩ := exp_twoPiI_mul_eq_iff.mp hscalar
    exact ⟨m, hm, hP.of_nilpotentBlockMonodromy hN hK hscalar⟩
  · exact Or.inl (hP.eq_zero_of_nilpotentBlockMonodromy_scalar_ne hN hK hscalar)
/-- The classified block gives the exact logarithmic gauge identity at every cusp parameter. -/
theorem RectIntertwines.classify_gauge_transport_cusp
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) (w : ℝ) (τ : ℂ) :
    P = 0 ∨ ∃ m : ℤ, r - s = (m : ℂ) ∧
      P * (Complex.exp (twoPiI * r * τ / (w : ℂ)) •
          truncatedExp d ((twoPiI * (τ / (w : ℂ))) • N)) =
        (Complex.exp (twoPiI * s * τ / (w : ℂ)) •
          truncatedExp d ((twoPiI * (τ / (w : ℂ))) • K)) *
            ((cuspQ w τ ^ m) • P) := by
  rcases hP.classify_nilpotentBlockMonodromy hN hK with hzero | ⟨m, hm, hnil⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨m, hm, hnil.gauge_transport_cusp d w τ _ _ m
      (exp_scalar_eq_mul_cuspQ_zpow hm w τ)⟩

/-- Positive-width form of the classified cusp-gauge transport theorem. -/
theorem RectIntertwines.classify_gauge_transport_positiveCuspWidth
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix κ ι ℂ} {N : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
    {r s : ℂ} {d : ℕ} (hN : N ^ d = 0) (hK : K ^ d = 0)
    (hP : RectIntertwines P (nilpotentBlockMonodromy d r N)
      (nilpotentBlockMonodromy d s K)) (w : PositiveCuspWidth) (τ : ℂ) :
    P = 0 ∨ ∃ m : ℤ, r - s = (m : ℂ) ∧
      P * (Complex.exp (twoPiI * r * τ / (w : ℝ)) •
          truncatedExp d ((twoPiI * (τ / (w : ℝ))) • N)) =
        (Complex.exp (twoPiI * s * τ / (w : ℝ)) •
          truncatedExp d ((twoPiI * (τ / (w : ℝ))) • K)) *
            ((cuspQ w τ ^ m) • P) :=
  hP.classify_gauge_transport_cusp hN hK w τ

/-- The finite logarithmic gauge occurring in an actual block expansion. -/
noncomputable def blockGauge [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (τ : ℂ) : Matrix ι ι ℂ :=
  Complex.exp (twoPiI * r * τ / (w : ℂ)) •
    truncatedExp d ((twoPiI * (τ / (w : ℂ))) • N)
theorem continuous_blockGauge_apply [Fintype ι] [DecidableEq ι]
    (d : ℕ) (r : ℂ) (N : Matrix ι ι ℂ) (w : ℝ) (x y : ι) :
    Continuous (fun τ ↦ blockGauge d r N w τ x y) := by
  unfold blockGauge truncatedExp; fun_prop

/-- Every block of `P` intertwines monodromies truncated at the common bound `d`. -/
def BlockMonodromyIntertwinesAt (d : ℕ) {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) : Prop :=
  ∀ l j, RectIntertwines (P l j)
    (nilpotentBlockMonodromy d (source.exponent j) (source.nilpotent j))
    (nilpotentBlockMonodromy d (target.exponent l) (target.nilpotent l))
/-- Pairwise block-monodromy intertwining at the canonical common source-target bound. -/
def BlockMonodromyIntertwines {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) : Prop :=
  BlockMonodromyIntertwinesAt (pairNilpotenceBound source target) source target P

/-- The original blockwise input, stated with the native matrix exponential. -/
@[expose] public def NativeBlockMonodromyIntertwines {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) : Prop :=
  ∀ l j, RectIntertwines (P l j)
    (NormedSpace.exp (twoPiI •
      (source.exponent j • (1 : Matrix (ι j) (ι j) ℂ) + source.nilpotent j)))
    (NormedSpace.exp (twoPiI •
      (target.exponent l • (1 : Matrix (κ l) (κ l) ℂ) + target.nilpotent l)))

/-- Convert the original native exponential equation to the finite block representation. -/
theorem NativeBlockMonodromyIntertwines.toBlockMonodromyIntertwines
    {J L : Type*} [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : NativeBlockMonodromyIntertwines source target P) :
    BlockMonodromyIntertwines source target P := by
  intro l j
  exact (hP l j).of_normedSpace_exp_blocks
    (source_nilpotent_pow_pairNilpotenceBound source target j)
    (target_nilpotent_pow_pairNilpotenceBound source target l)

/-- Recover nilpotent compatibility for one block whose scalar eigenvalues agree. -/
theorem BlockMonodromyIntertwines.nilpotent_of_scalar_eq {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    {l : L} {j : J}
    (hscalar : Complex.exp (twoPiI * source.exponent j) =
      Complex.exp (twoPiI * target.exponent l)) :
    RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  exact (hP l j).of_nilpotentBlockMonodromy
    (source_nilpotent_pow_pairNilpotenceBound source target j)
    (target_nilpotent_pow_pairNilpotenceBound source target l) hscalar

/-- Recover nilpotent compatibility when every source-target scalar eigenvalue agrees. -/
theorem BlockMonodromyIntertwines.nilpotent_of_all_scalar_eq {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (hscalar : ∀ l j, Complex.exp (twoPiI * source.exponent j) =
      Complex.exp (twoPiI * target.exponent l)) :
    ∀ l j, RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  intro l j
  exact (hP l j).of_nilpotentBlockMonodromy
    (source_nilpotent_pow_pairNilpotenceBound source target j)
    (target_nilpotent_pow_pairNilpotenceBound source target l) (hscalar l j)

/-- Every block crossing unequal scalar monodromy eigenvalues is zero. -/
theorem BlockMonodromyIntertwines.block_eq_zero_of_scalar_ne {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P) {l : L} {j : J}
    (hscalar : Complex.exp (twoPiI * source.exponent j) ≠
      Complex.exp (twoPiI * target.exponent l)) :
    P l j = 0 :=
  (hP l j).eq_zero_of_nilpotentBlockMonodromy_scalar_ne
    (source_nilpotent_pow_pairNilpotenceBound source target j)
    (target_nilpotent_pow_pairNilpotenceBound source target l) hscalar
/-- Classify every block in a finite source-target monodromy intertwiner. -/
theorem BlockMonodromyIntertwines.classify_blocks {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P) :
    ∀ l j, P l j = 0 ∨
      ∃ m : ℤ, source.exponent j - target.exponent l = (m : ℂ) ∧
        RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  intro l j
  exact (hP l j).classify_nilpotentBlockMonodromy
    (source_nilpotent_pow_pairNilpotenceBound source target j)
    (target_nilpotent_pow_pairNilpotenceBound source target l)

/-- Classification using the canonical lift selected for downstream coefficient transport. -/
theorem BlockMonodromyIntertwines.classify_blocks_exponentLift {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P) :
    ∀ l j, P l j = 0 ∨
      source.exponent j - target.exponent l =
          (exponentLift (source.exponent j) (target.exponent l) : ℂ) ∧
        RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  intro l j
  by_cases hscalar : Complex.exp (twoPiI * source.exponent j) =
      Complex.exp (twoPiI * target.exponent l)
  · exact Or.inr ⟨exponent_sub_eq_exponentLift hscalar,
      (hP l j).of_nilpotentBlockMonodromy
        (source_nilpotent_pow_pairNilpotenceBound source target j)
        (target_nilpotent_pow_pairNilpotenceBound source target l) hscalar⟩
  · exact Or.inl
      (BlockMonodromyIntertwines.block_eq_zero_of_scalar_ne source target P hP hscalar)

/-- Every block satisfies the gauge identity for the canonical exponent lift,
including zero blocks. -/
theorem BlockMonodromyIntertwines.canonical_gauge_transport {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (w : ℝ) (τ : ℂ) (l : L) (j : J) :
    P l j *
        blockGauge (pairNilpotenceBound source target)
        (source.exponent j) (source.nilpotent j) w τ =
      blockGauge (pairNilpotenceBound source target)
          (target.exponent l) (target.nilpotent l) w τ *
        ((cuspQ w τ ^ exponentLift (source.exponent j) (target.exponent l)) • P l j) := by
  rcases hP.classify_blocks_exponentLift source target P l j with hzero | ⟨hm, hnil⟩
  · simp [hzero]
  · exact hnil.gauge_transport_cusp (pairNilpotenceBound source target) w τ _ _ _
      (exp_scalar_eq_mul_cuspQ_zpow hm w τ)

/-- Compose two finite rectangular block matrices, summing over the intermediate blocks. -/
def composeBlockMaps {J L U : Type*} [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ l, Fintype (κ l)]
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) : ∀ u j, Matrix (μ u) (ι j) ℂ :=
  fun u j ↦ ∑ l, R u l * P l j

/-- Block intertwiners at one explicit finite bound compose, mixing repeated intermediate
blocks by a finite sum.  This conclusion remains bound-specific. -/
theorem BlockMonodromyIntertwinesAt.comp {J L U : Type*}
    [Fintype J] [Fintype L] [Fintype U]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
    (d : ℕ) (source : NilpotentBlockDecomposition J ι)
    (middle : NilpotentBlockDecomposition L κ)
    (target : NilpotentBlockDecomposition U μ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ)
    (hP : BlockMonodromyIntertwinesAt d source middle P)
    (hR : BlockMonodromyIntertwinesAt d middle target R) :
    BlockMonodromyIntertwinesAt d source target (composeBlockMaps R P) := by
  intro u j
  unfold composeBlockMaps
  apply RectIntertwines.finset_sum Finset.univ
  intro l _hl
  exact (hP l j).mul (hR u l)

/-- Native block-monodromy intertwiners compose without depending on a chosen truncation bound. -/
theorem NativeBlockMonodromyIntertwines.comp {J L U : Type*}
    [Fintype J] [Fintype L] [Fintype U] {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
    (source : NilpotentBlockDecomposition J ι) (middle : NilpotentBlockDecomposition L κ)
    (target : NilpotentBlockDecomposition U μ) (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ)
    (hP : NativeBlockMonodromyIntertwines source middle P)
    (hR : NativeBlockMonodromyIntertwines middle target R) :
    NativeBlockMonodromyIntertwines source target (composeBlockMaps R P) := by
  intro u j
  unfold composeBlockMaps
  apply RectIntertwines.finset_sum Finset.univ
  intro l _hl
  exact (hP l j).mul (hR u l)

/-- A zero block, or nilpotent compatibility at a matching scalar eigenvalue, implies
block-monodromy intertwining.  The alternative is imposed separately on each source-target pair. -/
theorem BlockMonodromyIntertwines.of_nilpotent {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : ∀ l j, P l j = 0 ∨
      (Complex.exp (twoPiI * source.exponent j) =
          Complex.exp (twoPiI * target.exponent l) ∧
        RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l))) :
    BlockMonodromyIntertwines source target P := by
  intro l j
  rcases hP l j with hzero | ⟨hscalar, hnil⟩
  · simp [hzero]
  · have hExp := hnil.truncatedExp_smul (pairNilpotenceBound source target) twoPiI
    have hScaled := hExp.smul_both (Complex.exp (twoPiI * source.exponent j))
    simpa [nilpotentBlockMonodromy, hscalar] using hScaled

/-- Nilpotent compatibility and matching scalar eigenvalues for every block imply
block-monodromy intertwining. -/
theorem BlockMonodromyIntertwines.of_nilpotent_all_scalar_eq {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : ∀ l j, RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l))
    (hscalar : ∀ l j, Complex.exp (twoPiI * source.exponent j) =
      Complex.exp (twoPiI * target.exponent l)) :
    BlockMonodromyIntertwines source target P := by
  intro l j
  have hExp := (hP l j).truncatedExp_smul (pairNilpotenceBound source target) twoPiI
  have hScaled := hExp.smul_both (Complex.exp (twoPiI * source.exponent j))
  simpa [nilpotentBlockMonodromy, hscalar l j] using hScaled

/-- A finite Laurent coefficient family with an explicit lower cutoff. -/
@[ext]
structure LowerTruncatedCoefficients (ι : Type*) where
  /-- The first possibly nonzero Laurent index. -/
  cutoff : ℤ
  /-- The coefficient vectors. -/
  coeff : ℤ → ι → ℂ
  /-- Coefficients below the cutoff vanish. -/
  coeff_eq_zero_of_lt : ∀ n, n < cutoff → coeff n = 0
/-- Shift a lower-truncated coefficient family by an integral exponent lift. -/
def LowerTruncatedCoefficients.shift (m : ℤ) (a : LowerTruncatedCoefficients ι) :
    LowerTruncatedCoefficients ι where
  cutoff := a.cutoff + m
  coeff n := a.coeff (n - m)
  coeff_eq_zero_of_lt n hn := a.coeff_eq_zero_of_lt (n - m) (by omega)

@[simp]
theorem LowerTruncatedCoefficients.shift_coeff (m n : ℤ)
    (a : LowerTruncatedCoefficients ι) :
    (a.shift m).coeff n = a.coeff (n - m) := by
  simp [shift]

/-- Successive integer lifts compose by addition. -/
theorem LowerTruncatedCoefficients.shift_shift (m n : ℤ)
    (a : LowerTruncatedCoefficients ι) :
    (a.shift m).shift n = a.shift (m + n) := by
  apply LowerTruncatedCoefficients.ext
  · simp [shift]
    omega
  · funext z
    simp [shift]
    congr 1
    omega
/-! ### Finite block transport -/

/-- The contribution of one rectangular block to a transported Laurent coefficient. -/
@[expose] public def blockCoefficientContribution [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m n : ℤ) : κ → ℂ :=
  fun x ↦ ∑ y, P x y * a.coeff (n - m) y

@[simp]
theorem blockCoefficientContribution_zero [Fintype ι]
    (a : LowerTruncatedCoefficients ι) (m n : ℤ) :
    blockCoefficientContribution (0 : Matrix κ ι ℂ) a m n = 0 := by classical
  funext x
  simp [blockCoefficientContribution]
theorem blockCoefficientContribution_add [Fintype ι]
    (P Q : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m n : ℤ) :
    blockCoefficientContribution (P + Q) a m n =
      blockCoefficientContribution P a m n + blockCoefficientContribution Q a m n := by classical
  funext x
  simp [blockCoefficientContribution, add_mul, Finset.sum_add_distrib]

theorem blockCoefficientContribution_smul [Fintype ι]
    (c : ℂ) (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m n : ℤ) :
    blockCoefficientContribution (c • P) a m n =
      c • blockCoefficientContribution P a m n := by classical
  funext x
  simp [blockCoefficientContribution, Finset.mul_sum, mul_assoc]

/-- Composing rectangular blocks adds their integer exponent lifts. -/
theorem blockCoefficientContribution_mul [Fintype ι]
    [Fintype κ]
    (R : Matrix μ κ ℂ) (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι)
    (m k n : ℤ) :
    blockCoefficientContribution (R * P) a (m + k) n =
      fun x ↦ ∑ y, R x y * blockCoefficientContribution P a m (n - k) y := by classical
  funext x
  simp only [blockCoefficientContribution, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _hy
  apply Finset.sum_congr rfl
  intro z _hz
  have hindex : n - (m + k) = n - k - m := by omega
  rw [hindex]
  ring
/-- A block with an empty source dimension has no coefficient contribution. -/
theorem blockCoefficientContribution_isEmpty [Fintype ι] [IsEmpty ι]
    (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m n : ℤ) :
    blockCoefficientContribution P a m n = 0 := by classical
  funext x
  simp [blockCoefficientContribution]

/-- Reindex an actual Laurent sum by an arbitrary integer exponent lift. -/
theorem LowerTruncatedCoefficients.hasSum_shift (a : LowerTruncatedCoefficients ι)
    (m : ℤ) {q : ℂ} (hq : q ≠ 0) (y : ι) {f : ℂ}
    (hsum : HasSum (fun n : ℤ ↦ a.coeff n y * q ^ n) f) :
    HasSum (fun n : ℤ ↦ a.coeff (n - m) y * q ^ n) (q ^ m * f) := by
  have hsource : HasSum (fun n : ℤ ↦ a.coeff n y * q ^ (n + m)) (q ^ m * f) := by
    convert hsum.mul_left (q ^ m) using 1
    funext n
    rw [zpow_add₀ hq]
    ring
  have hinj : Function.Injective (fun n : ℤ ↦ n + m) := by
    intro x y hxy
    exact add_right_cancel hxy
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
  · exfalso
    apply hn
    exact ⟨n - m, by ring⟩
  · have hfun :
        (fun n : ℤ ↦ a.coeff (n - m) y * q ^ n) ∘ (fun n ↦ n + m) =
          fun n ↦ a.coeff n y * q ^ (n + m) := by
      funext n
      simp only [Function.comp_apply]
      rw [show n + m - m = n by ring]
    rw [hfun]
    exact hsource

/-- A rectangular block preserves coordinatewise convergence of shifted Laurent series. -/
theorem blockCoefficientContribution_hasSum [Fintype ι]
    (P : Matrix κ ι ℂ) (a : LowerTruncatedCoefficients ι) (m : ℤ)
    (qpow : ℤ → ℂ) (f : ι → ℂ)
    (hsum : ∀ y, HasSum (fun n : ℤ ↦ a.coeff (n - m) y * qpow n) (f y)) (x : κ) :
    HasSum (fun n : ℤ ↦ blockCoefficientContribution P a m n x * qpow n)
      (∑ y, P x y * f y) := by
  classical
  have hfinite : ∀ s : Finset ι,
      HasSum (fun n : ℤ ↦ ∑ y ∈ s, P x y * (a.coeff (n - m) y * qpow n))
        (∑ y ∈ s, P x y * f y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
        simpa [Finset.sum_insert, hy] using ((hsum y).mul_left (P x y)).add ih
  simpa [blockCoefficientContribution, Finset.sum_mul, mul_assoc] using hfinite Finset.univ
/-- Transport dependent lower-truncated blocks with a cutoff valid for an empty source. -/
@[expose] public def transportBlockCoefficients {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L) :
    LowerTruncatedCoefficients (κ l) where
  cutoff := -(∑ j, |(a j).cutoff + m l j|)
  coeff n := ∑ j, blockCoefficientContribution (P l j) (a j) (m l j) n
  coeff_eq_zero_of_lt n hn := by
    funext x
    simp only [Finset.sum_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _hj
    have habs : |(a j).cutoff + m l j| ≤ ∑ k, |(a k).cutoff + m l k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg ((a k).cutoff + m l k))
        (Finset.mem_univ j)
    have hcut : -(∑ k, |(a k).cutoff + m l k|) ≤ (a j).cutoff + m l j :=
      (neg_le_neg habs).trans (neg_abs_le ((a j).cutoff + m l j))
    have hindex : n - m l j < (a j).cutoff := by omega
    simp [blockCoefficientContribution, (a j).coeff_eq_zero_of_lt _ hindex]

/-- Coefficient transport using canonical integer lifts.  Its interpretation as an actual
transported expansion is certified by the monodromy-compatibility hypotheses of the theorems
below; on incompatible scalar blocks those hypotheses force the block map to vanish. -/
@[expose] public noncomputable def classifiedTransportBlockCoefficients {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L) :
    LowerTruncatedCoefficients (κ l) :=
  transportBlockCoefficients P
    (fun l j ↦ exponentLift (source.exponent j) (target.exponent l)) a l

@[simp]
theorem classifiedTransportBlockCoefficients_coeff {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L) (n : ℤ) :
    (classifiedTransportBlockCoefficients source target P a l).coeff n =
      ∑ j, blockCoefficientContribution (P l j) (a j)
        (exponentLift (source.exponent j) (target.exponent l)) n := by
  rfl
/-- Unequal scalar eigenvalues make the transported coefficient summand zero. -/
theorem classified_blockCoefficientContribution_eq_zero {J L : Type*}
    [Fintype J] [Fintype L] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) {l : L} {j : J}
    (hscalar : Complex.exp (twoPiI * source.exponent j) ≠
      Complex.exp (twoPiI * target.exponent l)) (n : ℤ) :
    blockCoefficientContribution (P l j) (a j)
      (exponentLift (source.exponent j) (target.exponent l)) n = 0 := by
  rw [BlockMonodromyIntertwines.block_eq_zero_of_scalar_ne source target P hP hscalar]
  exact blockCoefficientContribution_zero (a j) _ n

@[simp]
theorem transportBlockCoefficients_coeff {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L) (n : ℤ) :
    (transportBlockCoefficients P m a l).coeff n =
      ∑ j, blockCoefficientContribution (P l j) (a j) (m l j) n := by
  rfl

/-- Acting again composes rectangular matrices and adds the path lift. -/
theorem blockCoefficientContribution_transportBlockCoefficients
    {J L μ : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)] [∀ l, Fintype (κ l)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L)
    (R : Matrix μ (κ l) ℂ) (k n : ℤ) :
    blockCoefficientContribution R (transportBlockCoefficients P m a l) k n =
      fun x ↦ ∑ j, blockCoefficientContribution (R * P l j) (a j) (m l j + k) n x := by classical
  funext x
  calc
    blockCoefficientContribution R (transportBlockCoefficients P m a l) k n x =
        ∑ y, ∑ j, R x y *
          blockCoefficientContribution (P l j) (a j) (m l j) (n - k) y := by
      simp only [blockCoefficientContribution, transportBlockCoefficients,
        Finset.sum_apply, Finset.mul_sum]
    _ = ∑ j, ∑ y, R x y *
        blockCoefficientContribution (P l j) (a j) (m l j) (n - k) y :=
      by rw [Finset.sum_comm]
    _ = ∑ j, blockCoefficientContribution (R * P l j) (a j) (m l j + k) n x := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact congrFun (blockCoefficientContribution_mul R (P l j) (a j) (m l j) k n) x |>.symm
/-- Two transports give the double sum over composed, path-dependent lifts. -/
theorem transportBlockCoefficients_comp_coeff {J L U : Type*}
    [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*} {μ : U → Type*}
    [∀ j, Fintype (ι j)] [∀ l, Fintype (κ l)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (R : ∀ u l, Matrix (μ u) (κ l) ℂ) (k : U → L → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (u : U) (n : ℤ) :
    (transportBlockCoefficients R k (fun l ↦ transportBlockCoefficients P m a l) u).coeff n =
      fun x ↦ ∑ l, ∑ j,
        blockCoefficientContribution (R u l * P l j) (a j) (m l j + k u l) n x := by classical
  funext x
  simp only [transportBlockCoefficients_coeff, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _hl
  exact congrFun
    (blockCoefficientContribution_transportBlockCoefficients P m a l (R u l) (k u l) n) x

/-- An empty source block decomposition transports to the zero coefficient family. -/
theorem transportBlockCoefficients_coeff_isEmpty {J L : Type*} [Fintype J]
    [IsEmpty J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (l : L) (n : ℤ) :
    (transportBlockCoefficients P m a l).coeff n = 0 := by classical
  simp only [transportBlockCoefficients_coeff, Finset.univ_eq_empty, Finset.sum_empty]

/-- Finite block transport preserves the actual sums of supplied shifted Laurent series. -/
theorem transportBlockCoefficients_hasSum {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*} [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) (qpow : ℤ → ℂ)
    (f : ∀ j, ι j → ℂ) (l : L)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff (n - m l j) y * qpow n) (f j y))
    (x : κ l) :
    HasSum (fun n : ℤ ↦ (transportBlockCoefficients P m a l).coeff n x * qpow n)
      (∑ j, ∑ y, P l j x y * f j y) := by
  classical
  have hblock (j : J) :
      HasSum (fun n : ℤ ↦ blockCoefficientContribution (P l j) (a j) (m l j) n x * qpow n)
        (∑ y, P l j x y * f j y) :=
    blockCoefficientContribution_hasSum (P l j) (a j) (m l j) qpow (f j) (hsum j) x
  have hfinite : ∀ s : Finset J,
      HasSum
        (fun n : ℤ ↦ ∑ j ∈ s,
          blockCoefficientContribution (P l j) (a j) (m l j) n x * qpow n)
        (∑ j ∈ s, ∑ y, P l j x y * f j y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        simpa [Finset.sum_insert, hj] using (hblock j).add ih
  simpa [transportBlockCoefficients, Finset.sum_mul] using hfinite Finset.univ
/-- Actual finite-block Laurent sums after deriving every integer lift. -/
theorem transportBlockCoefficients_hasSum_zpow {J L : Type*}
    [Fintype J] {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)]
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ) (m : L → J → ℤ)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) {q : ℂ} (hq : q ≠ 0)
    (f : ∀ j, ι j → ℂ) (l : L)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff n y * q ^ n) (f j y))
    (x : κ l) :
    HasSum (fun n : ℤ ↦ (transportBlockCoefficients P m a l).coeff n x * q ^ n)
      (∑ j, ∑ y, P l j x y * (q ^ (m l j) * f j y)) := by
  apply transportBlockCoefficients_hasSum P m a (fun n ↦ q ^ n)
    (fun j y ↦ q ^ (m l j) * f j y) l
  intro j y
  exact (a j).hasSum_shift (m l j) hq y (hsum j y)

/-- Actual function preservation together with classification of every contributing block. -/
theorem classifiedTransportBlockCoefficients_hasSum_zpow {J L : Type*}
    [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j)) {q : ℂ} (hq : q ≠ 0)
    (f : ∀ j, ι j → ℂ) (l : L)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff n y * q ^ n) (f j y))
    (x : κ l) :
    HasSum
        (fun n : ℤ ↦
          (classifiedTransportBlockCoefficients source target P a l).coeff n x * q ^ n)
        (∑ j, ∑ y, P l j x y *
          (q ^ exponentLift (source.exponent j) (target.exponent l) * f j y)) ∧
      ∀ j, P l j = 0 ∨
        source.exponent j - target.exponent l =
            (exponentLift (source.exponent j) (target.exponent l) : ℂ) ∧
          RectIntertwines (P l j) (source.nilpotent j) (target.nilpotent l) := by
  constructor
  · exact transportBlockCoefficients_hasSum_zpow P
      (fun l j ↦ exponentLift (source.exponent j) (target.exponent l)) a hq f l hsum x
  · exact fun j ↦
      BlockMonodromyIntertwines.classify_blocks_exponentLift source target P hP l j

end TauCeti.NilpotentIntertwinerTransport
