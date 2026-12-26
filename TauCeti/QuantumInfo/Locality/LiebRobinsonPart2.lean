/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.QuantumInfo.Locality.LiebRobinsonPart1

/-! # Lieb-Robinson Light Cone (Part 2/2)

Formalizes norm-continuous unitary Heisenberg evolution and Lieb-Robinson commutator light-cone
bounds for quantum operator algebras.

## Implementation Notes

Lattice papers differentiate infinite-volume exponentials formally, whereas heisenbergEvo works
over bounded operators on complete Hilbert spaces.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
namespace PhysProof.QuantumInfo.LiebRobinson
section LocalInteractions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- Establishes `ratLiebRobinsonEnvelope_sound`. -/
theorem ratLiebRobinsonEnvelope_sound (LH : LocalHamiltonian H V ι)
    (X Y : Finset V) (A B : H →L[ℂ] H)
    (aMax bMax Jq tq boundQ : ℚ) (n : ℕ)
    (hJ : 0 ≤ Jq) (hA : ‖A‖ ≤ (aMax : ℝ)) (hB : ‖B‖ ≤ (bMax : ℝ))
    (hSuppA : LH.IsSupportedOn A X)
    (hAB : Disjoint X Y → commOp A B = 0)
    (hTermB : ∀ i : ι, Disjoint (LH.supp i) Y → commOp (LH.term i) B = 0)
    (hBound : LH.BoundaryBounded (Jq : ℝ) X)
    (hSep : HopSeparated LH Y n X)
    (hCert : (2 * aMax * bMax) * (2 * Jq * |tq|) ^ n ≤ boundQ * (n.factorial : ℚ)) :
    ‖commOp (heisenbergEvo LH.totalH (tq : ℝ) A) B‖ ≤ (boundQ : ℝ) := by
  have hfac := liebRobinson_factorial LH X Y A B (Jq : ℝ) (Rat.cast_nonneg.mpr hJ)
    hSuppA hAB hTermB hBound hSep (tq : ℝ)
  have ha0 : 0 ≤ (aMax : ℝ) := (norm_nonneg A).trans hA
  have _hb0 : 0 ≤ (bMax : ℝ) := (norm_nonneg B).trans hB
  have hpow0 : 0 ≤ (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n := by
    have _hJqR : 0 ≤ (Jq : ℝ) := Rat.cast_nonneg.mpr hJ
    positivity
  have hfacPos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hcertR :
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n ≤
        (boundQ : ℝ) * (n.factorial : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCert
    simpa [Rat.cast_abs] using h
  have hdiv :
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) ≤
        (boundQ : ℝ) := (div_le_iff₀ hfacPos).mpr hcertR
  have hmono :
      2 * ‖A‖ * ‖B‖ * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) ≤
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hfacPos.le
    refine mul_le_mul_of_nonneg_right ?_ hpow0
    have h2A : 2 * ‖A‖ ≤ 2 * (aMax : ℝ) := by linarith
    exact mul_le_mul h2A hB (norm_nonneg B) (by positivity)
  exact hfac.trans (hmono.trans hdiv)

end LocalInteractions

section NegativeControl

/-- Defines `qubitXOp` (qubit XOp) in Lieb-Robinson Light Cone. -/
def qubitXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- Defines `qubitZOp` (qubit ZOp) in Lieb-Robinson Light Cone. -/
def qubitZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- Establishes `negControl_overlapping_support_commutator_ge_two`. -/
theorem negControl_overlapping_support_commutator_ge_two :
    2 ≤ ‖commOp qubitXOp qubitZOp‖ := by
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have hval : commOp qubitXOp qubitZOp e0 = WithLp.toLp 2 ![0, 2] := by
    ext i
    fin_cases i
    · simp [commOp, qubitXOp, qubitZOp, e0]
    · simp [commOp, qubitXOp, qubitZOp, e0]; ring
  have hval_norm : ‖commOp qubitXOp qubitZOp e0‖ = 2 := by
    rw [hval, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Complex.norm_ofNat]
    norm_num
  have hle := ContinuousLinearMap.le_opNorm (commOp qubitXOp qubitZOp) e0
  rw [hval_norm, he0_norm, mul_one] at hle
  exact hle

/-- Establishes `negControl_overlapping_support_refutes_zero_time_lightcone`. -/
theorem negControl_overlapping_support_refutes_zero_time_lightcone
    (LH : LocalHamiltonian (EuclideanSpace ℂ (Fin 2)) (Fin 1) (Fin 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ (‖commOp (heisenbergEvo LH.totalH 0 qubitXOp) qubitZOp‖ ≤
      2 * ‖qubitXOp‖ * ‖qubitZOp‖ * (2 * (0 : ℝ) * |0|) ^ n / (n.factorial : ℝ)) := by
  rw [heisenbergEvo_zero]
  have hzero : (2 * (0 : ℝ) * |0|) ^ n = 0 := by
    rw [mul_zero, zero_mul, zero_pow (by omega)]
  rw [hzero, mul_zero, zero_div]
  have hge := negControl_overlapping_support_commutator_ge_two
  linarith

end NegativeControl

end PhysProof.QuantumInfo.LiebRobinson

end
