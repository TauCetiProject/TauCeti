/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Summation by parts for finitely supported lattice states

Representing grid states by finitely supported functions makes translation an additive
equivalence. Reindexing the finite dot-product pairing shows that the adjoint of a
translation is its inverse. This gives the signed adjoint rules for forward, backward
and centered differences without assuming convergence of infinite sums.

See P. D. Lax, *Hyperbolic Partial Differential Equations*, 2006, §8 for the grid
difference scheme.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.FiniteGrid

variable {n N : ℕ}

/-- A finitely supported state on the integer lattice with `N` real components. -/
abbrev State (n N : ℕ) := (Fin n → ℤ) →₀ (Fin N → ℝ)

/-- The shift whose value at `j` is the original state at `j + d`. -/
noncomputable def shift (d : Fin n → ℤ) : State n N ≃+ State n N :=
  Finsupp.domCongr (Equiv.subRight d)

/-- Evaluating a shifted state translates its argument. -/
@[simp] theorem shift_apply (d j : Fin n → ℤ) (v : State n N) :
    shift d v j = v (j + d) := by
  simp [shift, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- Mesh-scaled Euclidean pairing, summed over the support of the first state. -/
noncomputable def inner (h : ℝ) (v w : State n N) : ℝ :=
  h ^ n * v.sum (fun j a ↦ a ⬝ᵥ w j)

/-- The finite sum defining the mesh-scaled pairing. -/
theorem inner_def (h : ℝ) (v w : State n N) :
    inner h v w = h ^ n * v.sum (fun j a ↦ a ⬝ᵥ w j) := by
  rw [inner]

/-- Forward difference quotient in the direction of a lattice translation. -/
noncomputable def fwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  h⁻¹ • (shift d v - v)

/-- Backward difference quotient in the direction of a lattice translation. -/
noncomputable def bwdQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  h⁻¹ • (v - shift (-d) v)

/-- Centered difference quotient using a positive and a negative translation. -/
noncomputable def ctrQuot (h : ℝ) (d : Fin n → ℤ) (v : State n N) : State n N :=
  (2 * h)⁻¹ • (shift d v - shift (-d) v)

/-- Evaluation of the forward difference quotient. -/
theorem fwdQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    fwdQuot h d v j = h⁻¹ • (v (j + d) - v j) := by
  simp [fwdQuot]

/-- Evaluation of the backward difference quotient. -/
theorem bwdQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    bwdQuot h d v j = h⁻¹ • (v j - v (j - d)) := by
  simp [bwdQuot, sub_eq_add_neg]

/-- Evaluation of the centered difference quotient. -/
theorem ctrQuot_apply (h : ℝ) (d j : Fin n → ℤ) (v : State n N) :
    ctrQuot h d v j = (2 * h)⁻¹ • (v (j + d) - v (j - d)) := by
  simp [ctrQuot, sub_eq_add_neg]

private theorem inner_sub_left (h : ℝ) (v v' w : State n N) :
    inner h (v - v') w = inner h v w - inner h v' w := by
  rw [inner_def, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_dotProduct _ _ _), inner_def, inner_def,
    mul_sub]

private theorem inner_sub_right (h : ℝ) (v w w' : State n N) :
    inner h v (w - w') = inner h v w - inner h v w' := by
  simp only [inner_def, Finsupp.sub_apply, dotProduct_sub, Finsupp.sum_sub, mul_sub]

private theorem inner_smul_left (h c : ℝ) (v w : State n N) :
    inner h (c • v) w = c * inner h v w := by
  simp only [inner_def]
  rw [Finsupp.sum_smul_index' (h := fun j a ↦ a ⬝ᵥ w j) (fun _ ↦ zero_dotProduct _)]
  simp only [smul_dotProduct, smul_eq_mul]
  rw [← Finsupp.mul_sum, mul_left_comm]

private theorem inner_smul_right (h c : ℝ) (v w : State n N) :
    inner h v (c • w) = c * inner h v w := by
  simp only [inner_def, Finsupp.smul_apply, dotProduct_smul, smul_eq_mul]
  rw [← Finsupp.mul_sum, mul_left_comm]

/-- In the finite grid pairing, the adjoint of a shift is the inverse shift. -/
theorem inner_shift_left (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    inner h (shift d v) w = inner h v (shift (-d) w) := by
  simp only [inner_def, shift, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp [Finsupp.equivMapDomain_apply, sub_eq_add_neg]

/-- Translating both states by the same amount preserves the pairing. -/
theorem inner_shift_shift (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    inner h (shift d v) (shift d w) = inner h v w := by
  have hw : shift (-d) (shift d w) = w := by
    ext j
    simp [add_assoc]
  rw [inner_shift_left, hw]

/-- Forward summation by parts gives the negative backward quotient. -/
theorem inner_fwdQuot_left (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    inner h (fwdQuot h d v) w = -inner h v (bwdQuot h d w) := by
  simp only [fwdQuot, bwdQuot, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, inner_shift_left]
  ring

/-- Backward summation by parts gives the negative forward quotient. -/
theorem inner_bwdQuot_left (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    inner h (bwdQuot h d v) w = -inner h v (fwdQuot h d w) := by
  simp only [fwdQuot, bwdQuot, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, inner_shift_left, neg_neg]
  ring

/-- Centered summation by parts gives the negative centered quotient. -/
theorem inner_ctrQuot_left (h : ℝ) (d : Fin n → ℤ) (v w : State n N) :
    inner h (ctrQuot h d v) w = -inner h v (ctrQuot h d w) := by
  simp only [ctrQuot, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_shift_left, neg_neg]
  ring

end TauCeti.SymmetricHyperbolic.FiniteGrid
