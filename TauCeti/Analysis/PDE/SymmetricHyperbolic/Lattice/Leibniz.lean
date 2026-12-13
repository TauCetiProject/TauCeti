/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
public import TauCeti.Algebra.BigOperators.MultiIndexChoose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Pi

/-!
# The iterated matrix Leibniz rule on the integer lattice

This file proves the iterate of the matrix Leibniz rule `fwdQuot_fieldMulVec_apply`: for a lattice
matrix field `a`, a state `v` and a multi-index `α : Fin n → ℕ`, with `(a v)(j) = a j *ᵥ v j`,

    D₊^α (a v) (j) = Σ_{β ≤ α} (α choose β) (D₊^{α − β} a)(j + β) *ᵥ D₊^β v (j),

where `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)` is `TauCeti.multiIndexChoose`
(`fwdQuotPow_fieldMulVec_apply`); `fwdQuotPow_fieldMulVec` is the same rule as an identity of
states, with the top term `β = α` split off. The iterated quotient of the coefficient field is the
plain-function quotient `fwdQuotFunPow`, evaluated at the shifted point `j + β`. The rule expresses
higher difference quotients of a variable-coefficient lattice operator applied to a state, as needed
for higher-order energy estimates of difference schemes.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- **Iterated matrix Leibniz rule.** For a lattice matrix field `a` and a state `v`,
`D₊^α (a v)(j) = Σ_{β ≤ α} (α choose β) (D₊^{α − β} a)(j + β) *ᵥ D₊^β v (j)`. The coefficient
field is evaluated at the shifted point `j + β`. -/
theorem fwdQuotPow_fieldMulVec_apply (h : ℝ) (α : Fin n → ℕ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    fwdQuotPow h α (fieldMulVec a v) j =
      ∑ β ∈ Finset.Iic α, multiIndexChoose α β •
        (fwdQuotFunPow h (α - β) a (j + fun l ↦ (β l : ℤ)) *ᵥ fwdQuotPow h β v j) := by
  classical
  induction α using multiIndex_induction_add_single generalizing j with
  | zero =>
    have h0 : Finset.Iic (0 : Fin n → ℕ) = {0} := by
      ext β
      simp [funext_iff]
    simp [h0, ← Pi.zero_def]
  | add_single α i ih =>
    refine Eq.trans ?_ (sum_Iic_add_single_multiIndexChoose α i fun β ↦
      fwdQuotFunPow h (α + Pi.single i 1 - β) a (j + fun l ↦ (β l : ℤ)) *ᵥ
        fwdQuotPow h β v j).symm
    rw [fwdQuotPow_add_single, fwdQuot_apply, ih, ih, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβα : β ≤ α := Finset.mem_Iic.1 hβ
    have h1 : α + Pi.single i 1 - (β + Pi.single i 1) = α - β := add_tsub_add_eq_tsub_right _ _ _
    have h2 : α + Pi.single i 1 - β = α - β + Pi.single i 1 := tsub_add_eq_add_tsub hβα |>.symm
    have h3 : (fun l ↦ ((β + Pi.single i 1 : Fin n → ℕ) l : ℤ)) =
        (fun l ↦ (β l : ℤ)) + Pi.single i 1 := by
      ext l
      simp [Pi.single_apply, apply_ite]
    rw [h1, h2, h3, fwdQuotPow_add_single, fwdQuotFunPow_add_single,
      fwdQuot_apply, fwdQuotFun_apply, add_right_comm j, ← add_assoc]
    simp only [smul_mulVec, mulVec_smul, mulVec_sub, sub_mulVec, smul_sub, smul_comm h⁻¹]
    module

/-- **Leibniz rule with the top term split off.** For a lattice matrix field `b` and a state `v`,
`D₊^α (b v) = (τ_α b) (D₊^α v) + Σ_{β < α} (α choose β) (D₊^{α−β} b)(· + β) D₊^β v`. -/
theorem fwdQuotPow_fieldMulVec (h : ℝ) (α : Fin n → ℕ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    fwdQuotPow h α (fieldMulVec b v) =
      fieldMulVec (translate (fun l ↦ (α l : ℤ)) b) (fwdQuotPow h α v) +
        ∑ β ∈ Finset.Iio α, multiIndexChoose α β •
          fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) b (j + fun l ↦ (β l : ℤ)))
            (fwdQuotPow h β v) := by
  ext j : 1
  rw [fwdQuotPow_fieldMulVec_apply, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self]
  rw [tsub_self, fwdQuotFunPow_zero, one_apply_eq_self, multiIndexChoose_self, one_smul]
  simp only [
    Finsupp.add_apply, Finset.sum_apply', Finsupp.smul_apply, fieldMulVec_apply, translate_apply]

end TauCeti.SymmetricHyperbolic.LatticeGrid
