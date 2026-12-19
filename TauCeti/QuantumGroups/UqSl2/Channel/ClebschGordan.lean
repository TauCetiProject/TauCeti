/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Native
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

import TauCeti.Algebra.Field.Basic

/-!
# The native cup and the lowest Clebsch–Gordan vector

The fundamental Clebsch–Gordan vector has native tensor-basis coordinates
b₀₁ − q ([1]q / [1]q) • b₁₀. It equals the native cup exactly when q² ≠ 1,
including q² = −1, where the cup remains nonzero and its cap vanishes.
At q = ±1 the totalized quantum-integer ratio gives b₀₁ instead.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, for
  the Clebsch–Gordan decomposition and its highest-weight tensors. The comparison
  here uses the repository's ladder basis and totalized quantum-integer convention.
-/

public noncomputable section

namespace TauCeti.UqSl2

open BialgebraModule Module

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The CG vector has coefficient −q[1]_q/[1]_q in the tensor basis. -/
private theorem clebschGordanVector_one_eq_ladderTensorSquareBasis :
    clebschGordanVector q 1 1 1 1 1 = ladderTensorSquareBasis q (0, 1) +
      (-q * quantumInteger q 1 / quantumInteger q 1) • ladderTensorSquareBasis q (1, 0) := by
  rw [clebschGordanVector_one, ladderTensorSquareBasis_apply, ladderTensorSquareBasis_apply,
    LadderModule.vec_zero, LadderModule.vec_one (m := 0)]
  norm_num

/-- For q² ≠ 1, the quantum-integer ratio is 1 and the CG vector equals the cup. -/
private theorem ladderTensorSquareCup_eq_clebschGordanVector_one_of_sq_ne_one
    (hq : q ^ 2 ≠ 1) :
    ladderTensorSquareCup q = clebschGordanVector q 1 1 1 1 1 := by
  have hd : q - q⁻¹ ≠ 0 :=
    fun h => hq ((sub_inv_eq_zero_iff (Fact.out : q ≠ 0)).mp h)
  rw [clebschGordanVector_one_eq_ladderTensorSquareBasis, quantumInteger_one hd]
  have hs := (ladderTensorSquareBasis q).sum_repr (ladderTensorSquareCup q)
  simpa [Fintype.sum_prod_type, Fin.sum_univ_two,
    ladderTensorSquareBasis_repr_ladderTensorSquareCup,
    neg_smul]
    using hs.symm

/-- At q² = 1, the coefficient −q[1]_q/[1]_q is zero, leaving the pure tensor b₀₁. -/
theorem clebschGordanVector_one_of_sq_eq_one (hq : q ^ 2 = 1) :
    clebschGordanVector q 1 1 1 1 1 = ladderTensorSquareBasis q (0, 1) := by
  have h1 : quantumInteger q 1 = 0 :=
    (quantumInteger_eq_zero_iff (Fact.out : q ≠ 0) 1).mpr (by simpa using hq)
  rw [clebschGordanVector_one_eq_ladderTensorSquareBasis, h1]
  simp

/-- The cup equals the CG vector exactly when q² ≠ 1. -/
theorem ladderTensorSquareCup_eq_clebschGordanVector_one_iff :
    ladderTensorSquareCup q = clebschGordanVector q 1 1 1 1 1 ↔ q ^ 2 ≠ 1 := by
  constructor
  · intro h hq
    have hc := congrFun (congrArg ((ladderTensorSquareBasis q).equivFun) h) (1, 0)
    simp only [Basis.equivFun_apply] at hc
    rw [ladderTensorSquareBasis_repr_ladderTensorSquareCup,
      clebschGordanVector_one_of_sq_eq_one q hq] at hc
    simp only [Basis.repr_self] at hc
    have hz : q = 0 := by
      simpa using hc
    exact (Fact.out : q ≠ 0) hz
  · exact ladderTensorSquareCup_eq_clebschGordanVector_one_of_sq_ne_one q

end TauCeti.UqSl2
