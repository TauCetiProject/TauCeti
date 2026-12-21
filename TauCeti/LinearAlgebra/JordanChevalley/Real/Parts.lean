/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Real.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.LinearAlgebra.ExponentialPolynomial.Semisimple

/-!
# Real Jordan factors and the Jordan–Chevalley decomposition

The elliptic and hyperbolic factors multiply to the semisimple part.
The time-one value of the unipotent path is the unipotent part.
-/

public section

open Matrix Multiplicative TauCeti.ExponentialPolynomial

namespace TauCeti.RealJordanDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : GeneralLinearGroup ι ℝ}

/-- The elliptic and hyperbolic factors multiply to the semisimple part and the
unipotent factor is the unipotent part of the multiplicative Jordan decomposition. -/
private theorem eq_semisimplePart_and_eq_unipotentPart (d : RealJordanDecomposition g) :
    d.elliptic * d.hyperbolic (ofAdd 1) = g.semisimplePart ∧
      d.unipotent (ofAdd 1) = g.unipotentPart := by
  obtain ⟨F, hf, _, ee, he, _⟩ := d.exists_isRegularMatrixFamily
  apply GeneralLinearGroup.eq_semisimplePart_and_eq_unipotentPart _
    (d.isNilpotent_unipotent_sub_one 1)
    ((d.commute_elliptic_unipotent 1).mul_left (d.commute_hyperbolic_unipotent 1 1))
    (by rw [mul_assoc, ← d.eq_mul])
  apply isSemisimple_of_snd_eq_zero hf (z := phase * dilation 1)
  · simp [dilation_snd]
  · rw [Units.val_mul, map_mul, ee, he, map_mul]

/-- The elliptic factor times the time-one hyperbolic factor is the semisimple part. -/
theorem elliptic_mul_hyperbolic_ofAdd_one_eq_semisimplePart (d : RealJordanDecomposition g) :
    d.elliptic * d.hyperbolic (ofAdd 1) = g.semisimplePart :=
  (eq_semisimplePart_and_eq_unipotentPart d).1

/-- The time-one unipotent factor is the unipotent part. -/
theorem unipotent_ofAdd_one_eq_unipotentPart (d : RealJordanDecomposition g) :
    d.unipotent (ofAdd 1) = g.unipotentPart :=
  (eq_semisimplePart_and_eq_unipotentPart d).2

end TauCeti.RealJordanDecomposition
