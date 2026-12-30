/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# `ℂ_p` as a topological `ℤ_p`-algebra

The algebraic closure `ℚ_p^alg` of `ℚ_p` is a `ℤ_p`-algebra through `ℚ_p`, and `ℤ_p` acts on it
by uniformly continuous maps. Hence Mathlib's algebra structure on a uniform completion makes the
`p`-adic complex numbers `ℂ_p`, the completion of `ℚ_p^alg`, a `ℤ_p`-algebra, compatible with its
`ℚ_p`-algebra structure, and the scalar action of `ℤ_p` on `ℂ_p` is jointly continuous. Results
stated for complete normed `ℤ_p`-algebras with continuous scalar action, such as the specialisation
of the completed group algebra `ℤ_p[[ℤ_pˣ]]` at a weight, therefore apply to `ℂ_p` directly.

## Main results

* `PadicAlgCl.instUniformContinuousConstSMulPadicInt`: `ℤ_p` acts on `ℚ_p^alg` by uniformly
  continuous maps, which provides the `ℤ_p`-algebra structure on `ℂ_p`.
* `PadicComplex.instContinuousSMulPadicInt`: the scalar action of `ℤ_p` on `ℂ_p` is continuous.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- `ℤ_p` acts on the algebraic closure of `ℚ_p` by uniformly continuous maps. Through the
completion, this makes `ℂ_p` a `ℤ_p`-algebra. -/
instance PadicAlgCl.instUniformContinuousConstSMulPadicInt :
    UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  uniformContinuousConstSMul_of_continuousConstSMul ℤ_[p] (PadicAlgCl p)

/-- The scalar action of `ℤ_p` on `ℂ_p` is continuous. -/
instance PadicComplex.instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] ℂ_[p] :=
  continuousSMul_of_algebraMap _ _ (by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] ℂ_[p], RingHom.coe_comp]
    exact (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtypeVal)

/-- The structure map `ℤ_p → ℂ_p` factors through `ℚ_p`. -/
example (r : ℤ_[p]) : algebraMap ℤ_[p] ℂ_[p] r = algebraMap ℚ_[p] ℂ_[p] r :=
  IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] ℂ_[p] r
