/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic

/-!
# Laurent polynomials evaluated at points of the split torus

For the standard basis `Pi.basisFun ℤ ι` of `ι → ℤ`, the algebra map
`(Pi.basisFun ℤ ι).addMonoidAlgebraLift t` evaluates a Laurent polynomial in the variables indexed
by `ι` at the point `t : ι → Rˣ`. It sends the monomial `x ^ γ` to the torus character
`TauCeti.torusCharacter t γ`.

## Main results

* `Module.Basis.addMonoidAlgebraLift_basisFun_single`: the value of the monomial `x ^ γ` at `t` is
  `torusCharacter t γ`.
* `Module.Basis.addMonoidAlgebraLift_basisFun_apply`: the value of `P` at `t` is
  `∑ γ, P_γ * torusCharacter t γ`.
-/

public section

namespace Module.Basis

open TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- At `t : ι → Rˣ`, the monomial `x ^ γ` evaluates to `torusCharacter t γ`. The priority is
high so that `simp` uses this lemma rather than the generic `addMonoidAlgebraLift_single`. -/
@[simp high]
theorem addMonoidAlgebraLift_basisFun_single (t : ι → Rˣ) (γ : ι → ℤ) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t (AddMonoidAlgebra.single γ 1) =
      (torusCharacter t γ : R) := by
  simp [constr_apply_fintype, torusCharacter_def]

/-- The value of a Laurent polynomial `P` at `t : ι → Rˣ` is `∑ γ, P_γ * torusCharacter t γ`. -/
theorem addMonoidAlgebraLift_basisFun_apply (t : ι → Rˣ) (P : AddMonoidAlgebra R (ι → ℤ)) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t P =
      P.coeff.sum fun γ p ↦ p * (torusCharacter t γ : R) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← mul_one (P.coeff γ), ← AddMonoidAlgebra.smul_single', map_smul,
    addMonoidAlgebraLift_basisFun_single, smul_eq_mul, mul_one]

end Module.Basis
