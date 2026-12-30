/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Regular.Locus
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Mode
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Virasoro

/-!
# The Poisson bracket on `PGL₂`-opers and the Virasoro λ-bracket

Let `R` be a commutative ring in which `2` is invertible. In canonical form a `PGL₂`-oper on the
punctured formal disc is a Laurent series `q`. The Poisson bracket on the functions on opers,
`TauCeti.ProjectiveGeneralLinear.completedOperPoisson R`, is given by the differential operator
`2 q ∂ + q' - (1/2) ∂³`. This file proves that it is the bracket of modes of the Virasoro λ-bracket

`{q_λ q} = 2 q λ + q' - (1/2) λ³`.

Hence the brackets of the functions `q ↦ Res tᵐ P(q) dt`, for differential polynomials `P` in one
indeterminate, are computed by the λ-calculus. The formula is
`TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.isModeBracket_completedOperPoisson`: the Poisson bracket on
  opers is the mode bracket of the Virasoro λ-bracket.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.3, for the Poisson structure on opers.
* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
-/

public section

open TauCeti.DifferentialPolynomial TauCeti.LaurentCoordinateAlgebra
open Derivation.OperatorRing (X_smul X_pow_smul)
open TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries (derivative universalTuple
  coeff_derivative coeff_mul_iterate_derivative_single coeff_universalTuple)

namespace TauCeti.ProjectiveGeneralLinear

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- **The Poisson bracket on `PGL₂`-opers is the mode bracket of the Virasoro λ-bracket**
`{q_λ q} = 2 q λ + q' - (1/2) λ³`. -/
theorem isModeBracket_completedOperPoisson :
    IsModeBracket (virasoroMatrix (⅟2 : R)) (completedOperPoisson R) where
  continuous_apply f := (continuous_completedOperPoisson R).comp (.prodMk_right f)
  coord_coord _ _ m n := by
    -- the coefficients of `q (d/dt) tᵐ`, of `q' tᵐ` and of `(d/dt)³ tᵐ`
    have h₁ := coeff_mul_iterate_derivative_single 1 m n (universalTuple R ())
    have h₀ := coeff_mul_iterate_derivative_single 0 m n
      (derivative Unit R (universalTuple R ()))
    have h₃ := coeff_mul_iterate_derivative_single (ι := Unit) (k := R) 3 m n 1
    rw [one_mul, CompletedLaurentSeries.coeff_one] at h₃
    simp only [Function.iterate_one, Function.iterate_zero, id_eq] at h₀ h₁
    have h2 : 2 * algebraMap R (LaurentCoordinateAlgebra Unit R) ⅟2 = 1 := by
      rw [← map_ofNat (algebraMap R _) 2, ← map_mul, mul_invOf_self, map_one]
    rw [completedOperPoisson_coord_coord, operPoisson_X_X, virasoroMatrix_apply,
      show -1 - m + n + 2 = n - m + 1 by ring, show -1 - m + n + 4 = n - m + 3 by ring]
    simp only [map_add, map_sub, map_nsmul, map_mul, map_pow, universalOperator_C,
      universalOperator_smul, universalOperator_X, add_smul, sub_smul, smul_assoc, mul_smul,
      OreExtension.C_smul, X_smul, X_pow_smul, LinearMap.map_smul_of_tower, universalValue_X,
      Function.iterate_one, Function.iterate_zero, id_eq, Derivation.coe_restrictScalars,
      smul_eq_mul, h₀, h₁, h₃]
    simp only [descPochhammer_succ_eval, descPochhammer_zero, Polynomial.eval_one,
      toOperCompletion_X, Algebra.smul_def (R := R), nsmul_eq_mul, zsmul_eq_mul, coeff_derivative,
      coeff_universalTuple, map_intCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero]
    split_ifs
    · simp only [map_mul, MvPolynomial.algHom_C, map_intCast]
      push_cast
      linear_combination (-(n + m + 1) * coord () (n - m + 1)) * h2
    · simp only [map_zero, mul_zero]
      push_cast
      linear_combination (-(n + m + 1) * coord () (n - m + 1)) * h2

end TauCeti.ProjectiveGeneralLinear
