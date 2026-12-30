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

namespace TauCeti.ProjectiveGeneralLinear

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- **The Poisson bracket on `PGL₂`-opers is the mode bracket of the Virasoro λ-bracket**
`{q_λ q} = 2 q λ + q' - (1/2) λ³`. -/
theorem isModeBracket_completedOperPoisson :
    IsModeBracket (virasoroMatrix (⅟2 : R)) (completedOperPoisson R) where
  continuous_apply f := (continuous_completedOperPoisson R).comp (.prodMk_right f)
  coord_coord _ _ m n := by
    have hH : virasoroMatrix (⅟2 : R) () () = (⅟2 : R) •
        (4 • OreExtension.monomial 1 (MvPolynomial.X ((), 0)) +
          2 • OreExtension.monomial 0 (MvPolynomial.X ((), 1)) - OreExtension.monomial 3 1) := by
      simp [← OreExtension.C_mul_X_pow_eq_monomial]
    have h2 : 2 * algebraMap R (LaurentCoordinateAlgebra Unit R) ⅟2 = 1 := by
      rw [← map_ofNat (algebraMap R _) 2, ← map_mul, mul_invOf_self, map_one]
    rw [completedOperPoisson_coord_coord, operPoisson_X_X, hH,
      show -1 - m + n + 2 = n - m + 1 by ring, show -1 - m + n + 4 = n - m + 3 by ring]
    simp only [map_add, map_sub, map_smul, map_nsmul, add_smul, sub_smul, smul_assoc,
      LinearMap.map_smul_of_tower, coeff_universalOperator_monomial_smul_single]
    split_ifs with h <;>
      simp [descPochhammer_succ_eval, Algebra.smul_def (R := R), map_ofNat (algebraMap R _), h] <;>
      linear_combination (-(n + m + 1) * coord () (n - m + 1)) * h2

end TauCeti.ProjectiveGeneralLinear
