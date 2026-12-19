/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The rank-one polynomial Fock carrier

The standard basis of ℕ →₀ R identifies the canonical symmetric-algebra carrier with
MvPolynomial ℕ R. All oscillator modes intertwine on every state, at every scalar level.

## References

* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., American
  Mathematical Society (2004), §2.1, for the Fock representation.
* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., American Mathematical Society (1998),
  §3.5, for the free boson.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable (R : Type*) [CommRing R]

/-- The concrete polynomial oscillator, with the maintained creation/annihilation indexing. -/
@[expose]
def polynomialModeOperator (level : R) : ℤ → Module.End R (MvPolynomial ℕ R)
  | .ofNat 0 => 0
  | .ofNat (j + 1) => (((j : R) + 1) * level) • (MvPolynomial.pderiv j).toLinearMap
  | .negSucc j => LinearMap.mulLeft R (MvPolynomial.X j)

private theorem annihilation_rankOne (level : R) (j : ℕ) :
    annihilation ((level • LinearMap.mul R R)) j 1 =
      (((j : R) + 1) * level) •
        SymmetricAlgebra.pderiv ((Finsupp.basisSingleOne (ι := ℕ) (R := R)).coord j) := by
  apply SymmetricAlgebra.derivation_ext
  intro v
  simp [Module.Basis.coord_apply, Finsupp.basisSingleOne,
    Algebra.smul_def, mul_assoc]

/-- All canonical oscillator modes intertwine on every state, at every level. -/
theorem equivMvPolynomial_modeOperator (level : R) (n : ℤ) (p : HeisenbergFockSpace R R) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R := R)) (modeOperator
      ((level •
      LinearMap.mul R R)) n 1 p) =
      polynomialModeOperator R level n (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne
        (ι := ℕ)
        (R := R)) p) := by
  cases n with
  | ofNat j =>
    cases j with
    | zero => simp [polynomialModeOperator]
    | succ j =>
      rw [modeOperator_ofNat_succ, annihilation_rankOne]
      simp only [Derivation.coe_smul_linearMap, LinearMap.smul_apply, map_smul,
        polynomialModeOperator, Derivation.coeFn_coe]
      exact congrArg ((((j : R) + 1) * level) • ·)
        (SymmetricAlgebra.equivMvPolynomial_pderiv_coord
          (Finsupp.basisSingleOne (ι := ℕ) (R := R)) j p)
  | negSucc j =>
    have hgen : SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R := R))
        (SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single j 1)) = MvPolynomial.X j := by
      simpa using SymmetricAlgebra.equivMvPolynomial_ι_apply
        (Finsupp.basisSingleOne (ι := ℕ) (R := R)) j
    rw [modeOperator_negSucc, LinearMap.mulLeft_apply, map_mul, hgen]
    rfl

/-- Every polynomial-state oscillator intertwines with the actual inverse carrier map. -/
theorem equivMvPolynomial_symm_modeOperator (level : R) (n : ℤ) (p : MvPolynomial ℕ R) :
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R := R))).symm
      (polynomialModeOperator R level n p) =
      modeOperator ((level • LinearMap.mul R R)) n 1 ((SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne (ι := ℕ) (R := R))).symm p) := by
  apply (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R := R))).injective
  rw [(SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R :=
    R))).apply_symm_apply,
    equivMvPolynomial_modeOperator,
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (ι := ℕ) (R :=
      R))).apply_symm_apply]

end TauCeti.HeisenbergFockSpace
