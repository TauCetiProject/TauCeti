/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Finite-rank polynomial coordinates on Heisenberg Fock space

The standard basis of `Fin r → R` identifies Fock space with polynomials in variables
indexed by `ℕ × Fin r`. The variable `(j, a)` represents the creation state of mode
`-(j + 1)` and the vacuum is the constant polynomial `1`. The construction works over
any commutative ring, including rank zero.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable (R : Type*) [CommRing R] (r : ℕ)

/-- Polynomial coordinates for the Fock space of a finite free module. -/
noncomputable def finiteRankPolynomialEquiv :
    HeisenbergFockSpace R (Fin r → R) ≃ₐ[R] MvPolynomial (ℕ × Fin r) R :=
  (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r))).trans
    (MvPolynomial.renameEquiv R (Equiv.sigmaEquivProd ℕ (Fin r)))

/-- The chart is the standard symmetric-algebra chart followed by product renaming. -/
theorem finiteRankPolynomialEquiv_apply (p : HeisenbergFockSpace R (Fin r → R)) :
    finiteRankPolynomialEquiv R r p =
      MvPolynomial.rename (Equiv.sigmaEquivProd ℕ (Fin r))
        (SymmetricAlgebra.equivMvPolynomial
          (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)) p) := by
  simp only [finiteRankPolynomialEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]

/-- The vacuum has constant polynomial coordinates. -/
@[simp] theorem finiteRankPolynomialEquiv_one : finiteRankPolynomialEquiv R r 1 = 1 :=
  map_one _

/-- Each standard creation state is its corresponding polynomial variable. -/
@[simp] theorem finiteRankPolynomialEquiv_ι_single_basis (j : ℕ) (a : Fin r) :
    finiteRankPolynomialEquiv R r
      (SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R))
        (Finsupp.single j (Pi.single a 1))) = MvPolynomial.X (j, a) := by
  rw [← Pi.basisFun_apply R (Fin r) a]
  rw [finiteRankPolynomialEquiv_apply, equivMvPolynomial_ι_single_basis,
    MvPolynomial.rename_X]
  rfl

/-- Polynomial variables recover the standard creation states under the inverse chart. -/
@[simp] theorem finiteRankPolynomialEquiv_symm_X (j : ℕ) (a : Fin r) :
    (finiteRankPolynomialEquiv R r).symm (MvPolynomial.X (j, a)) =
      SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R))
        (Finsupp.single j (Pi.single a 1)) := by
  apply (finiteRankPolynomialEquiv R r).injective
  rw [AlgEquiv.apply_symm_apply, finiteRankPolynomialEquiv_ι_single_basis]

/-- An arbitrary creation vector expands in the standard coordinate variables. -/
theorem finiteRankPolynomialEquiv_ι_single (j : ℕ) (h : Fin r → R) :
    finiteRankPolynomialEquiv R r
      (SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R)) (Finsupp.single j h)) =
        ∑ a : Fin r, h a • MvPolynomial.X (j, a) := by
  rw [finiteRankPolynomialEquiv_apply, equivMvPolynomial_ι_single]
  simp only [map_sum, map_smul, Pi.basisFun_repr, MvPolynomial.rename_X]
  rfl

/-- The entire linear map of creation generators is given by the product-indexed variables. -/
theorem finiteRankPolynomialEquiv_comp_ι :
    (finiteRankPolynomialEquiv R r).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R)) =
        (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)).constr R
          (fun z : Σ _ : ℕ, Fin r => MvPolynomial.X (z.1, z.2)) := by
  apply (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)).ext
  intro z
  change finiteRankPolynomialEquiv R r
    (SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R))
      ((Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)) z)) = _
  rw [Module.Basis.constr_basis]
  rw [Finsupp.coe_basis]
  dsimp only
  rw [Pi.basisFun_apply, finiteRankPolynomialEquiv_ι_single_basis]

end TauCeti.HeisenbergFockSpace
