/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-!
# Chosen-basis polynomial coordinates on Heisenberg Fock space

Any chosen basis identifies Fock space with polynomials in variables
indexed by the product of `ℕ` with its basis index type. The variable `(j, a)` represents
the creation state of mode
`-(j + 1)` and the vacuum is the constant polynomial `1`. The construction works over
any commutative ring, including the empty basis.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  (b : Module.Basis ι R H)

/-- Product-indexed polynomial coordinates for Fock space with any chosen basis. -/
noncomputable def basisPolynomialEquiv :
    HeisenbergFockSpace R H ≃ₐ[R] MvPolynomial (ℕ × ι) R :=
  (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basis fun _ : ℕ => b)).trans
    (MvPolynomial.renameEquiv R (Equiv.sigmaEquivProd ℕ ι))

/-- The chart is the chosen-basis symmetric-algebra chart followed by product renaming. -/
theorem basisPolynomialEquiv_apply (p : HeisenbergFockSpace R H) :
    basisPolynomialEquiv b p =
      MvPolynomial.rename (Equiv.sigmaEquivProd ℕ ι)
        (SymmetricAlgebra.equivMvPolynomial
          (Finsupp.basis fun _ : ℕ => b) p) := by
  simp only [basisPolynomialEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]

/-- Each chosen-basis creation state is its corresponding polynomial variable. -/
@[simp] theorem basisPolynomialEquiv_ι_single_basis (j : ℕ) (a : ι) :
    basisPolynomialEquiv b
      (SymmetricAlgebra.ι R (ℕ →₀ H)
        (Finsupp.single j (b a))) = MvPolynomial.X (j, a) := by
  rw [basisPolynomialEquiv_apply, equivMvPolynomial_ι_single_basis,
    MvPolynomial.rename_X, Equiv.sigmaEquivProd_apply]

/-- Polynomial variables recover the chosen-basis creation states under the inverse chart. -/
@[simp] theorem basisPolynomialEquiv_symm_X (j : ℕ) (a : ι) :
    (basisPolynomialEquiv b).symm (MvPolynomial.X (j, a)) =
      SymmetricAlgebra.ι R (ℕ →₀ H)
        (Finsupp.single j (b a)) := by
  apply (basisPolynomialEquiv b).injective
  rw [AlgEquiv.apply_symm_apply, basisPolynomialEquiv_ι_single_basis]

/-- An arbitrary creation vector expands in the chosen-basis coordinate variables. -/
theorem basisPolynomialEquiv_ι_single [Fintype ι] (j : ℕ) (h : H) :
    basisPolynomialEquiv b
      (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j h)) =
        ∑ a : ι, b.repr h a • MvPolynomial.X (j, a) := by
  rw [basisPolynomialEquiv_apply, equivMvPolynomial_ι_single]
  simp only [map_sum, map_smul, MvPolynomial.rename_X, Equiv.sigmaEquivProd_apply]

/-- The entire linear map of creation generators is given by the product-indexed variables. -/
theorem basisPolynomialEquiv_comp_ι :
    (basisPolynomialEquiv b).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R (ℕ →₀ H) =
        (Finsupp.basis fun _ : ℕ => b).constr R
          (fun z : Σ _ : ℕ, ι => MvPolynomial.X (z.1, z.2)) := by
  symm
  apply Module.Basis.constr_eq
  intro z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Finsupp.coe_basis,
    basisPolynomialEquiv_ι_single_basis]


end TauCeti.HeisenbergFockSpace
