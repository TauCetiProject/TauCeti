/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic

/-!
# Finite-rank polynomial coordinates on Heisenberg Fock space

Any chosen basis identifies Fock space with polynomials in variables
indexed by the product of `ℕ` with its basis index type. The standard finite basis
is a specialization. The variable `(j, a)` represents the creation state of mode
`-(j + 1)` and the vacuum is the constant polynomial `1`. The construction works over
any commutative ring, including rank zero.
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


variable (R : Type*) [CommRing R] (r : ℕ)

/-- Standard finite-rank coordinates specialize the arbitrary chosen-basis chart. -/
noncomputable def finiteRankPolynomialEquiv :
    HeisenbergFockSpace R (Fin r → R) ≃ₐ[R] MvPolynomial (ℕ × Fin r) R :=
  basisPolynomialEquiv (Pi.basisFun R (Fin r))

/-- The standard chart is the symmetric-algebra chart followed by product renaming. -/
theorem finiteRankPolynomialEquiv_apply (p : HeisenbergFockSpace R (Fin r → R)) :
    finiteRankPolynomialEquiv R r p =
      MvPolynomial.rename (Equiv.sigmaEquivProd ℕ (Fin r))
        (SymmetricAlgebra.equivMvPolynomial
          (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)) p) :=
  basisPolynomialEquiv_apply (Pi.basisFun R (Fin r)) p

/-- Each standard creation state is its corresponding polynomial variable. -/
@[simp] theorem finiteRankPolynomialEquiv_ι_single_basis (j : ℕ) (a : Fin r) :
    finiteRankPolynomialEquiv R r
      (SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R))
        (Finsupp.single j (Pi.single a 1))) = MvPolynomial.X (j, a) := by
  simpa only [finiteRankPolynomialEquiv, Pi.basisFun_apply] using
    basisPolynomialEquiv_ι_single_basis (Pi.basisFun R (Fin r)) j a

/-- Polynomial variables recover the standard creation states under the inverse chart. -/
@[simp] theorem finiteRankPolynomialEquiv_symm_X (j : ℕ) (a : Fin r) :
    (finiteRankPolynomialEquiv R r).symm (MvPolynomial.X (j, a)) =
      SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R))
        (Finsupp.single j (Pi.single a 1)) := by
  simpa only [finiteRankPolynomialEquiv, Pi.basisFun_apply] using
    basisPolynomialEquiv_symm_X (Pi.basisFun R (Fin r)) j a

/-- An arbitrary standard creation vector expands in its coordinate variables. -/
theorem finiteRankPolynomialEquiv_ι_single (j : ℕ) (h : Fin r → R) :
    finiteRankPolynomialEquiv R r
      (SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R)) (Finsupp.single j h)) =
        ∑ a : Fin r, h a • MvPolynomial.X (j, a) := by
  simpa only [finiteRankPolynomialEquiv, Pi.basisFun_repr] using
    basisPolynomialEquiv_ι_single (Pi.basisFun R (Fin r)) j h

/-- The entire standard creation-generator map is given by product-indexed variables. -/
theorem finiteRankPolynomialEquiv_comp_ι :
    (finiteRankPolynomialEquiv R r).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R (ℕ →₀ (Fin r → R)) =
        (Finsupp.basis fun _ : ℕ => Pi.basisFun R (Fin r)).constr R
          (fun z : Σ _ : ℕ, Fin r => MvPolynomial.X (z.1, z.2)) :=
  basisPolynomialEquiv_comp_ι (Pi.basisFun R (Fin r))

end TauCeti.HeisenbergFockSpace
