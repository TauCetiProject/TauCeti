/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-! # Sparse changes of chosen-basis polynomial coordinates

For two arbitrary chosen bases of the same carrier, changing the native Sigma coordinates
and renaming their variables to mode-index pairs
substitutes each variable by the finite linear form given by its coordinates in the
new basis. The substitution acts on every polynomial through `MvPolynomial.aeval`.
The basis index types need not be finite and may be different.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace.BasisPolynomialChange

variable {R H ι κ : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]
  (b : Module.Basis ι R H) (c : Module.Basis κ R H)

/-- The sparse linear substitution for each old basis variable, with its mode index unchanged. -/
def sparseSubstitution (z : ℕ × ι) : MvPolynomial (ℕ × κ) R :=
  (c.repr (b z.2)).sum (fun a r => r • MvPolynomial.X (z.1, a))

/-- Changing the actual Fock chart sends every variable to its prescribed sparse linear form. -/
theorem chart_change_X (j : ℕ) (a : ι) :
    MvPolynomial.rename (Equiv.sigmaEquivProd ℕ κ)
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => c)
        ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm
          (MvPolynomial.rename (Equiv.sigmaEquivProd ℕ ι).symm (MvPolynomial.X (j, a))))) =
      sparseSubstitution b c (j, a) := by
  rw [MvPolynomial.rename_X, Equiv.sigmaEquivProd_symm_apply,
    SymmetricAlgebra.equivMvPolynomial_symm_X, Finsupp.coe_basis,
    sparseSubstitution]
  change MvPolynomial.rename (Equiv.sigmaEquivProd ℕ κ)
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => c)
      (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j (b a)))) = _
  conv_lhs => rw [← c.linearCombination_repr (b a), Finsupp.linearCombination_apply,
    Finsupp.single_sum]
  simp only [map_finsuppSum, ← Finsupp.smul_single, map_smul]
  congr 1
  funext k r
  congr 1
  simpa only [Finsupp.coe_basis, MvPolynomial.rename_X,
    Equiv.sigmaEquivProd_apply] using congrArg
      (MvPolynomial.rename (Equiv.sigmaEquivProd ℕ κ))
      (SymmetricAlgebra.equivMvPolynomial_ι_apply
        (Finsupp.basis fun _ : ℕ => c) ⟨j, k⟩)

/-- The actual coordinate change on all polynomial states is evaluation at the sparse forms. -/
theorem chart_change_eq_aeval (p : MvPolynomial (ℕ × ι) R) :
    MvPolynomial.rename (Equiv.sigmaEquivProd ℕ κ)
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => c)
        ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm
          (MvPolynomial.rename (Equiv.sigmaEquivProd ℕ ι).symm p))) =
      MvPolynomial.aeval (sparseSubstitution b c) p := by
  let f := ((MvPolynomial.renameEquiv R (Equiv.sigmaEquivProd ℕ κ)).toAlgHom.comp
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => c)).toAlgHom).comp
      ((SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm.toAlgHom.comp
        (MvPolynomial.renameEquiv R (Equiv.sigmaEquivProd ℕ ι)).symm.toAlgHom)
  have hf := MvPolynomial.aeval_unique f
  have hg : f ∘ MvPolynomial.X = sparseSubstitution b c := by
    funext z
    rcases z with ⟨j, a⟩
    exact chart_change_X b c j a
  rw [hg] at hf
  exact AlgHom.congr_fun hf p

end TauCeti.HeisenbergFockSpace.BasisPolynomialChange
