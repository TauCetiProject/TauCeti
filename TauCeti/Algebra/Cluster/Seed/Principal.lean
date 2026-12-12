/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.ExchangeMatrix.PrincipalDegrees
public import TauCeti.Algebra.Cluster.Seed.Quantum
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Quantum seeds with principal coefficients

Append the frozen diagonal of the polynomial degrees, and realize the resulting compatible
pair in its quantum torus's skew field of fractions. The construction permits a singular
mutable matrix. In degree one with binary exchange polynomials the frozen diagonal is the
identity, and the parameter given by the generic Laurent unit gives the principal ordinary
quantum seed.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §§3–4.
* L. Bai, X. Chen, M. Ding and F. Xu, *Generalized quantum cluster algebras: the Laurent
  phenomenon and upper bounds*, §2, for polynomial mutation in a compatible quantum torus.
-/

public section

open nonZeroDivisors

namespace TauCeti.Seed

section Principal

variable {R K : Type*} [CommRing R] [IsDomain R] [Fintype K] [DecidableEq K]

/-- The principal polynomial seed in the skew field of its based quantum torus. The
extension and form use the degree of each exchange polynomial, and the compatibility
weights are the original matrix symmetrizer. -/
noncomputable def principal (B : ExchangeMatrix (Function.Embedding.refl K)) (u : Rˣ)
    (H : K → ExchangePolynomial R) (hcol : ∀ i k, ((H k).degree : ℤ) ∣ B.matrix i k)
    (hd : ∀ k, ((H k).degree : ℤ) ∣ B.symmetrizer k) :
    let r : K → ℤ := fun k ↦ (H k).degree
    let Λ := Matrix.toBilin Finsupp.basisSingleOne (B.degreePrincipalForm r)
    let T := QuantumTorus R (K ⊕ K →₀ ℤ) u Λ
    Seed (CoefficientSystem.trivial R) (Function.Embedding.inl : K ↪ K ⊕ K) u
      (OreLocalization T⁰ T) where
  state :=
    { exchange := B.degreePrincipalExtension (fun k ↦ (H k).degree)
      polynomial := H
      degree_dvd := (B.dvd_degreePrincipalExtension_iff _).2 hcol }
  isNormalized := ExchangeData.isNormalized_trivial _
  form := Matrix.toBilin Finsupp.basisSingleOne (B.degreePrincipalForm (fun k ↦ (H k).degree))
  isAlt := (Matrix.isAlt_toBilin_iff Finsupp.basisSingleOne _).2
    (B.isAlt_degreePrincipalForm _ hcol hd)
  weights := B.symmetrizer
  compatibility := by simpa using B.isColumnCompatible_degreePrincipalExtension _ hcol hd
  chart := BasedChart.oreLocalization u _

variable (B : ExchangeMatrix (Function.Embedding.refl K)) (u : Rˣ)
  (H : K → ExchangePolynomial R) (hcol : ∀ i k, ((H k).degree : ℤ) ∣ B.matrix i k)
  (hd : ∀ k, ((H k).degree : ℤ) ∣ B.symmetrizer k)

/-- The principal seed has the degree diagonal in its frozen rows. -/
@[simp]
theorem principal_exchange :
    (principal B u H hcol hd).state.exchange =
      B.degreePrincipalExtension (fun k ↦ (H k).degree) :=
  (rfl)

/-- Adding principal frozen coordinates leaves the exchange polynomials unchanged. -/
@[simp]
theorem principal_polynomial (k : K) :
    (principal B u H hcol hd).state.polynomial k = H k :=
  (rfl)

/-- The standard exponent basis gives the degree-compatible principal form matrix. -/
@[simp]
theorem principal_formMatrix :
    (principal B u H hcol hd).formMatrix = B.degreePrincipalForm (fun k ↦ (H k).degree) := by
  simp [principal, formMatrix_def]

/-- The weights are the positive symmetrizer of the mutable matrix. -/
@[simp]
theorem principal_weights :
    (principal B u H hcol hd).weights = B.symmetrizer :=
  (rfl)

/-- The normalized monomials of the principal seed are the images of the torus monomials
under the numerator map. -/
@[simp]
theorem val_principal_monomial (a : K ⊕ K →₀ ℤ) :
    ((principal B u H hcol hd).chart.monomial a).val =
      OreLocalization.numeratorHom (QuantumTorus.monomial u
        (Matrix.toBilin Finsupp.basisSingleOne (B.degreePrincipalForm (fun k ↦ (H k).degree)))
        a) :=
  BasedChart.val_oreLocalization_monomial a

/-- Every direction of a principal polynomial seed admits a unique mutation. -/
theorem principal_existsUnique_isMutation (k : K) :
    ∃! t, (principal B u H hcol hd).IsMutation k t := by
  apply existsUnique_isMutation
  apply (admissible_iff_isUnit_exchangeElement _).mp
  apply admissible_of_weights_eq_symmetrizer
  simp

/-- The binary principal quantum seed with generic Laurent parameter `v`. -/
noncomputable def principalQuantum (B : ExchangeMatrix (Function.Embedding.refl K)) :=
  principal B (LaurentPolynomial.genericUnit ℤ) (fun _ ↦ ExchangePolynomial.binary)
    (by simp) (by simp)

/-- The principal quantum seed specializes the principal polynomial seed to binary
exchange and the generic Laurent parameter. -/
theorem principalQuantum_def :
    principalQuantum B = principal B (LaurentPolynomial.genericUnit ℤ)
      (fun _ ↦ ExchangePolynomial.binary) (by simp) (by simp) :=
  (rfl)

/-- Binary degrees put an identity matrix in the frozen block. -/
@[simp]
theorem principalQuantum_state :
    (principalQuantum B).state = ExchangeData.binary B.principalExtension := by
  ext : 1
  · simp [principalQuantum, ← Pi.one_def]
  · funext k
    simp [principalQuantum]

/-- The binary principal quantum seed has the ordinary principal form. -/
@[simp]
theorem principalQuantum_formMatrix :
    (principalQuantum B).formMatrix = B.principalForm := by
  simp only [principalQuantum, principal_formMatrix, ExchangePolynomial.degree_binary, Nat.cast_one]
  exact B.degreePrincipalForm_one

/-- The principal quantum seed satisfies the ordinary quantum conditions. -/
@[simp]
theorem isOrdinaryQuantum_principalQuantum : (principalQuantum B).IsOrdinaryQuantum := by
  rw [isOrdinaryQuantum_iff, principalQuantum_state]
  exact ⟨ExchangeData.isBinary_binary _, by simp [principalQuantum_def]⟩

end Principal

end TauCeti.Seed
