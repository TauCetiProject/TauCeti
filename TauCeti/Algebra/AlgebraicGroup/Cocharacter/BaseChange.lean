/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex, Richard Eager
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-!
# Base change of a cocharacter

A cocharacter `𝔾ₘ → G` of an affine group `G = Spec H` over `R` is given by its coordinate map
`l : H →ₐc[R] LaurentPolynomial R`. For a commutative `R`-algebra `S`, its base change
`BialgHom.baseChangeCocharacter` is the cocharacter of `Spec (S ⊗[R] H)` obtained by extending
scalars and identifying `S ⊗[R] R[T;T⁻¹]` with `S[T;T⁻¹]`. It is compatible with composition with a
homomorphism `G → G'` (`BialgHom.baseChangeCocharacter_comp`).

When Laurent polynomials are read as the group algebra of `Multiplicative ℤ`, the coefficients of
the base-changed cocharacter at `1 ⊗ h` are the images in `S` of those of `l` at `h`
(`BialgHom.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul`). This is the
hypothesis under which the weight spaces of a coalgebra morphism to a group algebra commute with
base change.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [Semiring H] [Bialgebra R H]

/-- Extend a cocharacter along a homomorphism of base semirings, using the canonical
identification of the scalar-extended Laurent coordinate algebra. -/
noncomputable def baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    S ⊗[R] H →ₐc[S] LaurentPolynomial S :=
  (AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := ℤ)).toBialgHom.comp
    (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) l)

/-- The base-changed cocharacter on a pure tensor. -/
@[simp]
theorem baseChangeCocharacter_tmul (l : H →ₐc[R] LaurentPolynomial R) (s : S) (h : H) :
    l.baseChangeCocharacter S (s ⊗ₜ[R] h) =
      s • _root_.AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) (l h) := by
  simp [baseChangeCocharacter]

/-- The base change of the composite of a cocharacter with a homomorphism is the composite of the
base changes. -/
theorem baseChangeCocharacter_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (l : H →ₐc[R] LaurentPolynomial R) (f : H' →ₐc[R] H) :
    (l.comp f).baseChangeCocharacter S =
      (l.baseChangeCocharacter S).comp
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) f) :=
  coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s h ↦ by simp)

/-- After relabelling the exponents by `Multiplicative ℤ`, the coefficients of the base-changed
cocharacter at `1 ⊗ h` are the images in `S` of the coefficients of the cocharacter at `h`. -/
theorem coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : Multiplicative ℤ) :
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ
        (l.baseChangeCocharacter S (1 ⊗ₜ[R] h))).coeff n =
      algebraMap R S ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ (l h)).coeff n) := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  simp [AddMonoidAlgebra.coeff_toMultiplicativeBialgEquiv_apply,
    Finsupp.mapDomain_apply_of_injective Multiplicative.ofAdd.injective]

end BialgHom
