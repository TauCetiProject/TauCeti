/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion

/-!
# Restriction of a cocharacter to the roots of unity

Let `G = Spec H` be an affine group over a commutative ring `R`, and let `l` be the coordinate map
of a cocharacter `𝔾ₘ → G`. For a natural number `n`, this file defines the restriction of the
cocharacter to the subgroup `μ_n` of `𝔾ₘ`. Its value at an `n`th root of unity is the value of the
cocharacter. It is determined by a single point of `G`, the value of the cocharacter at the
tautological root of unity, which is the generator of the group algebra `R[ℤ/n]` of functions on
`μ_n`.

A cocharacter of a diagonalizable group `D(X)` is a homomorphism `X → ℤ`, and its restriction to
`μ_n` is given by the reduction `X → ℤ/n`.

## Main definitions

* `BialgHom.restrictToRootsOfUnityGroup`: the coordinate map of the restriction to `μ_n`.

## Main results

* `BialgHom.mapDomain_restrictToRootsOfUnityGroup`: the values at the roots of unity.
* `BialgHom.toConv_restrictToRootsOfUnityGroup`: the restriction is the value of the cocharacter
  at the tautological root of unity.
* `BialgHom.restrictToRootsOfUnityGroup_eq_iff`: two cocharacters have the same restriction exactly
  when their values at the tautological root of unity are equal.
* `BialgHom.restrictToRootsOfUnityGroup_cocharacter`: the case of a cocharacter of a diagonalizable
  group.
-/

public section

open WithConv TauCeti TauCeti.RootsOfUnityGroup

namespace BialgHom

section Semiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The coordinate map of the restriction to `μ_n` of a cocharacter with coordinate map `l`. -/
noncomputable def restrictToRootsOfUnityGroup (n : ℕ) (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  (MonoidAlgebra.mapDomainBialgHom R (toMultiplicativeZMod n)).comp
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)

/-- The definition of `restrictToRootsOfUnityGroup`: compose with the coordinate map of
`μ_n → 𝔾ₘ`. -/
theorem restrictToRootsOfUnityGroup_def (n : ℕ) (l : H →ₐc[R] LaurentPolynomial R) :
    l.restrictToRootsOfUnityGroup n =
      (MonoidAlgebra.mapDomainBialgHom R (toMultiplicativeZMod n)).comp
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l) :=
  (rfl)

/-- Restriction to `μ_n` commutes with composition with a homomorphism `G → G'`. -/
theorem restrictToRootsOfUnityGroup_comp {H' : Type*} [Semiring H'] [Bialgebra R H'] (n : ℕ)
    (l : H →ₐc[R] LaurentPolynomial R) (f : H' →ₐc[R] H) :
    (l.comp f).restrictToRootsOfUnityGroup n = (l.restrictToRootsOfUnityGroup n).comp f := by
  simp only [restrictToRootsOfUnityGroup_def, comp_assoc]

/-- **The restriction to `μ_n` is the value of the cocharacter at the tautological root of unity**,
the generator of the group algebra of `ℤ/n`. -/
theorem toConv_restrictToRootsOfUnityGroup (n : ℕ) (l : H →ₐc[R] LaurentPolynomial R) :
    toConv (l.restrictToRootsOfUnityGroup n).toAlgHom = Cocharacter.pointsHom _ l
      ((MonoidAlgebra.of R (Multiplicative (ZMod n))).toHomUnits (generator n)) := by
  have h : ((MonoidAlgebra.mapDomainBialgHom R (toMultiplicativeZMod n)).comp
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom).toAlgHom =
        laurentEval ((MonoidAlgebra.of R (Multiplicative (ZMod n))).toHomUnits (generator n)) :=
    laurentEval_unique _ _ (by simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T])
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply, ofConv_toConv, ← h]
  -- Both sides are the same composite of three algebra homomorphisms, up to associativity.
  rfl

/-- Two cocharacters have the same restriction to `μ_n` exactly when their values at the
tautological root of unity are equal. -/
theorem restrictToRootsOfUnityGroup_eq_iff {n : ℕ} {l l' : H →ₐc[R] LaurentPolynomial R} :
    l.restrictToRootsOfUnityGroup n = l'.restrictToRootsOfUnityGroup n ↔
      Cocharacter.pointsHom _ l
          ((MonoidAlgebra.of R (Multiplicative (ZMod n))).toHomUnits (generator n)) =
        Cocharacter.pointsHom _ l'
          ((MonoidAlgebra.of R (Multiplicative (ZMod n))).toHomUnits (generator n)) := by
  simp only [← toConv_restrictToRootsOfUnityGroup, toConv_injective.eq_iff,
    BialgHom.coe_toAlgHom_injective.eq_iff]

/-- **The restriction of a cocharacter to `μ_n` has the same values as the cocharacter** at the
`n`th roots of unity. -/
@[simp high] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_restrictToRootsOfUnityGroup {A : Type*} [CommSemiring A] [Algebra R A] (n : ℕ)
    (l : H →ₐc[R] LaurentPolynomial R) (ζ : rootsOfUnity n A) :
    BialgHom.mapDomain (l.restrictToRootsOfUnityGroup n)
        ((RootsOfUnityGroup.pointsMulEquiv n).symm ζ) =
      Cocharacter.pointsHom A l ζ := by
  have h := congrArg (AlgHom.mapValue ((RootsOfUnityGroup.pointsMulEquiv (R := R) n).symm ζ).ofConv)
    (l.toConv_restrictToRootsOfUnityGroup n)
  rw [Cocharacter.mapValue_pointsHom] at h
  convert h using 2
  · simp [BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  · exact Units.ext (by simp)

end Semiring

variable {R H X : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [CommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R X)

/-- The restriction to `μ_n` of the cocharacter of `D(X)` given by `ψ : X → ℤ` is given by the
reduction of `ψ` modulo `n`. -/
theorem restrictToRootsOfUnityGroup_cocharacter (n : ℕ) (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).restrictToRootsOfUnityGroup n =
      (MonoidAlgebra.mapDomainBialgHom R ((toMultiplicativeZMod n).comp ψ)).comp π := by
  rw [restrictToRootsOfUnityGroup_def, toMultiplicativeBialgEquiv_comp_cocharacter, ← comp_assoc,
    MonoidAlgebra.mapDomainBialgHom_comp]

end BialgHom
