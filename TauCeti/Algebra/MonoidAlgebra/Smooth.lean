/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.Algebra.MonoidAlgebra.Etale
public import TauCeti.Algebra.MonoidAlgebra.MixedPolynomial
public import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smoothness of monoid algebras

## Finite commutative group algebras

Over a field, the group algebra of a finite commutative group is smooth precisely when the
group order is invertible in the field. The forward direction uses reducedness of a smooth
algebra: in the defining characteristic, Cauchy's theorem supplies a nontrivial torsion
element, whose difference from the identity is nilpotent in the group algebra. The reverse
direction uses étaleness of group algebras of invertible order.

This criterion detects smoothness of finite diagonalizable groups, including the roots-of-unity
group schemes.

## Mixed polynomial and Laurent monoid algebras

For types `α` and `β`, the monoid algebra `R[(α →₀ ℕ) × (β →₀ ℤ)]` is the mixed polynomial and
Laurent-polynomial algebra `R[x_a, y_b^{±1}]`. Inverting the product `∏ b, y_b` in the polynomial
algebra `R[x_a, y_b]` identifies `R[(α →₀ ℕ) × (β →₀ ℤ)]` as the localization away from that
monomial when `β` is finite. Consequently:

* the coordinate map `MvPolynomial (α ⊕ β) R →+* R[(α →₀ ℕ) × (β →₀ ℤ)]` is étale whenever `β` is
  finite;
* `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β`
  over `R` whenever `α` and `β` are finite.

These are the algebraic coordinates of the affine chart of a regular toric cone.

## Main declarations

* `TauCeti.MonoidAlgebra.smooth_iff_isUnit_card`: a finite commutative group algebra over a
  field is smooth if and only if the group order is invertible.
* `TauCeti.AddMonoidAlgebra.etale_mvPolynomialToProdInt`: the coordinate map is étale when `β` is
  finite.
* `TauCeti.AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int`:
  `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension `Nat.card α + Nat.card β` over
  `R` when `α` and `β` are finite.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

namespace TauCeti.MonoidAlgebra

variable (k G : Type*) [Field k] [CommGroup G] [Finite G]

/-- A finite commutative group algebra over a field is smooth if and only if the order of the
group is invertible in the field. -/
@[simp]
theorem smooth_iff_isUnit_card :
    Algebra.Smooth k (MonoidAlgebra k G) ↔ IsUnit (Nat.card G : k) := by
  refine ⟨fun hs => ?_, fun h => ?_⟩
  · by_contra h
    apply not_isReduced_monoidAlgebra_of_not_isUnit_card k G h
    let _ : Algebra.Smooth k (MonoidAlgebra k G) := hs
    exact isReduced_of_smooth k (MonoidAlgebra k G)
  · let _ : Algebra.Etale k (MonoidAlgebra k G) := etale_of_isUnit_card k G h
    infer_instance

end TauCeti.MonoidAlgebra

namespace TauCeti

open _root_.AddMonoidAlgebra

open scoped BigOperators

section Smooth

variable (α β R : Type*) [CommRing R]

/-- When `β` is finite, `mvPolynomialToProdInt` is an étale ring homomorphism. -/
theorem AddMonoidAlgebra.etale_mvPolynomialToProdInt [Finite β] :
    (AddMonoidAlgebra.mvPolynomialToProdInt α β R).toRingHom.Etale := by
  have := Fintype.ofFinite β
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have hloc : (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).Etale :=
    Algebra.Etale.of_isLocalizationAway (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have he : (domCongr R R (Finsupp.sumFinsuppAddEquivProdFinsupp (α := α) (β := β) (M := ℕ)) :
      MvPolynomial (α ⊕ β) R →+* _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))).Etale :=
    RingHom.Etale.of_bijective (domCongr R R _).bijective
  rw [AddMonoidAlgebra.mvPolynomialToProdInt_eq_comp]
  exact RingHom.Etale.stableUnderComposition _ _ he hloc

/-- When `α` and `β` are finite, `R[(α →₀ ℕ) × (β →₀ ℤ)]` is standard smooth of relative dimension
`Nat.card α + Nat.card β` over `R`. -/
theorem AddMonoidAlgebra.isStandardSmoothOfRelativeDimension_prod_nat_int [Finite α] [Finite β] :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) := by
  have := Fintype.ofFinite β
  let e : MvPolynomial (α ⊕ β) R ≃ₐ[R] _root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)) :=
    domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (MvPolynomial (α ⊕ β) R) := by
    rw [← Nat.card_sum]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (α ⊕ β)
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card α + Nat.card β) R
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := Nat.card α + Nat.card β) e
  let := (mapDomainRingHom R (AddMonoidAlgebra.prodNatToInt α β)).toAlgebra
  have := AddMonoidAlgebra.isLocalization_away_mapDomainRingHom_prodNatToInt α β R
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (single (0, ∑ b : β, Finsupp.single b 1) (1 : R))
  have : IsScalarTower R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
      (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ))) :=
    IsScalarTower.of_algHom (mapDomainAlgHom R R (AddMonoidAlgebra.prodNatToInt α β))
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := Nat.card α + Nat.card β)
    (m := 0) R (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℕ)))
    (_root_.AddMonoidAlgebra R ((α →₀ ℕ) × (β →₀ ℤ)))

end Smooth

end TauCeti
