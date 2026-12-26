/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.GeometricCharacter

/-!
# The Galois module of characters of a descended group algebra

Let `L/k` be a finite Galois extension and let `ρ` be a representation of
`Gal(L/k)` on an abelian group.
The group algebra over `L` descends along `ρ` to a Hopf algebra over `k`. This file identifies its
geometric characters, with their action of the absolute Galois group of `k`, with the inflation
of `ρ` along the restriction to `L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti.GaloisDescent

universe u

variable {k L V : Type u} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V]
variable [FiniteDimensional k L] [IsGalois k L]
variable [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)]

/-- The geometric character representation of the Hopf algebra descended along `ρ` is the
inflation of `ρ` along the restriction of absolute Galois automorphisms to `L`. -/
noncomputable def geometricCharacterRepresentationDescendedIso
    (ρ : Representation ℤ Gal(L/k) V) :
    CommHopfAlgCat.geometricCharacterRepresentation
        (_root_.CommHopfAlgCat.of k (groupAlgebraInvariants ρ)) ≅
      Rep.of (ρ.comp (AlgEquiv.restrictNormalHom L :
        Field.absoluteGaloisGroup k →* Gal(L/k))) :=
  let e : CommHopfAlgCat.additiveCharacterGroup
      (_root_.CommHopfAlgCat.of k (groupAlgebraInvariants ρ)) ≃ₗ[ℤ] V :=
    ((groupAlgebraInvariantsGeometricCharacterEquiv
      (K := AlgebraicClosure k) ρ).toAdditive.trans
        (AddEquiv.additiveMultiplicative V)).toIntLinearEquiv
  Rep.mkIso <| Representation.Equiv.mk e fun σ ↦ by
    ext x
    -- `e` sends an additive character to the exponent of the underlying multiplicative character.
    have he (y : CommHopfAlgCat.additiveCharacterGroup
        (_root_.CommHopfAlgCat.of k (groupAlgebraInvariants ρ))) :
        e y = (groupAlgebraInvariantsGeometricCharacterEquiv
          (K := AlgebraicClosure k) ρ y.toMul).toAdd :=
      rfl
    refine (congrArg e (CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply
      (_root_.CommHopfAlgCat.of k (groupAlgebraInvariants ρ)) σ x)).trans ?_
    -- Unfold the composites and the inflation, so that `he` applies to both sides.
    change e (σ • x) = ρ (AlgEquiv.restrictNormalHom L σ) (e x)
    rw [he, he]
    -- `toMul (σ • x)` is `σ • toMul x` (`toMul_smul`), where `σ` acts on the group-like element
    -- of `AlgebraicClosure k ⊗[k] groupAlgebraInvariants ρ` underlying the geometric character.
    exact congrArg Multiplicative.toAdd <| groupAlgebraInvariantsGeometricCharacterEquiv_smul
      (K := AlgebraicClosure k) ρ σ (AlgEquiv.restrictNormalHom L σ)
      (fun a ↦ (AlgEquiv.restrictNormal_commutes σ L a).symm) x.toMul

/-- The isomorphism `geometricCharacterRepresentationDescendedIso` sends a geometric character to
its exponent. -/
@[simp]
theorem geometricCharacterRepresentationDescendedIso_hom_apply
    (ρ : Representation ℤ Gal(L/k) V)
    (x : CommHopfAlgCat.additiveCharacterGroup
      (_root_.CommHopfAlgCat.of k (groupAlgebraInvariants ρ))) :
    (geometricCharacterRepresentationDescendedIso ρ).hom.hom x =
      (groupAlgebraInvariantsGeometricCharacterEquiv
        (K := AlgebraicClosure k) ρ x.toMul).toAdd :=
  (rfl)

/-- The inverse of `geometricCharacterRepresentationDescendedIso` sends an exponent to the
geometric character with that exponent. -/
@[simp]
theorem geometricCharacterRepresentationDescendedIso_inv_apply
    (ρ : Representation ℤ Gal(L/k) V) (v : V) :
    (geometricCharacterRepresentationDescendedIso ρ).inv.hom v =
      Additive.ofMul ((groupAlgebraInvariantsGeometricCharacterEquiv
        (K := AlgebraicClosure k) ρ).symm (Multiplicative.ofAdd v)) :=
  (rfl)

end TauCeti.GaloisDescent
