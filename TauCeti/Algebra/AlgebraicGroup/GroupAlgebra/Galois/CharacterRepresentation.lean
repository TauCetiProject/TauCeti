/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Torus
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.GeometricCharacter

/-!
# The Galois module of characters of a descended group algebra

Let `L/k` be a finite Galois extension and let `ρ` be a representation of
`Gal(L/k)` on a finitely generated abelian group.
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
variable [AddCommGroup V] [Module.Finite ℤ V]
variable [FiniteDimensional k L] [IsGalois k L]
variable [Algebra L (AlgebraicClosure k)] [IsScalarTower k L (AlgebraicClosure k)]

/-- The geometric character representation of the Hopf algebra descended along `ρ` is the
inflation of `ρ` along the restriction `r` of absolute Galois automorphisms to `L`. -/
noncomputable def geometricCharacterRepresentationDescendedIso
    (ρ : Representation ℤ Gal(L/k) V) (r : Field.absoluteGaloisGroup k →* Gal(L/k))
    (hr : ∀ σ a, AlgEquiv.toAlgHom σ (algebraMap L (AlgebraicClosure k) a) =
      algebraMap L (AlgebraicClosure k) (r σ a)) :
    CommHopfAlgCat.geometricCharacterRepresentation (descendedCoordinateRing ρ).obj ≅
      Rep.of (ρ.comp r) :=
  let e : CommHopfAlgCat.additiveCharacterGroup (descendedCoordinateRing ρ).obj ≃ₗ[ℤ] V :=
    ((groupAlgebraInvariantsGeometricCharacterEquiv
      (K := AlgebraicClosure k) ρ).toAdditive.trans
        (AddEquiv.additiveMultiplicative V)).toIntLinearEquiv
  Rep.mkIso <| Representation.Equiv.mk e fun σ ↦ by
    ext x
    -- `e` sends an additive character to the exponent of the underlying multiplicative character.
    have he (y : CommHopfAlgCat.additiveCharacterGroup (descendedCoordinateRing ρ).obj) :
        e y = (groupAlgebraInvariantsGeometricCharacterEquiv
          (K := AlgebraicClosure k) ρ y.toMul).toAdd :=
      rfl
    refine (congrArg e (CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply
      (descendedCoordinateRing ρ).obj σ x)).trans ?_
    -- Unfold the composites and the inflation, so that `he` applies to both sides.
    change e (σ • x) = ρ (r σ) (e x)
    rw [he, he]
    -- `toMul (σ • x)` is `σ • toMul x` (`toMul_smul`), where `σ` acts on the group-like element
    -- of `AlgebraicClosure k ⊗[k] groupAlgebraInvariants ρ` underlying the geometric character.
    exact congrArg Multiplicative.toAdd <| groupAlgebraInvariantsGeometricCharacterEquiv_smul
      (K := AlgebraicClosure k) ρ σ (r σ) (hr σ) x.toMul

/-- The isomorphism `geometricCharacterRepresentationDescendedIso` sends a geometric character to
its exponent. -/
@[simp]
theorem geometricCharacterRepresentationDescendedIso_hom_apply
    (ρ : Representation ℤ Gal(L/k) V) (r : Field.absoluteGaloisGroup k →* Gal(L/k))
    (hr : ∀ σ a, AlgEquiv.toAlgHom σ (algebraMap L (AlgebraicClosure k) a) =
      algebraMap L (AlgebraicClosure k) (r σ a))
    (x : CommHopfAlgCat.additiveCharacterGroup (descendedCoordinateRing ρ).obj) :
    (geometricCharacterRepresentationDescendedIso ρ r hr).hom.hom x =
      (groupAlgebraInvariantsGeometricCharacterEquiv
        (K := AlgebraicClosure k) ρ x.toMul).toAdd :=
  (rfl)

/-- The inverse of `geometricCharacterRepresentationDescendedIso` sends an exponent to the
geometric character with that exponent. -/
@[simp]
theorem geometricCharacterRepresentationDescendedIso_inv_apply
    (ρ : Representation ℤ Gal(L/k) V) (r : Field.absoluteGaloisGroup k →* Gal(L/k))
    (hr : ∀ σ a, AlgEquiv.toAlgHom σ (algebraMap L (AlgebraicClosure k) a) =
      algebraMap L (AlgebraicClosure k) (r σ a))
    (v : V) :
    (geometricCharacterRepresentationDescendedIso ρ r hr).inv.hom v =
      Additive.ofMul ((groupAlgebraInvariantsGeometricCharacterEquiv
        (K := AlgebraicClosure k) ρ).symm (Multiplicative.ofAdd v)) :=
  (rfl)

end TauCeti.GaloisDescent
