/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Isomorphisms of split-torus coordinate algebras

An isomorphism of the character lattices of two split tori gives an isomorphism of their coordinate
Hopf algebras. It is compatible with identities and with composition.

For every rank, lifting the finite coordinate indices to the base ring's universe identifies
the two split-torus coordinate Hopf algebras. On points, this identification reads the
coordinate tuple at the lifted indices. This is the adapter used by chosen split maximal tori.

## Main definitions

* `TauCeti.SplitTorus.characterCoordinateRingIso`: the isomorphism of coordinate Hopf algebras given
  by an isomorphism of character lattices.
* `TauCeti.SplitTorus.uliftCoordinateRingIso`: the universe lift of the coordinate indices.

## References

The construction of the universe lift follows
`TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.MaximalTorus`, using Mathlib's
`MonoidAlgebra.domCongrBialgEquiv` and `Finsupp.domCongr`.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u v

variable (R : Type u) [CommRing R]

section CharacterCoordinateRingIso

variable {σ τ ρ : Type v} [Finite σ] [Finite τ] [Finite ρ]

/-- The isomorphism of coordinate rings of split tori given by an isomorphism `φ` of their
character lattices. It sends the monomial of `χ` to the monomial of `φ χ`. -/
noncomputable def characterCoordinateRingIso (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (DiagonalizableGroup.coordinateRing R (characterGroup σ)).obj ≅
      (DiagonalizableGroup.coordinateRing R (characterGroup τ)).obj :=
  -- The unbundled character types keep instance search away from the bundled character groups.
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R
    (show Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ) from AddEquiv.toMultiplicative φ))

/-- The coordinate isomorphism of `φ` is reindexing of the group algebra along `φ`. -/
theorem hom_characterCoordinateRingIso_hom (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (characterCoordinateRingIso R φ).hom.hom =
      (MonoidAlgebra.domCongrBialgEquiv R R
        (show Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ) from
          AddEquiv.toMultiplicative φ)).toBialgHom :=
  (rfl)

/-- The coordinate isomorphism of `φ` sends the monomial of `χ` to the monomial of `φ χ`. -/
@[simp]
theorem characterCoordinateRingIso_hom_single (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ))
    (χ : Multiplicative (σ →₀ ℤ)) (a : R) :
    (characterCoordinateRingIso R φ).hom.hom (MonoidAlgebra.single χ a) =
      MonoidAlgebra.single (AddEquiv.toMultiplicative φ χ) a :=
  MonoidAlgebra.domCongrBialgEquiv_single (R := R) (AddEquiv.toMultiplicative φ) χ a

/-- The identity of the character lattice gives the identity of the coordinate ring. -/
@[simp]
theorem characterCoordinateRingIso_refl :
    characterCoordinateRingIso R (AddEquiv.refl (σ →₀ ℤ)) = Iso.refl _ := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  refine MonoidAlgebra.algHom_ext (R := R) (A := R) (M := Multiplicative (σ →₀ ℤ))
    (fun m ↦ ?_) (Subsingleton.elim _ _)
  exact characterCoordinateRingIso_hom_single R (AddEquiv.refl _) m 1

/-- Composition of isomorphisms of character lattices becomes composition of coordinate
isomorphisms. -/
theorem characterCoordinateRingIso_trans (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ))
    (ψ : (τ →₀ ℤ) ≃+ (ρ →₀ ℤ)) :
    characterCoordinateRingIso R (φ.trans ψ) =
      characterCoordinateRingIso R φ ≪≫ characterCoordinateRingIso R ψ := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  refine MonoidAlgebra.algHom_ext (R := R) (A := R) (M := Multiplicative (σ →₀ ℤ))
    (fun m ↦ ?_) (Subsingleton.elim _ _)
  exact (characterCoordinateRingIso_hom_single R (φ.trans ψ) m 1).trans
    ((congrArg (characterCoordinateRingIso R ψ).hom.hom
      (characterCoordinateRingIso_hom_single R φ m 1)).trans
        (characterCoordinateRingIso_hom_single R ψ _ 1)).symm

end CharacterCoordinateRingIso

variable (n : ℕ)

/-- Lift the coordinate indices of a rank-`n` split torus to the base ring's universe. -/
noncomputable def uliftCoordinateRingIso :
    (DiagonalizableGroup.coordinateRing R (characterGroup (Fin n))).obj ≅
      (DiagonalizableGroup.coordinateRing R (characterGroup (ULift.{u} (Fin n)))).obj :=
  -- Specify the unbundled character types so elaboration does not seek an additive
  -- structure on the bundled multiplicative character groups.
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R
    (show Multiplicative (Fin n →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin n) →₀ ℤ) from
      AddEquiv.toMultiplicative (Finsupp.domCongr (M := ℤ) Equiv.ulift.symm)))

/-- The lifted coordinate map is Mathlib's reindexing of the monoid algebra. -/
@[simp↓]
theorem uliftCoordinateRingIso_hom_apply
    (x : MonoidAlgebra R (Multiplicative (Fin n →₀ ℤ))) :
    (uliftCoordinateRingIso R n).hom.hom x =
      MonoidAlgebra.domCongr R R
        (AddEquiv.toMultiplicative
          (Finsupp.domCongr (M := ℤ) (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)))) x :=
  (rfl)

/-- Lifting split-torus coordinates reads a point's coordinate at the lifted index. -/
-- Apply before `BialgHom.mapDomain_apply` expands point precomposition.
@[simp↓]
theorem pointsMulEquiv_mapDomain_uliftCoordinateRingIso
    {A : Type v} [CommRing A] [Algebra R A]
    (q : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R] A))
    (i : Fin n) :
    pointsMulEquiv (BialgHom.mapDomain (uliftCoordinateRingIso R n).hom.hom q) i =
      pointsMulEquiv q (ULift.up i) := by
  apply Units.ext
  rw [pointsMulEquiv_apply_coe, pointsMulEquiv_apply_coe,
    BialgHom.mapDomain_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  rw [uliftCoordinateRingIso_hom_apply, MonoidAlgebra.domCongr_single]
  simp [AddEquiv.toMultiplicative_apply_apply, Finsupp.domCongr_apply]

end TauCeti.SplitTorus
