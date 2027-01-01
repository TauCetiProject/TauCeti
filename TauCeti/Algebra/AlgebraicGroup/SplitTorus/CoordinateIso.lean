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
Hopf algebras. It is compatible with identities, composition and inverses.

For every rank, lifting the finite coordinate indices to the base ring's universe identifies
the two split-torus coordinate Hopf algebras. On points, this identification reads the
coordinate tuple at the lifted indices. This is the adapter used by chosen split maximal tori.

## Main definitions

* `TauCeti.SplitTorus.characterCoordinateRingIso`: the isomorphism of coordinate Hopf algebras given
  by an isomorphism of character lattices. Over a nontrivial ring it determines that isomorphism
  (`TauCeti.SplitTorus.characterCoordinateRingIso_injective`), and over a ring with connected prime
  spectrum every isomorphism arises in this way
  (`TauCeti.SplitTorus.characterCoordinateRingIso_surjective`).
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
character lattices. It sends the monomial of `χ` to the monomial of `φ χ`. It is the value of
`DiagonalizableGroup.coordinateRingIso` at the multiplicative form of `φ`. -/
noncomputable def characterCoordinateRingIso (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (DiagonalizableGroup.coordinateRing R (characterGroup σ)).obj ≅
      (DiagonalizableGroup.coordinateRing R (characterGroup τ)).obj :=
  -- The unbundled character types keep instance search away from the bundled character groups.
  DiagonalizableGroup.coordinateRingIso R (G := characterGroup σ) (G' := characterGroup τ)
    (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ))

/-- The coordinate isomorphism of `φ` is the coordinate map of the homomorphism of character groups
underlying `φ`. -/
-- Not a `simp` lemma: it would rewrite the left side of `characterCoordinateRingIso_hom_single`.
theorem characterCoordinateRingIso_hom (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (characterCoordinateRingIso R φ).hom =
      (DiagonalizableGroup.coordinateMap R (FGCommGrpCat.ofHom
        (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) →* Multiplicative (τ →₀ ℤ)) :
          characterGroup σ ⟶ characterGroup τ)).hom :=
  DiagonalizableGroup.coordinateRingIso_hom R (G := characterGroup σ) (G' := characterGroup τ)
    (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ))

/-- The coordinate isomorphism of `φ` sends the monomial of `χ` to the monomial of `φ χ`. -/
@[simp]
theorem characterCoordinateRingIso_hom_single (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ))
    (χ : Multiplicative (σ →₀ ℤ)) (a : R) :
    (characterCoordinateRingIso R φ).hom.hom (MonoidAlgebra.single χ a) =
      MonoidAlgebra.single (AddEquiv.toMultiplicative φ χ) a :=
  DiagonalizableGroup.coordinateRingIso_hom_single R
    (G := characterGroup σ) (G' := characterGroup τ)
    (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ)) χ a

/-- Over a nontrivial ring, an isomorphism of character lattices is determined by its coordinate
isomorphism. -/
theorem characterCoordinateRingIso_injective [Nontrivial R] :
    Function.Injective (characterCoordinateRingIso (σ := σ) (τ := τ) R) :=
  (DiagonalizableGroup.coordinateRingIso_injective R
    (G := characterGroup σ) (G' := characterGroup τ)).comp AddEquiv.toMultiplicative.injective

/-- Over a nontrivial ring, two coordinate isomorphisms given by isomorphisms of character lattices
are equal exactly when the lattice isomorphisms are. -/
@[simp]
theorem characterCoordinateRingIso_inj [Nontrivial R] {φ ψ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)} :
    characterCoordinateRingIso R φ = characterCoordinateRingIso R ψ ↔ φ = ψ :=
  (characterCoordinateRingIso_injective R).eq_iff

/-- Over a ring with connected prime spectrum, every isomorphism of the coordinate Hopf algebras of
split tori is given by an isomorphism of character lattices. -/
theorem characterCoordinateRingIso_surjective [ConnectedSpace (PrimeSpectrum R)] :
    Function.Surjective (characterCoordinateRingIso (σ := σ) (τ := τ) R) :=
  (DiagonalizableGroup.coordinateRingIso_surjective R
    (G := characterGroup σ) (G' := characterGroup τ)).comp AddEquiv.toMultiplicative.surjective

/-- The coordinate isomorphism of `φ` is reindexing of the group algebra along `φ`. -/
theorem hom_characterCoordinateRingIso_hom (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (characterCoordinateRingIso R φ).hom.hom =
      (MonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.toMultiplicative φ)).toBialgHom := by
  refine MonoidAlgebra.bialgHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
  rw [BialgEquiv.coe_toBialgHom,
    MonoidAlgebra.domCongrBialgEquiv_single]
  exact characterCoordinateRingIso_hom_single R φ χ 1

/-- The identity of the character lattice gives the identity of the coordinate ring. -/
@[simp]
theorem characterCoordinateRingIso_refl :
    characterCoordinateRingIso R (AddEquiv.refl (σ →₀ ℤ)) = Iso.refl _ :=
  -- `AddEquiv.toMultiplicative` sends the identity to the identity by definition.
  DiagonalizableGroup.coordinateRingIso_refl R (G := characterGroup σ)

/-- Composition of isomorphisms of character lattices becomes composition of coordinate
isomorphisms. -/
theorem characterCoordinateRingIso_trans (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ))
    (ψ : (τ →₀ ℤ) ≃+ (ρ →₀ ℤ)) :
    characterCoordinateRingIso R (φ.trans ψ) =
      characterCoordinateRingIso R φ ≪≫ characterCoordinateRingIso R ψ :=
  -- `AddEquiv.toMultiplicative` commutes with composition by definition.
  DiagonalizableGroup.coordinateRingIso_trans R (G := characterGroup σ) (G' := characterGroup τ)
    (G'' := characterGroup ρ)
    (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ))
    (AddEquiv.toMultiplicative ψ : Multiplicative (τ →₀ ℤ) ≃* Multiplicative (ρ →₀ ℤ))

/-- The inverse of the coordinate isomorphism of `φ` is the coordinate isomorphism of the inverse
of `φ`. -/
@[simp]
theorem characterCoordinateRingIso_symm (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ)) :
    (characterCoordinateRingIso R φ).symm = characterCoordinateRingIso R φ.symm :=
  -- `AddEquiv.toMultiplicative` commutes with inverses by definition.
  DiagonalizableGroup.coordinateRingIso_symm R (G := characterGroup σ) (G' := characterGroup τ)
    (AddEquiv.toMultiplicative φ : Multiplicative (σ →₀ ℤ) ≃* Multiplicative (τ →₀ ℤ))

/-- The inverse of the coordinate isomorphism of `φ` sends the monomial of `χ` to the monomial of
`φ.symm χ`. -/
@[simp]
theorem characterCoordinateRingIso_inv_single (φ : (σ →₀ ℤ) ≃+ (τ →₀ ℤ))
    (χ : Multiplicative (τ →₀ ℤ)) (a : R) :
    (characterCoordinateRingIso R φ).inv.hom (MonoidAlgebra.single χ a) =
      MonoidAlgebra.single (AddEquiv.toMultiplicative φ.symm χ) a := by
  rw [← Iso.symm_hom, characterCoordinateRingIso_symm]
  exact characterCoordinateRingIso_hom_single R φ.symm χ a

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
