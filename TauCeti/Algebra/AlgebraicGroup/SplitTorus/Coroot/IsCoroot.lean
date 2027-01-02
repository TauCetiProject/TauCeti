/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CoordinateIso

/-!
# Coroots of the characters of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring, with
character lattice `X`. An additive function `β : X → ℤ`, that is, a cocharacter of `T`, is a coroot
of the character `α` if `⟨α, β⟩ = 2` and the reflection `χ ↦ χ - ⟨χ, β⟩ α` is the action on `X` of
a rational point of `G` that normalizes `T`. This is the predicate `BialgHom.IsCoroot` for the
inclusion `T → G`, and its properties, such as the uniqueness of the coroot
(`BialgHom.IsCoroot.unique`), are proved there. This file adds the behaviour under the operations on
split maximal tori.

Over a field of characteristic zero, `sl₂`-triples of root vectors give coroots
(`TauCeti.SplitMaximalTorus.exists_isCoroot_of_isSl2Triple`), and every root of a reductive group
has a coroot (`TauCeti.SplitMaximalTorus.existsUnique_isCoroot`).

The homomorphisms `𝔾ₘ → G` and the tangent vectors given by the coroots of a root datum are in
`TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.Basic`. If `G` is reductive over a field of
characteristic zero and `T` has the root datum `P`, then the coroots of `P` are coroots in the sense
of this file (`TauCeti.SplitMaximalTorus.HasRootDatum.isCoroot`).

## Main definitions

* `TauCeti.SplitMaximalTorus.IsCoroot`: the predicate.

## Main results

* `TauCeti.SplitMaximalTorus.IsCoroot.comapOfIso`, `TauCeti.SplitMaximalTorus.IsCoroot.reindex` and
  `TauCeti.SplitMaximalTorus.IsCoroot.baseChange`: transport along an isomorphism of groups, along
  an automorphism of the character lattice, and to another base ring.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.1 and §7.3.
-/

public section

open CategoryTheory TauCeti

universe u

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- An additive function `β` on the characters of a split maximal torus `T`, that is, a cocharacter
of `T`, is a **coroot** of the character `α` if `⟨α, β⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, β⟩ α` is the action of a rational point of the group on the characters of `T`. -/
abbrev IsCoroot (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ) : Prop :=
  BialgHom.IsCoroot (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom α β

variable {T : SplitMaximalTorus R H r} {α : ULift.{u} (Fin r) →₀ ℤ}
  {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}

/-- **Coroots are preserved by isomorphisms of groups.** -/
theorem IsCoroot.comapOfIso {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    (h : T.IsCoroot α β) (e : L ≅ H) : (T.comapOfIso e).IsCoroot α β := by
  rw [IsCoroot, hom_comapOfIso_coordinateMap]
  exact h.comp _

/-- **Coroots and reparametrization.** If the characters of `T` are reparametrized by `φ`, then a
coroot `β` of `α` becomes the coroot `β ∘ φ⁻¹` of `φ α`. -/
theorem IsCoroot.reindex (h : T.IsCoroot α β)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (T.reindex φ).IsCoroot (φ α) (β ∘ₗ φ.symm.toIntLinearEquiv.toLinearMap) := by
  rw [IsCoroot, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
  refine BialgHom.IsCoroot.mapDomainBialgHom_comp φ.toAddMonoidHom ?_
  convert h
  exact LinearMap.ext fun χ ↦ by simp

/-- **Coroots are stable under base change.** -/
theorem IsCoroot.baseChange (S : Type u) [CommRing S] [Algebra R S] (h : T.IsCoroot α β) :
    (T.baseChange S).IsCoroot α β := by
  rw [IsCoroot, hom_baseChange_coordinateMap]
  exact h.monoidAlgebraBaseChange S

end TauCeti.SplitMaximalTorus
