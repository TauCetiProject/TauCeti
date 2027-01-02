/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange

/-!
# The Weyl group of a chosen split maximal torus under base change

Let `T` be a chosen split maximal torus (`TauCeti.SplitMaximalTorus`) of an affine group `G` over a
ring `R` with connected spectrum. Its characters are the elements of `ℤʳ`, and they do not change
under base change to a ring `S` with connected spectrum. A point of `G` over `R` which normalizes
`T` gives a point over `S`, so the Weyl group of `T`, as a group of automorphisms of `ℤʳ`, is
contained in that of its base change. The inclusion can be strict, since there can be more
normalizing points over `S`. For a torus with a root model in a smooth group with connected fibers
it is an equality (`TauCeti.SplitMaximalTorus.RootModel.weylGroup_baseChange`).

Over a field `k`, the geometric Weyl group is that of the base change to the algebraic closure of
`k`. We describe it as a finite group of linear automorphisms of the lattice `ℤʳ`.

## Main definitions

* `TauCeti.SplitMaximalTorus.geometricWeylGroup`: the Weyl group of a split maximal torus over the
  algebraic closure of the base field, acting linearly on the character lattice.

## Main results

* `TauCeti.SplitMaximalTorus.weylGroup_le_weylGroup_baseChange`: the Weyl group of a chosen split
  maximal torus is contained in the Weyl group of its base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- **The Weyl group of a split maximal torus can only grow under base change** along a map `R → S`
of rings with connected spectra. -/
theorem weylGroup_le_weylGroup_baseChange (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] (T : SplitMaximalTorus R H r) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (T.baseChange S).coordinateMap.hom (T.baseChange S).surjective := by
  intro w hw
  have h := BialgHom.conj_mem_weylGroup_of_baseChange T.surjective (T.baseChange S).surjective
    (.refl _) (fun x ↦ by
      rw [baseChange_coordinateMap_hom_one_tmul, MonoidAlgebra.domCongr_refl, AlgEquiv.coe_refl,
        id_eq]) hw
  -- Conjugation by the identity of the characters is trivial.
  have hw' : (MulEquiv.refl _).symm.trans (MulEquiv.trans w (MulEquiv.refl _)) = w :=
    MulEquiv.ext fun x ↦ by simp
  rwa [hw'] at h

section Geometric

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- **The geometric Weyl group** of a split maximal torus over a field: the Weyl group of its base
change to the algebraic closure, acting linearly on the character lattice. -/
noncomputable def geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Subgroup ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) :=
  (BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
    (T.baseChange (AlgebraicClosure k)).surjective).comap
      (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm.toMonoidHom

/-- A linear automorphism of the character lattice is in the geometric Weyl group exactly when the
corresponding automorphism of the character group is in the Weyl group over the algebraic
closure. -/
theorem mem_geometricWeylGroup {T : SplitMaximalTorus k H r}
    {g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)} :
    g ∈ T.geometricWeylGroup ↔
      (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm g ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  Iff.rfl

/-- The geometric Weyl group of a split maximal torus is finite. -/
instance finite_geometricWeylGroup (T : SplitMaximalTorus k H r) : Finite T.geometricWeylGroup :=
  Finite.of_injective (fun g ↦ (⟨_, mem_geometricWeylGroup.mp g.property⟩ :
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective)) fun _ _ h ↦
    Subtype.ext ((mulAutMultiplicativeEquivIntLinearEquiv _).symm.injective
      (congrArg Subtype.val h))

end Geometric

end TauCeti.SplitMaximalTorus
