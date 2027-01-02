/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange

/-!
# The normalizer and the Weyl group of a chosen split maximal torus

Let `T` be a chosen split maximal torus (`TauCeti.SplitMaximalTorus`) of an affine group `G` over a
ring `R`. The rational points of its normalizer, which `BialgHom.normalizerPoints` defines from the
coordinate map of `T`, are the stabilizer of the defining ideal of `T` under conjugation.

Suppose that `R` has connected spectrum. The characters of `T` are the elements of `ℤʳ`, and they do
not change under base change to a ring `S` with connected spectrum. A point of `G` over `R` which
normalizes `T` gives a point over `S`, so the Weyl group of `T`, as a group of automorphisms of
`ℤʳ`, is contained in that of its base change. The inclusion can be strict, since there can be more
normalizing points over `S`. For a torus with a root model in a smooth group with connected fibers
it is an equality (`TauCeti.SplitMaximalTorus.RootModel.weylGroup_baseChange`).

## Main results

* `TauCeti.SplitMaximalTorus.mem_normalizerPoints_iff`: the rational points of the normalizer of `T`
  are the stabilizer of its defining ideal.
* `TauCeti.SplitMaximalTorus.weylGroup_le_weylGroup_baseChange`: the Weyl group of a chosen split
  maximal torus is contained in the Weyl group of its base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-- The rational points of the normalizer of a split maximal torus are the stabilizer of its
defining ideal for the conjugation action on Hopf ideals. -/
theorem mem_normalizerPoints_iff (T : SplitMaximalTorus R H r) {n : WithConv (H →ₐ[R] R)} :
    n ∈ BialgHom.normalizerPoints T.coordinateMap.hom T.surjective ↔
      n ∈ MulAction.stabilizer (WithConv (H →ₐ[R] R)) T.definingIdeal := by
  rw [BialgHom.mem_normalizerPoints, HopfIdeal.mem_stabilizer_iff_conjugate_eq_self,
    definingIdeal_eq_kerOfSurjective]

/-- **The Weyl group of a split maximal torus can only grow under base change** along a map `R → S`
of rings with connected spectra. -/
theorem weylGroup_le_weylGroup_baseChange [ConnectedSpace (PrimeSpectrum R)]
    (S : Type u) [CommRing S] [Algebra R S]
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

end TauCeti.SplitMaximalTorus
