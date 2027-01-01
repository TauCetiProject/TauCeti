/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import TauCeti.AlgebraicGeometry.Hilbert.Representability
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.FiniteSet

/-!
# Representability of the Hilbert functor of points from a relatively ample class

Let `f : X ⟶ S` be a morphism locally of finite type with a relatively ample line-bundle class.
Such a morphism is separated, and over an affine open of `S` a power of the ample class immerses
`X` into projective space, so a finite set of points in a fibre of `f` has a common affine
neighborhood (`LineBundleClass.IsRelativelyAmple.exists_isAffineOpen_superset`). The affine Hilbert
charts therefore cover, and the functor of finite locally free closed subschemes of degree `d` is
representable for every `d`, over an arbitrary base scheme
(`Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple`). On a proper morphism, smooth of
relative dimension one, this functor is the functor of relative effective Cartier divisors of degree
`d`, which is therefore representable as well
(`isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_isRelativelyAmple`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.2.
* N. Nitsure, *Construction of Hilbert and Quot schemes*, in *FGA Explained*.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f] {a : LineBundleClass X}

/-- **Hilbert schemes of points of a family with a relatively ample class.** If a morphism locally
of finite type has a relatively ample line-bundle class, its functor of finite locally free closed
subschemes of degree `d` is representable for every `d`. The base is arbitrary. -/
theorem Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple (ha : a.IsRelativelyAmple f)
    (d : ℕ) : (hilbertFunctor f d).IsRepresentable :=
  have := ha.isSeparated
  isRepresentable_hilbertFunctor_of_forall_subset_affineOpens f d fun s _ hA hAs _ ↦
    have ⟨_, hV, hsV, _⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
    have ⟨U, hU, hAU, _⟩ := ha.exists_isAffineOpen_superset hV hA
      (hAs.trans (Set.preimage_mono (Set.singleton_subset_iff.mpr hsV))) (W := ⊤)
      (Set.subset_univ _)
    ⟨⟨U, hU⟩, hAU⟩

omit [LocallyOfFiniteType f] in
/-- **Divisors on a family of curves with a relatively ample class.** Let `f` be a proper morphism,
smooth of relative dimension one, over an arbitrary scheme. If `f` has a relatively ample
line-bundle class, its functor of relative effective Cartier divisors of degree `d` is representable
for every `d`. The fibres need not be connected. -/
theorem isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_isRelativelyAmple
    [IsProper f] [SmoothOfRelativeDimension 1 f] (ha : a.IsRelativelyAmple f) (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.IsRepresentable :=
  have := Hilbert.isRepresentable_hilbertFunctor_of_isRelativelyAmple ha d
  isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)

end TauCeti.AlgebraicGeometry
