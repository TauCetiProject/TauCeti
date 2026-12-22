/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor.Diagonal

/-!
# The diagonal of the Hilbert functor of points

Equality of two Hilbert families is cut out by the equality locus of their underlying
finite locally free subschemes. The diagonal is therefore representable by closed
immersions, and every representing scheme is separated over the base.

## References

* [The Stacks Project, Lemma 44.2.4](https://stacks.math.columbia.edu/tag/0B98).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

variable {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ)

/-- The diagonal of the degree-`d` Hilbert functor is representable by closed immersions
over the base. -/
theorem relative_isClosedImmersion_diag_hilbertFunctor :
    MorphismProperty.relative yoneda
      (MorphismProperty.inverseImage (@IsClosedImmersion : MorphismProperty Scheme.{u})
        (Over.forget S)) (diag (hilbertFunctor f d)) := by
  refine relative_isClosedImmersion_diag_of_mono_baseChangeIdealSheafFunctor f _
    (hilbertSubfunctor f d).ι (fun T I ↦ ?_)
  have hI := (mem_hilbertSubfunctor_obj_iff f d).mp I.property
  exact ⟨hI.isFinite, hI.flat, hI.locallyOfFinitePresentation⟩

/-- A scheme representing the degree-`d` Hilbert functor is separated over the base. -/
theorem isSeparated_of_representableBy_hilbertFunctor {H : Over S}
    (e : (hilbertFunctor f d).RepresentableBy H) : IsSeparated H.hom :=
  isSeparated_of_representableBy_of_relative_diag
    (relative_isClosedImmersion_diag_hilbertFunctor f d) e

end TauCeti.AlgebraicGeometry.Hilbert
