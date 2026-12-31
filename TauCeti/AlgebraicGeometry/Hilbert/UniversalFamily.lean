/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor.UniversalFamily

/-!
# Universal families of the Hilbert functor of points

The ideal classified by the identity of a representing scheme is the universal ideal.
Its closed subscheme is finite locally free of the given degree over the parameter scheme.
Each family is its pullback along a unique classifying morphism.

## References

* [Stacks Project, Tag 0B9A](https://stacks.math.columbia.edu/tag/0B9A).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {d : ℕ} {H : Over S}
  (e : (hilbertFunctor f d).RepresentableBy H)

/-- The projection of the universal closed subscheme to the parameter scheme. -/
def hilbertUniversalProjection :
    (e.universalIdeal (hilbertSubfunctor f d).ι).subscheme ⟶ H.left :=
  (e.universalIdeal (hilbertSubfunctor f d).ι).subschemeι ≫ pullback.fst H.hom f

/-- The universal projection is the first projection restricted to the closed subscheme. -/
theorem hilbertUniversalProjection_def : e.hilbertUniversalProjection =
    (e.universalIdeal (hilbertSubfunctor f d).ι).subschemeι ≫ pullback.fst H.hom f := (rfl)

/-- The projection of the universal closed subscheme to the original scheme. -/
def hilbertUniversalPoint :
    (e.universalIdeal (hilbertSubfunctor f d).ι).subscheme ⟶ X :=
  (e.universalIdeal (hilbertSubfunctor f d).ι).subschemeι ≫ pullback.snd H.hom f

/-- The universal point is the second projection restricted to the closed subscheme. -/
theorem hilbertUniversalPoint_def : e.hilbertUniversalPoint =
    (e.universalIdeal (hilbertSubfunctor f d).ι).subschemeι ≫ pullback.snd H.hom f := (rfl)

/-- The two projections of the universal family agree over the base. -/
theorem hilbertUniversalPoint_comp :
    e.hilbertUniversalPoint ≫ f = e.hilbertUniversalProjection ≫ H.hom := by
  simp only [hilbertUniversalPoint, hilbertUniversalProjection_def, Category.assoc,
    pullback.condition]

/-- The universal family satisfies the defining degree condition. -/
theorem isFiniteLocallyFreeOfDegree_universalIdeal :
    (e.universalIdeal (hilbertSubfunctor f d).ι).IsFiniteLocallyFreeOfDegree
      (pullback.fst H.hom f) d := by
  rw [universalIdeal_ι]
  exact (mem_hilbertSubfunctor_obj_iff f d).mp (e.homEquiv (𝟙 H)).property

instance : IsFinite e.hilbertUniversalProjection := by
  rw [hilbertUniversalProjection_def]
  exact e.isFiniteLocallyFreeOfDegree_universalIdeal.isFinite

instance : Flat e.hilbertUniversalProjection := by
  rw [hilbertUniversalProjection_def]
  exact e.isFiniteLocallyFreeOfDegree_universalIdeal.flat

instance : LocallyOfFinitePresentation e.hilbertUniversalProjection := by
  rw [hilbertUniversalProjection_def]
  exact e.isFiniteLocallyFreeOfDegree_universalIdeal.locallyOfFinitePresentation

/-- The rank of the universal projection is the degree. -/
@[simp]
theorem finrank_hilbertUniversalProjection (h : H.left) :
    e.hilbertUniversalProjection.finrank h = d := by
  rw [hilbertUniversalProjection_def]
  exact e.isFiniteLocallyFreeOfDegree_universalIdeal.finrank h

end CategoryTheory.Functor.RepresentableBy
