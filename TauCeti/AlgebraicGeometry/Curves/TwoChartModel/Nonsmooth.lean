/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Nonsmooth
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve

/-!
# Nonsmooth places on a regular model when the genus drops

For a function field with exact constants, a drop in genus under an algebraic extension of
constants supplies a place whose closed point on the regular proper
model is not smooth. The conclusion uses the existing point–place dictionary, so this place
can be used with the equivariance and orbit-transport results for the model.

A nonsmooth point of a separably generated curve belongs to the exceptional closed locus
used in the study of automorphism groups. The existence result here needs no separable
generation: it produces an exceptional place whenever the genus drops.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §3, p. 5.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
  {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {E : Type*} [Field E] [Algebra K E] [Algebra F E] [Algebra k E]
  [IsScalarTower k K E] [IsScalarTower k F E]

/-- If the genus drops under an algebraic extension of constants, some place has a nonsmooth
closed point on the regular proper model. Exactness of the constants suffices; the place need
not be rational, and `F / k` need not be separably generated. -/
theorem exists_place_notMem_smoothLocus_of_genus_lt (hxt : Transcendental k x)
    (hk : IsIntegrallyClosedIn k F) (h : constantCompositum F K E = ⊤)
    (hlt : genus K E < genus k F) :
    ∃ P : Place k F, ((equivPlace (hF := hF) (hx := hx) hxt).symm P : twoChartModel hF hx) ∉
      (twoChartModel hF hx ↘ Spec (.of k)).smoothLocus := by
  have := isCurveOver (hF := hF) (hx := hx) hxt
  obtain ⟨p, hp⟩ :=
    (twoChartModel hF hx).exists_codimensionOnePoint_notMem_smoothLocus_of_genus_lt
      (functionFieldEquiv hxt).symm hk h hlt
  exact ⟨equivPlace hxt p, by simpa only [Equiv.symm_apply_apply] using hp⟩

end TauCeti.AlgebraicGeometry.twoChartModel
