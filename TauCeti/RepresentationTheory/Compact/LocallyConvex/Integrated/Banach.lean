/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Integrated
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Basic

/-!
# The integrated operator of a Banach representation

Let `π` be a representation of a compact group `G` on a Banach space `V` over `ℝ` or `ℂ` whose
action `(g, v) ↦ π g v` is jointly continuous. A strongly continuous representation, one whose
orbits `g ↦ π g v` are continuous, has this property by the Banach–Steinhaus theorem
(`ContRepresentation.continuous_prod_of_continuous_apply`), even though `g ↦ π g` need not be
continuous in the operator norm. The locally convex integrated operator
`ContRepresentation.locallyConvexIntegratedOperator` of a continuous function `f` on `G` is then
given by the Bochner integral

`π(f) v = ∫ g, f g • π g v ∂(haarProb G)`,

and when `π` is continuous in the operator norm it is `ContRepresentation.integratedOperator`.

## Main results

* `ContRepresentation.locallyConvexIntegratedOperator_apply_eq_integral`: on a Banach space,
  `π(f) v` is the Bochner integral of the weighted orbit.
* `ContRepresentation.locallyConvexIntegratedOperator_eq_integratedOperator`: for an operator-norm
  continuous representation, `π(f)` is `integratedOperator`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §4.1.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace ContRepresentation

variable {k G V : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [CompleteSpace V]
  (π : ContRepresentation k G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2)

/-- On a Banach space the integrated operator is the Bochner integral of the weighted orbit. -/
theorem locallyConvexIntegratedOperator_apply_eq_integral (f : C(G, k)) (v : V) :
    locallyConvexIntegratedOperator π hπ f v = ∫ g, f g • π g v ∂haarProb G := by
  rw [locallyConvexIntegratedOperator_apply, ContinuousMap.compactIntegral_eq_integral]
  simp only [ContinuousMap.coe_mk]

/-- For a representation that is continuous in the operator norm, the integrated operator is
`integratedOperator`. -/
theorem locallyConvexIntegratedOperator_eq_integratedOperator (hπ' : Continuous π)
    (f : C(G, k)) :
    locallyConvexIntegratedOperator π hπ f = integratedOperator π hπ' f := by
  ext v
  rw [locallyConvexIntegratedOperator_apply_eq_integral, integratedOperator_apply]

end ContRepresentation
