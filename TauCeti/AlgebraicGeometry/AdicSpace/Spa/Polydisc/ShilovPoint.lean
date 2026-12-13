/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.CanonicalSpecialization
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.ShilovPoint

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Rank
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The Shilov point of the closed polydisc

Let `K` be a nontrivially normed ultrametric field and `D = closedPolydisc n K` the closed unit
polydisc of dimension `n`. Its canonical reduction is a domain, the zero ideal being the
specialization of the unit Gauss point `η`. Since `η` is the only point specializing to `(0)`
(`TauCeti.ValuationSpectrum.canonicalSpecialization_asIdeal_eq_bot_iff`) and has rank at most
one, it is the unique Shilov point of `D` (`TauCeti.ValuationSpectrum.IsShilovPoint`). In
positive dimension over a complete field, no rational point is a Shilov point.

## Main results

* `TauCeti.ValuationSpectrum.isShilovPoint_iff_eq_unitGaussPoint`: a point of the closed polydisc
  is a Shilov point exactly when it is the unit Gauss point.
* `TauCeti.ValuationSpectrum.isShilovPoint_unitGaussPoint`: the unit Gauss point is a Shilov
  point.
* `TauCeti.ValuationSpectrum.not_isShilovPoint_of_mem_rationalPoints`: in positive dimension over
  a complete field, rational points are not Shilov points.

## References

* B. Bhatt and D. Hansen, *The six functors for Zariski-constructible sheaves in rigid geometry*,
  arXiv:2101.09759v2, Example 2.1, Proposition 2.2 and Definition 2.4.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

variable {n : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **The Shilov points of the closed polydisc.** Over a nontrivially normed ultrametric field,
a point of the closed unit polydisc is a Shilov point exactly when it is the unit Gauss point. -/
theorem isShilovPoint_iff_eq_unitGaussPoint {x : closedPolydisc n K} :
    IsShilovPoint (Homeomorph.setCongr (closedPolydisc_def n K) x) ↔ x = unitGaussPoint n K := by
  rw [isShilovPoint_iff_of_isDomain, canonicalSpecialization_asIdeal_eq_bot_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [Homeomorph.setCongr_apply, h]
  exact isRankLeOne_unitGaussPoint n K

/-- **The unit Gauss point of the closed polydisc is a Shilov point.** -/
theorem isShilovPoint_unitGaussPoint :
    IsShilovPoint (Homeomorph.setCongr (closedPolydisc_def n K) (unitGaussPoint n K)) :=
  isShilovPoint_iff_eq_unitGaussPoint.mpr rfl

/-- **Rational points of the closed polydisc are not Shilov points** in positive dimension, over a
complete nontrivially normed ultrametric field. -/
theorem not_isShilovPoint_of_mem_rationalPoints [CompleteSpace K] [NeZero n]
    {x : closedPolydisc n K} (hx : x ∈ rationalPoints n K) :
    ¬ IsShilovPoint (Homeomorph.setCongr (closedPolydisc_def n K) x) := fun h ↦
  unitGaussPoint_notMem_rationalPoints (isShilovPoint_iff_eq_unitGaussPoint.mp h ▸ hx)

end TauCeti.ValuationSpectrum
