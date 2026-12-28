/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.CombinatorialMap.JansonStefanssonWeight
public import TauCeti.Probability.CombinatorialMap.TwoTypeLaw

import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Examples of two-type laws of mobiles

* Quadrangulations of weight `1/12` per face: a white vertex has a geometric number of children with
  parameter `1/2`, and a black vertex has exactly one child. So the mobile is a geometric
  Bienaymé–Galton–Watson tree with every edge subdivided.
* Quadrangulations of weight `2/27` per face: a white vertex has no child with probability `2/3`,
  the parameter `1 / Z` of the geometric law, and not `1 - 1 / Z = 1/3`.
* When only the faces of degree `2` have nonzero weight `a < 1`, the black vertices are leaves.
* When all face weights vanish, the white vertices have no child and the offspring law of the black
  vertices is the zero measure. The two-type weights still add up to `1`.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples.JansonStefansson

open PlaneTree CombinatorialMap

/-! ### Quadrangulations -/

-- For admissible quadrangulations with nonzero weight per face, a black vertex has exactly one
-- child. In particular this holds at the critical weight `1/12`.
example {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≤ 12⁻¹) :
    blackOffspringLaw (Pi.single 2 a) = dirac 1 :=
  (isAdmissible_quadrangulation_iff.2 ha').blackOffspringLaw_single ha

/-- At the critical weight `1/12`, a white vertex has a geometric number of children with parameter
`1/2`. -/
theorem whiteOffspringLaw_quadrangulation_critical :
    whiteOffspringLaw (Pi.single 2 12⁻¹) = geometricMeasure unitInterval.half :=
  (isAdmissible_quadrangulation_iff.2 le_rfl).whiteOffspringLaw_eq_geometricMeasure
    (by simp [jsPartition_quadrangulation_critical])

-- A white vertex has `k` children with probability `2^(-k-1)`.
example (k : ℕ) : whiteOffspringLaw (Pi.single 2 12⁻¹) {k} = 2⁻¹ ^ (k + 1) := by
  rw [whiteOffspringLaw_quadrangulation_critical, Probability.geometricMeasure_half_singleton]

-- At the weight `2/27`, a white vertex has no child with probability `2/3`.
example : whiteOffspringLaw (Pi.single 2 (2 / 27)) {0} = 2 / 3 := by
  simp [jsPartition_quadrangulation_subcritical, ENNReal.inv_div]

/-! ### Faces of degree two only -/

-- When only the faces of degree `2` have nonzero weight `a < 1`, the number of children of a white
-- vertex is geometric with parameter `1 - a`. For `a ≥ 1` both sides are zero.
example (a : ℝ≥0∞) (k : ℕ) :
    whiteOffspringLaw (Pi.single 1 a) {k} = (1 - a) * a ^ k := by
  rw [whiteOffspringLaw_singleton, jsPartition_digon, inv_inv]
  rcases le_total a 1 with ha | ha
  · rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top ha]
  · simp [tsub_eq_zero_of_le ha]

-- If moreover `a ≠ 0`, a black vertex has no child.
example {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a < 1) : blackOffspringLaw (Pi.single 1 a) = dirac 0 :=
  (isAdmissible_digon_iff.2 ha').blackOffspringLaw_single ha

/-! ### Degenerate weights -/

-- When all face weights vanish, a white vertex has no child.
example : whiteOffspringLaw 0 = dirac 0 := by
  refine ext_of_singleton fun k ↦ ?_
  cases k <;> simp [jsPartition_zero]

-- Then there is no black vertex, and their offspring law is the zero measure.
example : blackOffspringLaw 0 = 0 :=
  (isAdmissible_iff.2 (by simp [jsPartition_zero])).blackOffspringLaw_eq_zero_iff.2 (by simp)

-- The two-type weights still add up to `1`.
example : ∑' t : PlaneTree Unit,
    t.twoTypeWeight (fun k ↦ whiteOffspringLaw 0 {k}) (fun k ↦ blackOffspringLaw 0 {k}) = 1 :=
  (isAdmissible_iff.2 (by simp [jsPartition_zero])).tsum_twoTypeWeight

end TauCeti.Examples.JansonStefansson
