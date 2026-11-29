/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower

/-!
# Arakelov degree and slope of hermitian bundles

The Arakelov degree `HermitianBundle.degree` is the line degree of `HermitianBundle.det`
with its induced metric. By `HermitianBundle.degree_eq_sectionDegree`, any nonzero section of
the determinant computes the degree. The normalized degree `HermitianBundle.normalizedDegree`
divides by the field degree, while `HermitianBundle.slope` divides by the positive bundle rank.

## References

* `ArakelovGeometryAndAbelianHeights/README.md`, §1.3.
* P. Deligne, *Le déterminant de la cohomologie*, §1.1.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

variable {K : Type*} [Field K] [NumberField K]

/-- The Arakelov degree of `E` over the ring of integers of the number field `K` is the line
degree of its metrized determinant (roadmap §1.3; Deligne §1.1). -/
def degree (E : HermitianBundle K) : ℝ :=
  E.det.metric.lineDegree

/-- The degree of `E` is the line degree of its metrized determinant (roadmap §1.3). -/
@[simp]
theorem degree_def (E : HermitianBundle K) : E.degree = E.det.metric.lineDegree :=
  (rfl)

/-- Any nonzero section `s` of the determinant of `E` computes its degree (roadmap §1.3). -/
theorem degree_eq_sectionDegree (E : HermitianBundle K) {s : E.det} (hs : s ≠ 0) :
    E.degree = E.det.metric.sectionDegree s := by
  have hdet : Module.finrank K (K ⊗[𝓞 K] E.det) = 1 := by
    rw [← rank_eq_finrank_tensorProduct, E.rank_det]
  rw [degree_def, E.det.metric.lineDegree_eq_sectionDegree hdet hs]

/-- The normalized degree of `E` divides its Arakelov degree by `[K : ℚ]` (roadmap §1.3). -/
def normalizedDegree (E : HermitianBundle K) : ℝ :=
  E.degree / (Module.finrank ℚ K : ℝ)

/-- The normalized degree of `E` is its Arakelov degree divided by `[K : ℚ]`
(roadmap §1.3). -/
@[simp]
theorem normalizedDegree_def (E : HermitianBundle K) :
    E.normalizedDegree = E.degree / (Module.finrank ℚ K : ℝ) :=
  (rfl)

/-- The slope of `E` of positive rank is its Arakelov degree divided by its rank
(roadmap §1.3). -/
def slope (E : HermitianBundle K) (_hE : 0 < E.rank) : ℝ :=
  E.degree / (E.rank : ℝ)

/-- For `E` of positive rank, its slope is the ratio of its Arakelov degree to its rank
(roadmap §1.3). -/
@[simp]
theorem slope_def (E : HermitianBundle K) (hE : 0 < E.rank) :
    E.slope hE = E.degree / (E.rank : ℝ) :=
  (rfl)

end TauCeti.HermitianBundle
