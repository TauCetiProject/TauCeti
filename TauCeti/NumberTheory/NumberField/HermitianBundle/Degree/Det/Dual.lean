/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Dual
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Dual

/-!
# The degree of the dual of a hermitian vector bundle

The Arakelov degree of a hermitian vector bundle is the degree of its determinant line
(`TauCeti.HermitianBundle.degree`). The isometry `det (Ē^∨) ≅ (det Ē)^∨`
(`TauCeti.HermitianBundle.isometryEquivDetDual`) and the degree of a dual line
(`TauCeti.HermitianMetric.lineDegree_dual`) give `deg^(Ē^∨) = -deg^(Ē)`
(`TauCeti.HermitianBundle.degree_dual`). Since duality keeps the rank, it also changes the sign of
the normalized degree and of the slope.

## Main results

* `TauCeti.HermitianBundle.degree_dual`: `deg^(Ē^∨) = -deg^(Ē)`.
* `TauCeti.HermitianBundle.normalizedDegree_dual`: the same for the normalized degree.
* `TauCeti.HermitianBundle.slope_dual`: `μ^(Ē^∨) = -μ^(Ē)` in positive rank.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.3, p. 147.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-- **The degree of the dual bundle**: `deg^(Ē^∨) = -deg^(Ē)`. -/
@[simp]
theorem degree_dual : Ē.dual.degree = -Ē.degree := by
  rw [degree_def, degree_def, Ē.isometryEquivDetDual.lineDegree_eq
    (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Ē.dual.det))]
  -- `(det Ē)^∨` carries the instances stored in the bundle `Ē.det.dual`, which are by definition
  -- those of `Module.Dual (𝓞 K) (det Ē)` used by `lineDegree_dual`.
  exact Ē.det.metric.lineDegree_dual

/-- **The normalized degree of the dual bundle** is the negative of the normalized degree. -/
@[simp]
theorem normalizedDegree_dual : Ē.dual.normalizedDegree = -Ē.normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, degree_dual, neg_div]

/-- **The slope of the dual bundle**: in positive rank, `μ^(Ē^∨) = -μ^(Ē)`. -/
@[simp]
theorem slope_dual (hĒ : Ē.rank ≠ 0) : Ē.dual.slope (Ē.rank_dual.trans_ne hĒ) = -Ē.slope hĒ := by
  rw [slope_def, slope_def, degree_dual, rank_dual, neg_div]

end TauCeti.HermitianBundle
