/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Prod

/-!
# The degree of an orthogonal sum

The Arakelov degree of a hermitian vector bundle is the degree of its determinant line
(`TauCeti.HermitianBundle.degree`). The wedge-product isometry `det E ⊗ det F ≅ det(E ⊕ F)`
(`TauCeti.HermitianBundle.isometryEquivDetProd`) and additivity of the degree on tensor products
of lines give `deg^(E ⊕ F) = deg^(E) + deg^(F)` (`TauCeti.HermitianBundle.degree_prod`), the
additivity of the Arakelov degree on orthogonal sums (Bost, Appendice A.3).

## Main results

* `TauCeti.HermitianBundle.degree_prod`: the degree of an orthogonal sum is the sum of the
  degrees.
* `TauCeti.HermitianBundle.normalizedDegree_prod`: the same for the normalized degree.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.3, p. 147
-/

public section

open Module NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- **The degree of an orthogonal sum**: `deg^(E ⊕ F) = deg^(E) + deg^(F)`. -/
@[simp]
theorem degree_prod [NumberField K] (E F : HermitianBundle.{u, v} K) :
    (E.prod F).degree = E.degree + F.degree := by
  rw [degree_def, degree_def, degree_def, ← HermitianMetric.lineDegree_tmul]
  exact (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] (E.det ⊗[𝓞 K] F.det)))
    (E.isometryEquivDetProd F)).symm

/-- **The normalized degree of an orthogonal sum** is the sum of the normalized degrees. -/
@[simp]
theorem normalizedDegree_prod [NumberField K] (E F : HermitianBundle.{u, v} K) :
    (E.prod F).normalizedDegree = E.normalizedDegree + F.normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, normalizedDegree_def, degree_prod, add_div]

end TauCeti.HermitianBundle
