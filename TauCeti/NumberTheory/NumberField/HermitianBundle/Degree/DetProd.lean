/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Invertible
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Prod

/-!
# The degree of the determinant of an orthogonal sum

For a hermitian vector bundle `E` over `Spec 𝓞 K`, the determinant `det E = ⋀^{rk E} E` is an
invertible `𝓞 K`-module (`TauCeti.HermitianBundle.instInvertibleDet`), so it has an Arakelov degree
`deg^(det E)` (`TauCeti.HermitianMetric.lineDegree`). The wedge-product isometry
`det E ⊗ det F ≅ det(E ⊕ F)` (`TauCeti.HermitianBundle.isometryEquivDetProd`) and additivity of
the degree on tensor products of lines give
`deg^(det(E ⊕ F)) = deg^(det E) + deg^(det F)`
(`TauCeti.HermitianBundle.lineDegree_det_prod`), the reduction to rank one of the additivity of the
Arakelov degree on orthogonal sums (Bost, Appendice A.3).

## Main results

* `TauCeti.HermitianBundle.instInvertibleDet`: the determinant of a hermitian vector bundle is an
  invertible module.
* `TauCeti.HermitianBundle.lineDegree_det_prod`: the degree of the determinant of an orthogonal
  sum is the sum of the degrees of the determinants.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.3, p. 147
-/

public section

open Module NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K]

/-- **The determinant of a hermitian vector bundle is invertible**: the top exterior power of a
finite projective module of constant rank over the domain `𝓞 K`. -/
instance instInvertibleDet (E : HermitianBundle.{u, v} K) : Module.Invertible (𝓞 K) E.det :=
  exteriorPower.invertible_of_rankAtStalk_eq fun p ↦ by
    rw [rankAtStalk_eq, p.asIdeal.finrank_fiber_eq_finrank, rank_def]

/-- **The degree of the determinant of an orthogonal sum**:
`deg^(det(E ⊕ F)) = deg^(det E) + deg^(det F)`. -/
theorem lineDegree_det_prod [NumberField K] (E F : HermitianBundle.{u, v} K) :
    (E.prod F).det.metric.lineDegree = E.det.metric.lineDegree + F.det.metric.lineDegree := by
  rw [← HermitianMetric.lineDegree_tmul]
  exact (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] (E.det ⊗[𝓞 K] F.det)))
    (E.isometryEquivDetProd F)).symm

end TauCeti.HermitianBundle
