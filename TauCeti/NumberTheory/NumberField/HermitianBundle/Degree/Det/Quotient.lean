/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Quotient

/-!
# The degree of the determinant along a saturated sub-bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K` and `F ⊂ E` a saturated submodule
(`E ⧸ F` torsion-free), with the restricted metric on `F` and the quotient metric on `E ⧸ F`.
The isometry `det F ⊗ det (Ē ⧸ F) ≅ det Ē` (`TauCeti.HermitianBundle.isometryEquivDetQuotient`)
and additivity of the degree on tensor products of lines give
`deg^(det Ē) = deg^(det F) + deg^(det (Ē ⧸ F))`
(`TauCeti.HermitianBundle.lineDegree_det_eq_add`), the reduction to rank one of the additivity of
the Arakelov degree on exact sequences.

## Main results

* `TauCeti.HermitianBundle.lineDegree_det_eq_add`:
  `deg^(det Ē) = deg^(det F) + deg^(det (Ē ⧸ F))`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)
  (F : Submodule (𝓞 K) Ē) [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- **Additivity of the degree of the determinant along a saturated sub-bundle**:
`deg^(det Ē) = deg^(det F) + deg^(det (Ē ⧸ F))`. -/
theorem lineDegree_det_eq_add :
    Ē.det.metric.lineDegree =
      (Ē.ofSubmodule F).det.metric.lineDegree + (Ē.quotient F).det.metric.lineDegree := by
  rw [← HermitianMetric.lineDegree_tmul]
  exact (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K
      (K ⊗[𝓞 K] ((Ē.ofSubmodule F).det ⊗[𝓞 K] (Ē.quotient F).det)))
    (Ē.isometryEquivDetQuotient F)).symm

end TauCeti.HermitianBundle
