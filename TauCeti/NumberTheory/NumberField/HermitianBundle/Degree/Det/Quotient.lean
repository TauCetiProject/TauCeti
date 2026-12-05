/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Quotient

/-!
# The degree along a saturated sub-bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K` and `F ⊂ E` a saturated submodule
(`E ⧸ F` torsion-free), with the restricted metric on `F` and the quotient metric on `E ⧸ F`.
The Arakelov degree of a bundle is the degree of its determinant line
(`TauCeti.HermitianBundle.degree`), so the isometry `det F ⊗ det (Ē ⧸ F) ≅ det Ē`
(`TauCeti.HermitianBundle.isometryEquivDetQuotient`) and additivity of the degree on tensor
products of lines give `deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`
(`TauCeti.HermitianBundle.degree_eq_add`), the additivity of the Arakelov degree on the exact
sequence `0 → F → Ē → Ē ⧸ F → 0`.

## Main results

* `TauCeti.HermitianBundle.degree_eq_add`: `deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`.
* `TauCeti.HermitianBundle.normalizedDegree_eq_add`: the same for the normalized degree.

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

/-- **Additivity of the degree along a saturated sub-bundle**: for the exact sequence
`0 → F → Ē → Ē ⧸ F → 0` with the restricted and quotient metrics,
`deg^(Ē) = deg^(F) + deg^(Ē ⧸ F)`. -/
theorem degree_eq_add : Ē.degree = (Ē.ofSubmodule F).degree + (Ē.quotient F).degree := by
  rw [degree_def, degree_def, degree_def, ← HermitianMetric.lineDegree_tmul]
  exact (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K
      (K ⊗[𝓞 K] ((Ē.ofSubmodule F).det ⊗[𝓞 K] (Ē.quotient F).det)))
    (Ē.isometryEquivDetQuotient F)).symm

/-- **Additivity of the normalized degree along a saturated sub-bundle**. -/
theorem normalizedDegree_eq_add :
    Ē.normalizedDegree = (Ē.ofSubmodule F).normalizedDegree + (Ē.quotient F).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def, normalizedDegree_def, Ē.degree_eq_add F, add_div]

end TauCeti.HermitianBundle
