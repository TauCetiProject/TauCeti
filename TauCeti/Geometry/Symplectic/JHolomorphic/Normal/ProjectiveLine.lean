/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence

/-!
# The incidence sign of a line of complex projective space

A line of `CPⁿ⁺¹`, the map `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, is a smooth
pseudoholomorphic embedding of the Riemann sphere
(`TauCeti.ComplexProjectiveSpace.lineEmbedding`,
`TauCeti.ComplexProjectiveSpace.isPseudoholomorphic_lineEmbedding`). So it has an incidence sign
through any finitely many points of the sphere (`TauCeti.SmoothEmbedding.normalIncidenceSign`), the
sign with which it is counted among the embedded curves through their images. The almost complex
structure of `CPⁿ⁺¹` is integrable
(`TauCeti.SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold`), so the normal operator of
the line is complex linear, and a nonzero incidence sign of a line is `1`
(`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one_of_ne_zero`): a line is
never counted negatively, for any smooth metric on `CPⁿ⁺¹`.

For `n = 1` this is the sign with which the count of lines of `CP²` through two distinct points
counts the line through them. That sign is nonzero exactly when the normal operator of the line
augmented by the evaluation at the two distinct points is bijective
(`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_zero_iff`). On a line bundle of degree `1`
whose operator has index at least `4`, as the Riemann–Roch theorem gives for the normal bundle of a
line of `CP²`, this bijectivity is
`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_le_index`.

## Main results

* `TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one_of_ne_zero`: a nonzero
  incidence sign of a line of `CPⁿ⁺¹` is `1`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.1 (the normal bundle of an embedded curve) and
  Example 1.3.4 (the lines of projective space).
-/

public section

noncomputable section

open Bundle Function Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}
  {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  [RiemannianBundle
    (fun y : ComplexProjectiveSpace (n + 1) ↦ TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (Fin (n + 1) → ℂ)
    (fun y : ComplexProjectiveSpace (n + 1) ↦ TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) y)]

/-- **A line of `CPⁿ⁺¹` is never counted negatively.** For every smooth metric on `CPⁿ⁺¹` and
finitely many points `x` of the Riemann sphere, the incidence sign of the line of an injective
linear map `A : ℂ² → ℂⁿ⁺²` through the points is `1` as soon as it is nonzero. The almost complex
structure of `CPⁿ⁺¹` is integrable, so the normal operator of the line is complex linear. -/
theorem normalIncidenceSign_lineEmbedding_eq_one_of_ne_zero (hA : Injective A)
    (hdim : finrank ℝ P = finrank ℝ (Fin (n + 1) → ℂ) - finrank ℝ ℂ) {ι : Type*} [Finite ι]
    (x : ι → OnePoint ℂ)
    (h : (lineEmbedding A hA ∞ (by simp)).normalIncidenceSign P G
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) (by simp) hdim
      (mapsTo_tangentRange_lineEmbedding hA ∞ (by simp))
      (isPseudoholomorphic_lineEmbedding hA ∞ (by simp)) x ≠ 0) :
    (lineEmbedding A hA ∞ (by simp)).normalIncidenceSign P G
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) (by simp) hdim
      (mapsTo_tangentRange_lineEmbedding hA ∞ (by simp))
      (isPseudoholomorphic_lineEmbedding hA ∞ (by simp)) x = 1 :=
  SmoothEmbedding.normalIncidenceSign_eq_one_of_ne_zero _ _ _ _ _ _
    (fun _ ↦ by simp [nijenhuis_ofComplexManifold]) h

end TauCeti.ComplexProjectiveSpace
