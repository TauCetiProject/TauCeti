/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Normal
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Nijenhuis
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Sphere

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
counts the line through them, and it is `1`
(`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`). The normal bundle
of a line of `CP²` has degree `1`
(`TauCeti.ComplexProjectiveSpace.`
`evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`), so this is the case
of degree `1` of the sign of an embedded sphere through `c₁(N)[S] + 1` distinct points
(`TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_eulerChar_eq_two`): by the Riemann–Roch
formula the normal operator has index `χ(CP¹) + 2 = 4`, twice the number of points.

## Main results

* `TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one_of_ne_zero`: a nonzero
  incidence sign of a line of `CPⁿ⁺¹` is `1`.
* `TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`: the incidence sign of
  a line of `CP²` through two distinct points is `1`.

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
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

section ProjectiveSpace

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

end ProjectiveSpace

section ProjectivePlane

variable {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]

/-- **The line of `CP²` through two points is counted with sign `1`.** For every smooth metric on
`CP²` and two distinct points `x` of the Riemann sphere, the incidence sign of the line of an
injective linear map `A : ℂ² → ℂ³` through the points, with its complex normal bundle read as a
line bundle, is `1`. The metric `g` is an explicit argument since `CP²` carries no preferred
metric instance. The normal bundle has first Chern number `1`
(`TauCeti.ComplexProjectiveSpace.`
`evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`), so this is the case
of degree `1` of `TauCeti.SmoothEmbedding.normalIncidenceSign_eq_one_of_eulerChar_eq_two`. -/
theorem normalIncidenceSign_lineEmbedding_eq_one (hA : Injective A)
    (g : RiemannianBundle (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hg : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 2 → ℂ) ∞ (Fin 2 → ℂ)
      (fun y : ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) y))
    (hdim : finrank ℝ P = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ) {ι : Type*} [Finite ι]
    {x : ι → OnePoint ℂ} (hx : Injective x) (hcard : Nat.card ι = 2) :
    (lineEmbedding A hA ∞ (by simp)).normalIncidenceSign P ℂ
      (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) (by simp) hdim
      (mapsTo_tangentRange_lineEmbedding hA ∞ (by simp))
      (isPseudoholomorphic_lineEmbedding hA ∞ (by simp)) x = 1 :=
  SmoothEmbedding.normalIncidenceSign_eq_one_of_eulerChar_eq_two _ _ _ _ _ _
    (by simp [Complex.finrank_real_complex]) hx
    (by rw [evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding hA hdim,
      hcard]; norm_num)

end ProjectivePlane

end TauCeti.ComplexProjectiveSpace
