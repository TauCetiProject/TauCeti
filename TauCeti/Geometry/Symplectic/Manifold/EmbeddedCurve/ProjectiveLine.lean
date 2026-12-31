/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Normal
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity

/-!
# Lines of complex projective space as embedded pseudoholomorphic curves

The line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²` is a pseudoholomorphic embedding
of the Riemann sphere into `CPⁿ⁺¹` (`TauCeti.ComplexProjectiveSpace.lineEmbedding`). This file makes
it an embedded pseudoholomorphic curve (`TauCeti.ComplexProjectiveSpace.lineCurve`), the form in
which curves enter Taubes's count of configurations of embedded curves
(`TauCeti.embeddedCurveConfigurations`). All lines have the same class, the line class
(`TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`).

On `CP²` this identifies the embedded curves in the line class through two points of a line. A
line of `CP²` has normal Chern number `1`
(`TauCeti.ComplexProjectiveSpace.normalChernNumber_lineCurve`), so the line class has
self-intersection `±1` for every orientation of `CP²`
(`TauCeti.ComplexProjectiveSpace.`
`intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one`). By positivity of
intersections, two embedded curves with intersection number `±1` sharing two distinct points have
the same image, so an embedded curve in the line class through two points of a line is that line
(`TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`). The incidence sign of
this line is `1` (`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`). The
configurations in the line class through two points, and their weighted count, are identified in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.ProjectivePlane`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.lineCurve`: the line of an injective linear map, as an embedded
  pseudoholomorphic curve of `CPⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.homologyClass_lineCurve`: all lines have the same class.
* `TauCeti.ComplexProjectiveSpace.`
  `intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one`: the line
  class of `CP²` has self-intersection `±1`.
* `TauCeti.ComplexProjectiveSpace.range_eq_range_line_of_homologyClass_eq`: an embedded curve in
  the line class of `CP²` through two points of a line is that line.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the count of configurations through points).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections) and Example 1.3.4
  (the lines of projective space).
-/

public section

noncomputable section

open Function Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

section ProjectiveSpace

variable {n : ℕ} {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

-- The body is exposed so that the parametrizing surface of the curve is, by definition, the
-- Riemann sphere `OnePoint ℂ`: statements comparing it with the line need this to typecheck.
variable (A) in
/-- **The line of an injective linear map** `A : ℂ² → ℂⁿ⁺²`, `[x] ↦ [A x]`, as an embedded
pseudoholomorphic curve of `CPⁿ⁺¹`, parametrized by the Riemann sphere. -/
@[expose] def lineCurve (hA : Injective A) :
    EmbeddedPseudoholomorphicCurve
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) where
  carrier := OnePoint ℂ
  toFun := line A hA
  isImmersion := (isSmoothEmbedding_line_real hA le_rfl).isImmersion
  injective := line_injective hA
  isPseudoholomorphic := isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_line hA)

/-- The parametrization of the curve of a line is the line. -/
@[simp]
theorem lineCurve_toFun (hA : Injective A) :
    (lineCurve A hA).toFun = (line A hA : OnePoint ℂ → ComplexProjectiveSpace (n + 1)) :=
  (rfl)

/-- The parametrization of the curve of a line, as a continuous map, is the line. -/
theorem lineCurve_toContinuousMap (hA : Injective A) :
    ((lineCurve A hA).toContinuousMap : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))) =
      line A hA :=
  ContinuousMap.ext fun x ↦ congrFun (EmbeddedPseudoholomorphicCurve.coe_toContinuousMap _) x

/-- The smooth embedding of the curve of a line is the line embedding. -/
theorem lineCurve_toSmoothEmbedding (hA : Injective A) :
    ((lineCurve A hA).toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞
      (OnePoint ℂ) (ComplexProjectiveSpace (n + 1))) = lineEmbedding A hA ∞ (by simp) :=
  SmoothEmbedding.ext fun x ↦
    (congrFun (EmbeddedPseudoholomorphicCurve.coe_toSmoothEmbedding _) x).trans
      (congrFun (coe_lineEmbedding hA ∞ _) x).symm

/-- **All lines have the same class**: the curves of any two lines of `CPⁿ⁺¹` have the same class
in `H₂(CPⁿ⁺¹; ℤ)`, the line class. -/
theorem homologyClass_lineCurve (hA : Injective A) (hB : Injective B) :
    (lineCurve A hA).homologyClass = (lineCurve B hB).homologyClass := by
  rw [EmbeddedPseudoholomorphicCurve.homologyClass_def,
    EmbeddedPseudoholomorphicCurve.homologyClass_def, lineCurve_toContinuousMap,
    lineCurve_toContinuousMap]
  exact mapFundamentalClass_eq_of_eq_map hA hB (u := line A hA) (w := line B hB)
    (homeomorphProjectivization_line hA) (homeomorphProjectivization_line hB)

/-- The points of a line of `CPⁿ⁺¹` form an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_range_line (hA : Injective A) :
    IsEmbeddedPseudoholomorphicImage
      (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1))) (range (line A hA)) :=
  (lineCurve A hA).isEmbeddedPseudoholomorphicImage

/-- **The image of every line is in the line class**: the class of the image of a line of
`CPⁿ⁺¹`, as an embedded pseudoholomorphic image, is the class of the curve of any line. -/
theorem embeddedCurveClass_range_line (hA : Injective A) (hB : Injective B) :
    embeddedCurveClass (ofComplexManifold (Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))
      (range (line B hB)) = (lineCurve A hA).homologyClass :=
  (embeddedCurveClass_range (lineCurve B hB)).trans (homologyClass_lineCurve hB hA)

end ProjectiveSpace

section ProjectivePlane

variable {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- The almost complex structure of `CP²`. -/
local notation "J₂" => ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)

/-- **The normal Chern number of a line of `CP²` is `1`**: the complex normal bundle of the curve
of a line has first Chern number `1`
(`TauCeti.ComplexProjectiveSpace.`
`evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`). -/
theorem normalChernNumber_lineCurve (hA : Injective A) (hE : finrank ℝ (Fin 2 → ℂ) = 4) :
    (lineCurve A hA).normalChernNumber hE = 1 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ := by simp [hE]
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  rw [EmbeddedPseudoholomorphicCurve.normalChernNumber_def]
  -- The smooth embedding of the curve is the line embedding only propositionally, so the normal
  -- Chern number of the line embedding is transported along that equality.
  have key : ∀ f : SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ (OnePoint ℂ)
      (ComplexProjectiveSpace 2), f = lineEmbedding A hA ∞ hn →
      ∀ hJ : ∀ x, MapsTo (J₂ (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn),
      letI := f.normalSpaceFiberBundle (P := ℂ) hn hdim
      letI := f.normalSpaceVectorBundle (P := ℂ) hn hdim
      ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
        (firstChernClass ℂ (f.normalComplexStructure hn J₂ hdim hJ).Fiber)).down = 1 := by
    rintro f rfl _
    exact evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding hA hdim
  exact key _ (lineCurve_toSmoothEmbedding hA) _

/-- **The line class of `CP²` has self-intersection `±1`**, for every homological orientation of
`CP²`: the self-intersection of an embedded curve is its normal Chern number up to sign
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`), and
that of a line is `1`. -/
theorem intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one
    (o : HomologicalOrientation (ComplexProjectiveSpace 2) (Fin 2 → ℂ) 4)
    (hE : finrank ℝ (Fin 2 → ℂ) = 4) (hA : Injective A) :
    o.intersectionForm hE rfl (lineCurve A hA).homologyClass (lineCurve A hA).homologyClass = 1 ∨
      o.intersectionForm hE rfl (lineCurve A hA).homologyClass
        (lineCurve A hA).homologyClass = -1 := by
  rcases (lineCurve A hA).intersectionForm_homologyClass_self_eq_or_eq_neg o hE with h | h <;>
    simp [h, normalChernNumber_lineCurve hA hE]

/-- **An embedded curve in the line class through two points of a line is that line.** Let `C`
be an embedded pseudoholomorphic curve of `CP²` in the line class, passing through two distinct
points `p` and `q` of the line of an injective linear map `A : ℂ² → ℂ³`. Then the image of `C` is
that line: the line class has self-intersection `±1`, so `C` and the line, sharing two points,
coincide by positivity of intersections
(`TauCeti.EmbeddedPseudoholomorphicCurve.range_eq_of_abs_intersectionForm_homologyClass_le_one`). -/
theorem range_eq_range_line_of_homologyClass_eq (C : EmbeddedPseudoholomorphicCurve J₂)
    (hA : Injective A) (hC : C.homologyClass = (lineCurve A hA).homologyClass)
    {p q : ComplexProjectiveSpace 2} (hpq : p ≠ q) (hp : p ∈ range C.toFun)
    (hq : q ∈ range C.toFun) (hpA : p ∈ range (line A hA)) (hqA : q ∈ range (line A hA)) :
    range C.toFun = range (line A hA) := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation 2
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by rw [finrank_real_of_complex, Module.finrank_fin_fun]
  refine C.range_eq_of_abs_intersectionForm_homologyClass_le_one o hE (lineCurve A hA) ?_ hpq
    ⟨hp, hpA⟩ ⟨hq, hqA⟩
  rw [hC]
  rcases intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one o hE hA with h | h <;>
    simp [h]

end ProjectivePlane

end TauCeti.ComplexProjectiveSpace
