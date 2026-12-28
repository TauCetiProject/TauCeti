/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.MarkedEvaluation
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction

/-!
# Automatic regularity of embedded pseudoholomorphic spheres from their self-intersection

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`C` be an embedded `J`-holomorphic sphere in the class `A ∈ H₂(X; ℤ)`. The normal Chern number of
`C` is the self-intersection `A · A`
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`),
so the regularity of `C`, with the complex structure of its domain fixed, is decided by its homology
class alone, for every `J`.

* If `A · A ≥ -1`, the linearized operator `D_u` of the parametrization `u` of `C` is onto, on
  smooth sections and as an operator `W^{1,p} → Lᵖ`, `1 < p < ∞`, and its kernel has real dimension
  `8 + 2 A · A`.
* If `A · A ≥ 0`, the linearization `(ξ, v) ↦ ξ y + du_y v` of the one-marked evaluation map
  (`TauCeti.markedEvaluationLinearization`) is onto. If `A · A ≤ 0`, its kernel is the space of
  infinitesimal reparametrizations `(du · a, -a y)`, for an embedded curve of any genus. So for
  `A · A = 0` it is an isomorphism modulo reparametrizations.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `linearizedCauchyRiemannSmoothL_surjective_of_genus_eq_zero` and
  `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `sobolevL_linearizedCauchyRiemannOperator_surjective_of_genus_eq_zero`: automatic regularity.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_genus_eq_zero`: the dimension of the kernel.
* `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `markedEvaluationLinearization_surjective_of_genus_eq_zero` and
  `TauCeti.EmbeddedPseudoholomorphicCurve.`
  `exact_markedReparametrization_markedEvaluationLinearization`: the linearized evaluation map.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Lemma 3.3.3 and Section 2.6.
* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
-/

public section

noncomputable section

open Bundle Function Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]
  (C : EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)

/-- The complex structure `x ↦ J (u x)` on the pullback of the tangent bundle of `X` along the
parametrization `u` of the curve. -/
local notation "Ju" =>
  (SmoothAlmostComplexStructure.pullbackComplexStructure J C.toSmoothEmbedding.toContMDiffMap)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- `u^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackEmbeddedCurveRegularity :
    VectorBundle ℝ G' (Ju).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Ju).Fiber

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexEmbeddedCurveRegularity :
    Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [CompactSpace X] in
/-- An embedded pseudoholomorphic sphere has Euler characteristic `2`. -/
private theorem eulerChar_eq_two (hg : RiemannSurface.genus C.carrier = 0) :
    eulerChar C.carrier = 2 := by
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  rw [RiemannSurface.eulerChar_eq_two_sub_two_mul_genus, hg]
  simp

/-- **Automatic regularity of embedded spheres.** In a closed four-manifold oriented by an almost
complex structure `J`, let `C` be an embedded pseudoholomorphic sphere with `[C] · [C] ≥ -1`. Then
the linearized operator of its parametrization is onto on smooth sections, for every `J`. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_genus_eq_zero
    (hg : RiemannSurface.genus C.carrier = 0) (hC : -1 ≤ BJ C.homologyClass C.homologyClass) :
    Surjective (linearizedCauchyRiemannSmoothL G' (f := C.toSmoothEmbedding.toContMDiffMap)
      C.isPseudoholomorphic_toSmoothEmbedding) := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, normalChernNumber_def] at hC
  have hχ := C.eulerChar_eq_two hg
  exact C.toSmoothEmbedding
    |>.linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos
      G' (P := ℂ) (by simp) (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp))
      C.isPseudoholomorphic_toSmoothEmbedding (by omega) (by omega)

/-- **Automatic regularity of embedded spheres in Sobolev spaces.** In a closed four-manifold
oriented by an almost complex structure `J`, let `C` be an embedded pseudoholomorphic sphere, with
parametrization `u` and `[C] · [C] ≥ -1`. Then the realization
`W^{1,p}(S, u^*TX) → Lᵖ(S, Λ^{0,1} ⊗ u^*TX)`, `1 < p < ∞`, of the linearized operator is onto, for
every `J`. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_genus_eq_zero
    (hg : RiemannSurface.genus C.carrier = 0) (hC : -1 ≤ BJ C.homologyClass C.homologyClass)
    (A : FiniteBundleAtlas ℂ C.carrier G' (Ju).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Surjective ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator
        C.toSmoothEmbedding.toContMDiffMap J G' C.isPseudoholomorphic_toSmoothEmbedding).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator
        C.toSmoothEmbedding.toContMDiffMap J G' C.isPseudoholomorphic_toSmoothEmbedding)
      volume p) := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, normalChernNumber_def] at hC
  have hχ := C.eulerChar_eq_two hg
  exact C.toSmoothEmbedding
    |>.sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
      G' (P := ℂ) (by simp) (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp))
      C.isPseudoholomorphic_toSmoothEmbedding (by omega) (by omega) A hp hp_top

/-- **The deformations of an embedded sphere.** In a closed four-manifold oriented by an almost
complex structure `J`, let `C` be an embedded pseudoholomorphic sphere with `[C] · [C] ≥ -1`. Then
the kernel of the linearized operator of its parametrization has real dimension
`8 + 2 [C] · [C]`. -/
theorem finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_genus_eq_zero
    (hg : RiemannSurface.genus C.carrier = 0) (hC : -1 ≤ BJ C.homologyClass C.homologyClass) :
    (finrank ℝ (LinearMap.ker (linearizedCauchyRiemannSmoothL G'
        (f := C.toSmoothEmbedding.toContMDiffMap) C.isPseudoholomorphic_toSmoothEmbedding)) : ℤ) =
      8 + 2 * BJ C.homologyClass C.homologyClass := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, normalChernNumber_def] at hC ⊢
  have hχ := C.eulerChar_eq_two hg
  rw [C.toSmoothEmbedding
    |>.finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_evalFundamentalClass_add_eulerChar_pos
      G' (P := ℂ) (by simp) (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp))
      C.isPseudoholomorphic_toSmoothEmbedding (by omega) (by omega), hχ]
  norm_num

/-- **Evaluation at a marked point of an embedded sphere is a submersion**, to first order: in a
closed four-manifold oriented by an almost complex structure `J`, the linearized one-marked
evaluation map of an embedded pseudoholomorphic sphere with `[C] · [C] ≥ 0` is onto. -/
theorem markedEvaluationLinearization_surjective_of_genus_eq_zero
    (hg : RiemannSurface.genus C.carrier = 0) (hC : 0 ≤ BJ C.homologyClass C.homologyClass)
    (y : C.carrier) :
    Surjective (markedEvaluationLinearization G' (f := C.toSmoothEmbedding.toContMDiffMap)
      C.isPseudoholomorphic_toSmoothEmbedding y) := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, normalChernNumber_def] at hC
  exact C.toSmoothEmbedding.markedEvaluationLinearization_surjective G' (P := ℂ) (by simp)
    (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp)) _ (C.eulerChar_eq_two hg)
    hC y

/-- **Deformations of a marked embedded curve fixing the image of the marked point.** In a closed
four-manifold oriented by an almost complex structure `J`, let `C` be an embedded pseudoholomorphic
curve, of any genus, with `[C] · [C] ≤ 0`. Then the kernel of its linearized one-marked evaluation
map is the space of infinitesimal reparametrizations. -/
theorem exact_markedReparametrization_markedEvaluationLinearization
    (hC : BJ C.homologyClass C.homologyClass ≤ 0) (y : C.carrier) :
    Exact (markedReparametrization G' (f := C.toSmoothEmbedding.toContMDiffMap)
        C.isPseudoholomorphic_toSmoothEmbedding y)
      (markedEvaluationLinearization G' (f := C.toSmoothEmbedding.toContMDiffMap)
        C.isPseudoholomorphic_toSmoothEmbedding y) := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, normalChernNumber_def] at hC
  exact C.toSmoothEmbedding.exact_markedReparametrization_markedEvaluationLinearization G' (P := ℂ)
    (by simp) (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp)) _ hC y

end TauCeti.EmbeddedPseudoholomorphicCurve
