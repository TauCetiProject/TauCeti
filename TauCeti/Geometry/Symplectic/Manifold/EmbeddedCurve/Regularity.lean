/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.MarkedEvaluation
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Evaluation
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction

/-!
# Automatic regularity of embedded pseudoholomorphic spheres from their self-intersection

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`f : S → X` be a `J`-holomorphic embedding of a compact connected Riemann surface, in the class
`A ∈ H₂(X; ℤ)`. The normal Chern number of `f` is the self-intersection `A · A`
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`),
so for a sphere the regularity of `f`, with the complex structure of its domain fixed, is decided by
its homology class alone, for every `J`.

* If `S` is a sphere and `A · A ≥ -1`, the linearized operator `D_f` is onto, on smooth sections and
  as an operator `W^{1,p} → Lᵖ`, `1 < p < ∞`, and its kernel has real dimension `8 + 2 A · A`.
* If `S` is a sphere and `A · A ≥ 0`, the linearization `(ξ, v) ↦ ξ y + df_y v` of the one-marked
  evaluation map (`TauCeti.markedEvaluationLinearization`) is onto. If `A · A ≤ 0`, its kernel is
  the space of infinitesimal reparametrizations `(df · a, -a y)`, for `S` of any genus. So for a
  sphere with `A · A = 0` it is an isomorphism modulo reparametrizations.
* If `S` is a sphere and `A · A ≥ 0`, then for every `y ∈ S` the points near `f y` are the values at
  `y` of the `J`-holomorphic spheres near `f`, since the linearized evaluation map is onto.

The class `A` is that of the embedded curve
`TauCeti.EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf`. Every embedded curve `C` is of this
form, for `f = C.toSmoothEmbedding`
(`TauCeti.EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding_toSmoothEmbedding`).

## Main results

* `TauCeti.SmoothEmbedding.`
  `linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm` and
  `TauCeti.SmoothEmbedding.`
  `sobolevL_linearizedCauchyRiemannOperator_surjective_of_neg_one_le_intersectionForm`: automatic
  regularity when `A · A ≥ -1`.
* `TauCeti.SmoothEmbedding.`
  `finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_neg_one_le_intersectionForm`: the dimension of
  the kernel.
* `TauCeti.SmoothEmbedding.markedEvaluationLinearization_surjective_of_intersectionForm_nonneg` and
  `TauCeti.SmoothEmbedding.`
  `exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_`
  `of_intersectionForm_nonpos`: the linearized evaluation map.
* `TauCeti.SmoothEmbedding.`
  `map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq_of_intersectionForm_nonneg`: the evaluation map
  is open at an embedded sphere with `A · A ≥ 0`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Lemma 3.3.3 and Section 2.6.
* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
-/

public section

noncomputable section

open Bundle Filter Function Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
  (hE : finrank ℝ E = 4)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The self-intersection `A · A` of the class `A` of `f`, for the orientation of `X` by `J`. -/
local notation "AA" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl
  (EmbeddedPseudoholomorphicCurve.homologyClass
    (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf))
  (EmbeddedPseudoholomorphicCurve.homologyClass
    (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf))

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackEmbeddedCurveRegularity :
    VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexEmbeddedCurveRegularity :
    Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

/-- The Riemann surface `S` as a `C¹` complex manifold, as its genus and Euler characteristic
require. -/
local instance instIsManifoldOneEmbeddedCurveRegularity : IsManifold 𝓘(ℂ) 1 S :=
  .of_le (n := ∞) (by simp)

/-- **Automatic regularity of embedded spheres.** In a closed four-manifold oriented by an almost
complex structure `J`, let `f` be a pseudoholomorphic embedding of a sphere, in a class `A` with
`A · A ≥ -1`. Then the linearized operator of `f` is onto on smooth sections, for every `J`. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm
    (hg : RiemannSurface.genus S = 0) (hA : -1 ≤ AA) :
    Surjective (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf) := by
  rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber _ hE,
    EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding] at hA
  have hχ := RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg
  exact f.linearizedCauchyRiemannSmoothL_surjective_of_evalFundamentalClass_add_eulerChar_pos G'
    (P := ℂ) (by simp) (by simp [hE]) _ hf (by omega) (by omega)

/-- **Automatic regularity of embedded spheres in Sobolev spaces.** In a closed four-manifold
oriented by an almost complex structure `J`, let `f` be a pseudoholomorphic embedding of a sphere
`S`, in a class `A` with `A · A ≥ -1`. Then the realization
`W^{1,p}(S, f^*TX) → Lᵖ(S, Λ^{0,1} ⊗ f^*TX)`, `1 < p < ∞`, of the linearized operator is onto, for
every `J`. -/
theorem sobolevL_linearizedCauchyRiemannOperator_surjective_of_neg_one_le_intersectionForm
    (hg : RiemannSurface.genus S = 0) (hA : -1 ≤ AA)
    (A : FiniteBundleAtlas ℂ S G' (Jf).Fiber) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Surjective ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f.toContMDiffMap J G'
        hf).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f.toContMDiffMap J G' hf)
      volume p) := by
  rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber _ hE,
    EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding] at hA
  have hχ := RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg
  exact f
    |>.sobolevL_linearizedCauchyRiemannOperator_surjective_of_evalFundamentalClass_add_eulerChar_pos
      G' (P := ℂ) (by simp) (by simp [hE]) _ hf (by omega) (by omega) A hp hp_top

/-- **The deformations of an embedded sphere.** In a closed four-manifold oriented by an almost
complex structure `J`, let `f` be a pseudoholomorphic embedding of a sphere, in a class `A` with
`A · A ≥ -1`. Then the kernel of the linearized operator of `f` has real dimension
`8 + 2 A · A`. -/
theorem finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_neg_one_le_intersectionForm
    (hg : RiemannSurface.genus S = 0) (hA : -1 ≤ AA) :
    (finrank ℝ (LinearMap.ker (linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf)) : ℤ) =
      8 + 2 * AA := by
  rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber _ hE,
    EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding] at hA ⊢
  have hχ := RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg
  rw [f.finrank_ker_linearizedCauchyRiemannSmoothL_eq_of_evalFundamentalClass_add_eulerChar_pos
    G' (P := ℂ) (by simp) (by simp [hE]) _ hf (by omega) (by omega), hχ]
  norm_num

/-- **Evaluation at a marked point of an embedded sphere is a submersion**, to first order: in a
closed four-manifold oriented by an almost complex structure `J`, the linearized one-marked
evaluation map of a pseudoholomorphic embedding of a sphere, in a class `A` with `A · A ≥ 0`, is
onto. -/
theorem markedEvaluationLinearization_surjective_of_intersectionForm_nonneg
    (hg : RiemannSurface.genus S = 0) (hA : 0 ≤ AA) (y : S) :
    Surjective (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber _ hE,
    EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding] at hA
  exact f.markedEvaluationLinearization_surjective G' (P := ℂ) (by simp [hE]) hf
    (RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg) hA y

omit [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')] in
/-- **The spheres near an embedded sphere of nonnegative square sweep out a neighbourhood.** In a
closed four-manifold oriented by an almost complex structure `J`, let `f` be a pseudoholomorphic
embedding of a sphere `S`, in a class `A` with `A · A ≥ 0`, and let `y ∈ S`. On the smooth
`J`-holomorphic maps `S → X` with the topology of uniform convergence, the evaluation `v ↦ v y` maps
the neighbourhoods of `f` onto the neighbourhoods of `f y`: every point near `f y` lies on a
`J`-holomorphic sphere near `f`. No genericity of `J` is needed. -/
theorem map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq_of_intersectionForm_nonneg
    (hg : RiemannSurface.genus S = 0) (hA : 0 ≤ AA) (y : S) :
    map (fun v : C(S, X) ↦ v y) (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧
      IsPseudoholomorphic (ofComplexManifold ℂ S) J v}] ⟨f, f.contMDiff.continuous⟩) =
        𝓝 (f y) := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin 2 → ℂ)) := ⟨by simp [hE]⟩
  exact map_apply_nhdsWithin_setOf_isPseudoholomorphic_eq (Fin 2 → ℂ) (u := f.toContMDiffMap) hf
    (f.linearizedCauchyRiemannSmoothL_surjective_of_neg_one_le_intersectionForm _ hf hE hg
      (by omega)) y
    (exists_mem_ker_linearizedCauchyRiemannSmoothL_apply_eq_of_eulerChar_eq_two _ hf
      (RiemannSurface.eulerChar_eq_two_of_genus_eq_zero hg)
      (f.markedEvaluationLinearization_surjective_of_intersectionForm_nonneg _ hf hE hg hA y))

/-- **Deformations of a marked embedded curve fixing the image of the marked point.** In a closed
four-manifold oriented by an almost complex structure `J`, let `f` be a pseudoholomorphic embedding
of a compact connected Riemann surface, of any genus, in a class `A` with `A · A ≤ 0`. Then the
kernel of its linearized one-marked evaluation map is the space of infinitesimal
reparametrizations. -/
theorem
exact_markedInfinitesimalReparametrization_markedEvaluationLinearization_of_intersectionForm_nonpos
    (hA : AA ≤ 0) (y : S) :
    Exact (markedInfinitesimalReparametrization G' (f := f.toContMDiffMap) hf y)
      (markedEvaluationLinearization G' (f := f.toContMDiffMap) hf y) := by
  rw [EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber _ hE,
    EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding] at hA
  exact f.exact_markedInfinitesimalReparametrization_markedEvaluationLinearization G'
    (P := ℂ) (by simp [hE]) hf hA y

end TauCeti.SmoothEmbedding
