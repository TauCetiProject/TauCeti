/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Piece
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Banach-valued Haar projections on shifted grids of the line

The cancellative Haar pieces on a shifted dyadic grid define continuous linear maps
on Bochner `Lᵖ(ℝ; E)`, for `1 ≤ p ≤ ∞`. For compatible offsets these maps form a
`TauCeti.ProjectionFamily`: each is idempotent and distinct maps annihilate one another.
For `1 < p < ∞`, their finite sums of ranges are dense. Thus the abstract unconditional
decomposition and multiplier criteria apply to these projections of arbitrary rank.

The family construction and finite-sum representative identity follow the formal model in
`TauCeti.MeasureTheory.Function.Lp.HaarBasis.Projection`, specifically
`TauCeti.unitInterval.haarProjectionFamily` and
`TauCeti.unitInterval.haarProjectionFamily_partialSum_ae_eq`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–289.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

local instance : SMulCommClass ℝ 𝕜 E :=
  (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm

local instance : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E

/-- The cancellative Haar projection on a single cell of a shifted dyadic grid, as an
operator on Bochner `Lᵖ` of the line. -/
def gridHaarProjection (b : ℤ → ℝ) (i : ℤ × ℤ) :
    Lp E p (volume : Measure ℝ) →L[𝕜] Lp E p (volume : Measure ℝ) :=
  let a := dyadicGridPoint b i.1 i.2
  let l := (2 : ℝ) ^ (-i.1)
  ((indicatorConstLpL 𝕜 p (measurableSet_Ico (a := a) (b := a + l / 2)) (by simp)) -
    indicatorConstLpL 𝕜 p (measurableSet_Ico (a := a + l / 2) (b := a + l)) (by simp)).comp
      (l⁻¹ • (Set.setIntegralLp (𝕜 := 𝕜) (μ := volume) (p := p) (F := E)
          (Ico a (a + l / 2)) (by simp) -
        Set.setIntegralLp (𝕜 := 𝕜) (μ := volume) (p := p) (F := E)
          (Ico (a + l / 2) (a + l)) (by simp)))

variable {𝕜 E p}

/-- The bounded grid projection is represented by the pointwise Haar piece. -/
theorem gridHaarProjection_ae_eq (b : ℤ → ℝ) (i : ℤ × ℤ)
    (f : Lp E p (volume : Measure ℝ)) :
    gridHaarProjection 𝕜 E p b i f =ᵐ[volume] gridPiece b i f := by
  rw [gridPiece_def, haarPiece_eq_sub_indicator]
  simp only [gridHaarProjection, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, Set.setIntegralLp_apply, indicatorConstLpL_apply]
  exact Lp.coeFn_sub_ae_eq_of_ae_eq indicatorConstLp_coeFn indicatorConstLp_coeFn

/-- Grid Haar projections are idempotent and pairwise annihilating for compatible offsets. -/
@[simp]
theorem gridHaarProjection_gridHaarProjection {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (i j : ℤ × ℤ) (f : Lp E p (volume : Measure ℝ)) :
    gridHaarProjection 𝕜 E p b i (gridHaarProjection 𝕜 E p b j f) =
      if i = j then gridHaarProjection 𝕜 E p b i f else 0 := by
  apply Lp.ext
  have h := (gridHaarProjection_ae_eq (𝕜 := 𝕜) b i
    (gridHaarProjection 𝕜 E p b j f)).trans
      (.of_forall fun x ↦ congrFun (gridPiece_congr_ae
        (gridHaarProjection_ae_eq (𝕜 := 𝕜) b j f) b i) x)
  rw [hb.gridPiece_gridPiece] at h
  split_ifs at h ⊢ with hij
  · exact h.trans (gridHaarProjection_ae_eq (𝕜 := 𝕜) b i f).symm
  · exact h.trans (Lp.coeFn_zero E p volume).symm

variable (𝕜 E p)

/-- The cancellative Haar projections of a compatible shifted grid, of arbitrary rank. -/
def gridHaarProjectionFamily {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    ProjectionFamily (ℤ × ℤ) 𝕜 (Lp E p (volume : Measure ℝ)) where
  component := gridHaarProjection 𝕜 E p b
  orthogonal := OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ by
    apply ContinuousLinearMap.ext
    intro f
    by_cases h : i = j <;>
      simp only [mul_apply_eq_comp, gridHaarProjection_gridHaarProjection hb, h,
        ite_true, ite_false, zero_apply]

variable {𝕜 E p}

/-- The grid projection family has the specified individual Haar projections. -/
@[simp]
theorem gridHaarProjectionFamily_component {b : ℤ → ℝ} (hb : IsDyadicOffset b) (i : ℤ × ℤ) :
    (gridHaarProjectionFamily 𝕜 E p hb).component i = gridHaarProjection 𝕜 E p b i := (rfl)

/-- Finite sums in the projection family are represented by sums of the pointwise Haar pieces. -/
theorem gridHaarProjectionFamily_partialSum_ae_eq {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (s : Finset (ℤ × ℤ)) (f : Lp E p (volume : Measure ℝ)) :
    (gridHaarProjectionFamily 𝕜 E p hb).partialSum s f =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, gridPiece b i f x := by
  simp only [ProjectionFamily.partialSum_apply, gridHaarProjectionFamily_component]
  simpa only [Finset.sum_fn] using
    (Lp.coeFn_finsetSum s (fun i ↦ gridHaarProjection 𝕜 E p b i f)).trans
      (eventuallyEq_sum fun i _ ↦ gridHaarProjection_ae_eq (𝕜 := 𝕜) b i f)

/-- Finite scalar multipliers of the grid projection family are represented by the same
scalar multipliers of the pointwise Haar pieces. -/
theorem gridHaarProjectionFamily_sum_smul_component_ae_eq {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) (s : Finset (ℤ × ℤ))
    (f : Lp E p (volume : Measure ℝ)) (a : ℤ × ℤ → 𝕜) :
    (∑ i ∈ s, a i • (gridHaarProjectionFamily 𝕜 E p hb).component i f) =ᵐ[volume]
      fun x ↦ ∑ i ∈ s, a i • gridPiece b i f x := by
  simpa only [Finset.sum_fn, Pi.smul_apply, gridHaarProjectionFamily_component] using
    (Lp.coeFn_finsetSum s _).trans (eventuallyEq_sum fun i _ ↦
      (Lp.coeFn_smul (a i) _).trans ((gridHaarProjection_ae_eq (𝕜 := 𝕜) b i f).const_smul _))

/-- The cancellative grid Haar ranges span a dense subspace for `1 < p < ∞`. -/
theorem dense_gridHaarProjectionFamily_finiteSumsOfRanges {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) (hp1 : 1 < p) (hp : p ≠ ∞) :
    Dense (gridHaarProjectionFamily 𝕜 E p hb).finiteSumsOfRanges := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨s, hs⟩ := haar_approximation b hb
    (by simpa using ENNReal.toReal_strict_mono hp hp1 : 1 < p.toReal)
    f (by simpa only [ENNReal.ofReal_toReal hp] using Lp.memLp f)
    ⟨ε, hε.le⟩ hε
  rw [ENNReal.ofReal_toReal hp] at hs
  let D := gridHaarProjectionFamily 𝕜 E p hb
  refine ⟨D.partialSum s f, ?_, D.partialSum_mem_finiteSumsOfRanges s f⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def]
  have heq : eLpNorm (⇑f - ⇑(D.partialSum s f)) p volume =
      eLpNorm (fun x ↦ f x - ∑ i ∈ s, gridPiece b i f x) p volume :=
    eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub
      (gridHaarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) hb s f))
  rw [heq]
  exact (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hs

end TauCeti
