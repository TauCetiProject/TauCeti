/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.BilinearForm
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram.MetricComparison

/-!
# Parametric area on a Riemannian manifold

The pullback of the target metric along a manifold map is positive semidefinite at each point.
Its Gram determinant, normalized by the source metric, defines the Jacobian even at points
where the differential drops rank. Integrating this Jacobian against source volume gives the
parametric area. For immersions this agrees with the volume of the induced metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  {n m : ℕ∞ω}

variable (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
  (h : ContMDiffRiemannianMetric J m F (TangentSpace J : N → Type _))
  (f : M → N)

/-- The Jacobian of a manifold map for the source metric `g` and target metric `h`.
The normalized Gram determinant also defines it at singular points. -/
def jacobian (x : M) : ℝ :=
  let A := mfderiv I J f x
  √((g.inner x).toBilinForm.detRatio
    ((ContinuousLinearMap.precomp ℝ A).comp ((h.inner (f x)).comp A)).toBilinForm)

/-- The metric Jacobian is the square root of the determinant ratio of the pulled-back
bilinear form to the source metric. -/
theorem jacobian_def (x : M) :
    g.jacobian h f x =
      let A := mfderiv I J f x
      √((g.inner x).toBilinForm.detRatio
        ((ContinuousLinearMap.precomp ℝ A).comp ((h.inner (f x)).comp A)).toBilinForm) := (rfl)

/-- The Jacobian is the square root of the ratio of Gram determinants in any tangent basis. -/
theorem jacobian_eq_sqrt_det_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : M} (b : Module.Basis ι ℝ (TangentSpace I x)) :
    g.jacobian h f x =
      √((Matrix.of fun i j ↦ h.inner (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b j))).det /
        (Matrix.of fun i j ↦ g.inner x (b i) (b j)).det) := by
  simp only [jacobian, b.bilinFormDetRatio_eq]
  congr 3 <;> ext i j <;> simp [LinearMap.BilinForm.toMatrix_apply]

/-- A metric Jacobian is nonnegative. -/
@[simp]
theorem jacobian_nonneg (x : M) : 0 ≤ g.jacobian h f x := Real.sqrt_nonneg _

/-- A bound on the target metric multiplies the map Jacobian by at most the square root of
the metric factor raised to the source dimension. -/
theorem jacobian_le_of_inner_le {m' : ℕ∞ω}
    (h' : ContMDiffRiemannianMetric J m' F (TangentSpace J : N → Type _)) (x : M)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ v, h'.inner (f x) v v ≤ c * h.inner (f x) v v) :
    g.jacobian h' f x ≤ Real.sqrt c ^ Module.finrank ℝ E * g.jacobian h f x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let v (i : Fin (Module.finrank ℝ (TangentSpace I x))) := mfderiv I J f x (b i)
  rw [g.jacobian_eq_sqrt_det_div h' f b, g.jacobian_eq_sqrt_det_div h f b]
  rw [Real.sqrt_div (h'.posSemidef_matrix_inner (f x) v).det_nonneg,
    Real.sqrt_div (h.posSemidef_matrix_inner (f x) v).det_nonneg, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  simpa only [Fintype.card_fin, finrank_tangentSpace] using
    h.sqrt_det_matrix_inner_le_of_inner_le h' (f x) v hc hle

/-- At each point, an immersion's Jacobian is the relative volume density of its
induced metric. -/
theorem jacobian_eq_relativeVolumeDensity_pullback
    (hf : ContMDiff I J (m + 1) f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) :
    g.jacobian h f x = g.relativeVolumeDensity (h.pullback f hf hinj) x := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.jacobian_eq_sqrt_det_div h f b, b.relativeVolumeDensity_eq_sqrt_div]
  simp only [pullback_inner]

/-- Parametric area with multiplicity is the integral of the Jacobian against the
reference Riemannian volume. The integral takes values in the extended nonnegative reals. -/
def parametricArea [LindelofSpace M] : ℝ≥0∞ :=
  ∫⁻ x : WithMetric g, ENNReal.ofReal (g.jacobian h f x.ofWithMetric)
    ∂TauCeti.riemannianVolume I (WithMetric g)

/-- The parametric area is the lower integral of the normalized Jacobian. -/
theorem parametricArea_def [LindelofSpace M] :
    g.parametricArea h f =
      ∫⁻ x : WithMetric g, ENNReal.ofReal (g.jacobian h f x.ofWithMetric)
        ∂TauCeti.riemannianVolume I (WithMetric g) := (rfl)

/-- A quadratic bound on the target metrics at image points controls the parametric area
with the dimension-dependent Jacobian factor. -/
theorem parametricArea_le_of_inner_le [LindelofSpace M] {m' : ℕ∞ω}
    (h' : ContMDiffRiemannianMetric J m' F (TangentSpace J : N → Type _))
    {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x v, h'.inner (f x) v v ≤ c * h.inner (f x) v v) :
    g.parametricArea h' f ≤
      ENNReal.ofReal (Real.sqrt c ^ Module.finrank ℝ E) * g.parametricArea h f := by
  rw [parametricArea_def, parametricArea_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (g.jacobian_le_of_inner_le h f h' x.ofWithMetric hc (hle _))

/-- For an immersion, parametric area equals the mass of the source manifold for the
induced metric. -/
theorem parametricArea_eq_riemannianVolume_pullback [LindelofSpace M]
    (hf : ContMDiff I J (m + 1) f) (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    g.parametricArea h f = TauCeti.riemannianVolume I (WithMetric (h.pullback f hf hinj)) univ := by
  rw [parametricArea_def, ← lintegral_one]
  simpa only [jacobian_eq_relativeVolumeDensity_pullback g h f hf hinj, Pi.one_apply, mul_one] using
    (g.lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul (h.pullback f hf hinj)
      (fun _ ↦ 1)).symm


/-- The metric Jacobian is continuous at a point where the map is `C^1`, even if the
differential there is not injective. -/
theorem continuousAt_jacobian {x : M} (hf : ContMDiffAt I J 1 f x) :
    ContinuousAt (g.jacobian h f) x := by
  -- The pullback regularity theorem uses the index `0 + 1` for a continuous section.
  classical
  let : IsManifold I (0 + 1 : ℕ∞ω) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let e := trivializationAt E (TangentSpace I) x
  let v := chartLocalFrame (I := I) x
  let P (y : M) := (ContinuousLinearMap.precomp ℝ (mfderiv I J f y)).comp
    ((h.inner (f y)).comp (mfderiv I J f y))
  let A (B : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (y : M) :=
    Matrix.of fun i j ↦ B y (v i y) (v j y)
  -- The pulled-back form may be singular; its determinant is still continuous.
  have hnum : ContinuousAt (fun y ↦ (A P y).det) x := by
    refine (continuous_id.matrix_det :
      Continuous (fun D : Matrix (Fin (Module.finrank ℝ E)) _ ℝ ↦ D.det)).continuousAt.comp ?_
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    have hfx : ContMDiffAt I J (0 + 1 : ℕ∞ω) f x := by simpa only [zero_add] using hf
    have hP := contMDiffAt_bilinearForm_pullback (n := 0)
      ((h.contMDiff (f x)).of_le bot_le) hfx
    have hentry := contMDiffWithinAt_bilinearForm_chartLocalFrame
      (s := Set.univ) (b := id) hP.contMDiffWithinAt i j
    exact (contMDiffWithinAt_univ.1 hentry).continuousAt
  -- The source metric has a strictly positive chart Gram determinant at the chart center.
  let g₀ := g.ofLE (m := 0) bot_le
  let x₀ := WithMetric.toWithMetric g₀ x
  have hGram (y : M) : A g.inner y =
      chartGramMatrix (I := I) x₀ (WithMetric.toWithMetric g₀ y) := by
    have hinner : g₀.inner = g.inner := g.ofLE_inner bot_le
    rw [g₀.chartGramMatrix_toWithMetric]
    simp only [A, v, hinner]
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simp
  have hpos : 0 < (A g.inner x).det := by
    rw [hGram]
    exact chartGramMatrix_det_pos _ hx₀
  have hden : ContinuousAt (fun y ↦ (A g.inner y).det) x := by
    simp only [hGram]
    exact ((contMDiffOn_chartGramMatrix_det (I := I) (n := 0) x₀).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀)).comp
      WithMetric.continuous_toWithMetric.continuousAt
  -- On the chart source, the determinant ratio equals the basis-independent Jacobian.
  refine (Real.continuous_sqrt.continuousAt.comp
    (hnum.div hden hpos.ne')).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds H x] with y hy
  rw [g.jacobian_eq_sqrt_det_div h f
    (e.basisAt (Module.finBasis ℝ E) (by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hy))]
  simp only [Function.comp_apply, Pi.div_apply, A, P, v, e,
    chartLocalFrame_apply_of_mem_chart_source x hy,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]

/-- The metric Jacobian of a `C^1` map is continuous, including at points where
its differential is not injective. -/
theorem continuous_jacobian (hf : ContMDiff I J 1 f) : Continuous (g.jacobian h f) :=
  continuous_iff_continuousAt.2 fun x ↦ g.continuousAt_jacobian h f (hf x)

/-- A `C^1` map from a compact Riemannian manifold has finite parametric area. -/
theorem parametricArea_lt_top [CompactSpace M] (hf : ContMDiff I J 1 f) :
    g.parametricArea h f < ⊤ := by
  obtain ⟨C, hC⟩ := (isCompact_range (g.continuous_jacobian h f hf)).bddAbove
  rw [parametricArea_def]
  refine IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _ ⟨C.toNNReal, fun x ↦ ?_⟩
  rw [← ENNReal.ofNNReal_toNNReal]
  exact ENNReal.coe_le_coe.2 (Real.toNNReal_mono (hC (mem_range_self x.ofWithMetric)))

/-- Changing the reference metric multiplies the Jacobian by the relative volume density. -/
theorem jacobian_eq_relativeVolumeDensity_mul
    {n' : ℕ∞ω} (g' : ContMDiffRiemannianMetric I n' E (TangentSpace I : M → Type _)) (x : M) :
    g.jacobian h f x = g.relativeVolumeDensity g' x * g'.jacobian h f x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hpos := b.det_bilinFormToMatrix_pos (B := (g'.inner x).toBilinForm) (g'.symm x) (g'.pos x)
  have hnd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).2 hpos.ne'
  have hratio := LinearMap.BilinForm.detRatio_pos (g.inner x).toBilinForm (g'.inner x).toBilinForm
    (g.symm x) (g.pos x) (g'.symm x) (g'.pos x)
  simp only [jacobian, relativeVolumeDensity_def, ← Real.sqrt_mul hratio.le,
    LinearMap.BilinForm.detRatio_mul_detRatio _ _ _ hnd]

/-- Parametric area is independent of the reference metric used to compute it. -/
theorem parametricArea_eq_of_reference_metric [LindelofSpace M]
    {n' : ℕ∞ω} (g' : ContMDiffRiemannianMetric I n' E (TangentSpace I : M → Type _)) :
    g.parametricArea h f = g'.parametricArea h f := by
  rw [parametricArea_def, parametricArea_def,
    g.lintegral_riemannianVolume_eq_lintegral_relativeVolumeDensity_mul g'
      (fun x ↦ ENNReal.ofReal (g'.jacobian h f x))]
  apply lintegral_congr
  intro x
  rw [g.jacobian_eq_relativeVolumeDensity_mul h f g',
    ENNReal.ofReal_mul (g.relativeVolumeDensity_nonneg g' _)]

end Bundle.ContMDiffRiemannianMetric
