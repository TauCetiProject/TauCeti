/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor
public import TauCeti.Geometry.RicciFlow.Scalar.Evolution
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
public import TauCeti.Geometry.Manifold.Riemannian.Harnack.Trace

/-!
# The trace of Hamilton's matrix Harnack expression

The diagonal expression combines Hamilton's two-tensor, his three-tensor on two
equal arguments, and the sectional curvature numerator. Twice its trace gives
the differential trace Harnack expression under Ricci flow in
`trace_harnack_nonneg_of_harnackDiagonal_nonneg`. With a Ricci upper bound along
a curve, `scalarCurvature_mul_sub_exp_le_of_harnackDiagonal_nonneg` gives
`R(a) (a - T) exp(-∫ |γ'|² / 2) ≤ R(b) (b - T)`, using the evolving metric to
measure the curve velocity.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix F.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold intervalIntegral

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Hamilton's diagonal matrix Harnack expression is
`M_τ(w,w) + 2 P(v,w,w) + Rm(w,v,v,w)`, where `v` is the tangent direction
and `w` is the vector traced over an orthonormal basis. -/
def harnackDiagonal (τ : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  cov.harnackM τ x w w + 2 * cov.harnackP x v w w + cov.riemannCurvatureTensor x w v v w

/-- Evaluate the diagonal expression using the two Harnack tensors and curvature. -/
theorem harnackDiagonal_def (τ : ℝ) (x : M) (v w : TangentSpace I x) :
    cov.harnackDiagonal τ x v w =
      cov.harnackM τ x w w + 2 * cov.harnackP x v w w + cov.riemannCurvatureTensor x w v v w :=
  (rfl)

/-- Twice the sum of the diagonal Harnack expressions in any orthonormal basis is
the scalar trace expression. The scalar evolution term is shown explicitly. -/
theorem IsLeviCivitaConnection.two_mul_sum_harnackDiagonal
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    2 * (∑ i, cov.harnackDiagonal τ x v (b i)) =
      (laplaceBeltrami I cov.scalarCurvature x +
        2 * ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2) +
        cov.scalarCurvature x / τ + 2 * mvfderiv I cov.scalarCurvature x v +
        2 * cov.ricciTensor x v v := by
  simp only [harnackDiagonal_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcov.sum_harnackM_self τ x b,
    IsLeviCivitaConnection.two_mul_sum_harnackP_eq_mvfderiv_scalarCurvature cov hcov x b v,
    ← cov.ricciTensor_eq_sum_riemannCurvatureTensor x b v v]
  rw [div_eq_mul_inv _ (2 * τ), mul_inv_rev]
  ring

end CovariantDerivative

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t T : ℝ}
  [∀ s, ContMDiffCovariantDerivative (cov s) ∞]

private theorem ricciTensor_eq_leviCivita_of_metric_apply_eq_inner
    (hcov : (g.metric t).IsLeviCivitaConnection (cov t))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v) (x : M) :
    (cov t).ricciTensor x = (leviCivitaConnection I M).ricciTensor x :=
  hcov.ricciTensor_eq_ricciTensor_leviCivitaConnection
    (g.metric_apply_eq_inner_of_apply_eq_inner hg) x

/-- If the Harnack diagonal expressions are nonnegative in an orthonormal basis,
the differential trace Harnack inequality holds for the given tangent direction. -/
theorem trace_harnack_nonneg_of_harnackDiagonal_nonneg
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) (hdiag : ∀ i, 0 ≤ (cov t).harnackDiagonal (t - T) x v (b i)) :
    0 ≤ deriv (fun s ↦ (r s).scalarCurvature x) t + (r t).scalarCurvature x / (t - T) +
      2 * mvfderiv I (r t).scalarCurvature x v + 2 * (cov t).ricciTensor x v v := by
  have hmetric := g.metric_apply_eq_inner_of_apply_eq_inner hg
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner (hcov t) hg
  have hscalar : (r t).scalarCurvature = (cov t).scalarCurvature := by
    funext y
    rw [(r t).scalarCurvature_eq_scalarCurvature_leviCivitaConnection_of_apply_eq_inner
      (fun z u w ↦ hr t ▸ hmetric z u w),
      CovariantDerivative.scalarCurvature_apply, CovariantDerivative.scalarCurvature_apply,
      g.ricciTensor_eq_leviCivita_of_metric_apply_eq_inner (hcov t) hg y]
  rw [(g.hasDerivAt_scalarCurvature_sum_of_ricciFlow r hr hcov hg hflow x b).deriv]
  simp only [hscalar]
  rw [← IsLeviCivitaConnection.two_mul_sum_harnackDiagonal (cov t) hLC (t - T) x b v]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hdiag i)

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ s, ContMDiffCovariantDerivative (cov s) ∞]

/-- Diagonal matrix Harnack nonnegativity on the interior times gives the finite-origin
scalar curvature comparison along a curve, with the time-dependent energy in the exponent. -/
theorem scalarCurvature_mul_sub_exp_le_of_harnackDiagonal_nonneg
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    {T a b : ℝ} (hTa : T ≤ a) (hab : a ≤ b) (γ : ℝ → M)
    (hγ : MDifferentiableOn 𝓘(ℝ) I γ (Icc a b))
    (hR : ∀ t ∈ Icc a b, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun z : ℝ × M ↦ (r z.1).scalarCurvature z.2) (t, γ t))
    (henergy : ContinuousOn (fun t ↦
      (r t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) (Ioo a b))
    (henergy_int : IntervalIntegrable (fun t ↦
      (r t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) MeasureTheory.volume a b)
    (hRic : ∀ t ∈ Ioo a b,
      (cov t).ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤
        (r t).scalarCurvature (γ t) *
          (r t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))
    (hflow : ∀ t ∈ Ioo a b, ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (hdiag : ∀ t ∈ Ioo a b,
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ v w : TangentSpace I (γ t), 0 ≤ (cov t).harnackDiagonal (t - T) (γ t) v w) :
    (r a).scalarCurvature (γ a) * (a - T) * Real.exp
      (-(∫ t in a..b, (r t).inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) / 2) ≤
      (r b).scalarCurvature (γ b) * (b - T) := by
  have hmetric (t : ℝ) :
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ (y : M) (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v := by
    intro y u v
    rw [← g.metric_apply, hr, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    -- The installed Riemannian bundle uses the inner product of the metric at time t.
    rfl
  have hRicci (t : ℝ) :
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      ∀ y, (cov t).ricciTensor y = (leviCivitaConnection I M).ricciTensor y := by
    intro y
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(r t).toRiemannianMetric⟩
    exact g.ricciTensor_eq_leviCivita_of_metric_apply_eq_inner (hcov t) (hmetric t) y
  refine scalarCurvature_mul_sub_exp_le_of_trace_harnack r hTa hab γ hγ hR henergy
    henergy_int (fun t ht ↦ ?_) (fun t ht v ↦ ?_)
  · simpa only [hRicci t] using hRic t ht
  · let instMetric : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(r t).toRiemannianMetric⟩
    let bₓ := stdOrthonormalBasis ℝ (TangentSpace I (γ t))
    have h := g.trace_harnack_nonneg_of_harnackDiagonal_nonneg r hr hcov (hmetric t)
      (hflow t ht) (γ t) bₓ v (fun i ↦ hdiag t ht v (bₓ i))
    simpa only [hRicci t] using h

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
