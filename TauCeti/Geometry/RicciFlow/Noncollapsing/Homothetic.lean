/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls

/-!
# Noncollapse for compact homothetic metric families

A positive lower bound for the reference curvature norm bounds the reference radii of all
admissible parabolic cylinders. Compactness supplies a common volume ratio for those radii.
Constant metric rescaling transfers the ratio to every terminal metric in the family.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold MeasureTheory Set TauCeti TauCeti.Manifold TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold NNReal

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- A homothetic family of compact metrics is noncollapsed at all scales if the reference
curvature norm is uniformly positive. -/
theorem exists_pos_isKappaNoncollapsedOn_of_rescale_const
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {J : Set ℝ} {a : ℝ → ℝ} (ha : ∀ t ∈ J, 0 < a t)
    (heq : ∀ t (ht : t ∈ J), g t = g₀.rescale (fun _ ↦ a t) contMDiff_const (fun _ ↦ ha t ht))
    {K : ℝ} (hK : 0 < K) (hcurv : ∀ x, K ≤ g₀.riemannCurvatureNorm x) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧ IsKappaNoncollapsedOn g J κ ⊤ := by
  obtain ⟨κ, hκ, hκtop, hvol⟩ :=
    g₀.exists_pos_riemannianVolume_eball_lower_bound_of_le (Real.sqrt K⁻¹)
  refine ⟨κ, hκ, hκtop, ?_⟩
  apply (isKappaNoncollapsedOn_iff J κ ⊤).2
  intro t x r hr _ hJ hbound
  have ht : t ∈ Ioc (t - r ^ 2) t := ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl⟩
  have htJ := hJ ht
  have hself :
      riemannianEDist I (toWithMetric (g t) x) (toWithMetric (g t) x) < ENNReal.ofReal r := by
    rw [riemannianEDist_self]
    exact ENNReal.ofReal_pos.2 hr
  have hc := (parabolicCurvatureBound_iff t x r).1 hbound t ht x hself
  rw [heq t htJ, g₀.riemannCurvatureNorm_rescale_const (ha t htJ)] at hc
  have htest : (a t)⁻¹ * K ≤ r⁻¹ ^ 2 :=
    (mul_le_mul_of_nonneg_left (hcurv x) (inv_nonneg.2 (ha t htJ).le)).trans hc
  have hradius : r ≤ Real.sqrt (a t / K) := by
    apply (Real.le_sqrt' hr).2
    apply (le_div_iff₀ hK).2
    have hat := ha t htJ
    field_simp at htest
    nlinarith only [htest]
  rw [div_eq_mul_inv, Real.sqrt_mul (ha t htJ).le] at hradius
  rw [heq t htJ]
  exact g₀.riemannianVolume_eball_lower_bound_rescale_const (ha t htJ) hvol
    (toWithMetric _ x) r hr hradius

end Bundle.ContMDiffRiemannianMetric
