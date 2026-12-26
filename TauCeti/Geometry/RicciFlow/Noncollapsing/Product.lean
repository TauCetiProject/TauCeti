/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Noncollapsing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Prod
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Prod.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic

/-!
# Noncollapse of a factor of a Ricci flow

For the fixed product of the real line with a metric family, the curvature test
on a backward cylinder is exactly the factor's test. An intrinsic product ball
has volume at most the factor ball volume times twice the radius. Consequently
parabolic noncollapse descends from the product to the factor.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 9.1.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold TauCeti

namespace TauCeti.Manifold

local notation "gℝ" => ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))

local notation "lineProd" => (ContMDiffRiemannianMetric.prodTangentSpace gℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The curvature test on the product with a standard line is equivalent to the test
on the factor. The two tests use the same backward time interval and threshold. -/
theorem parabolicCurvatureBound_real_prodTangentSpace_iff [T2Space M] (t a : ℝ) (x : M) (r : ℝ) :
    ParabolicCurvatureBound (fun s ↦ lineProd (g s)) t (a, x) r ↔
      ParabolicCurvatureBound g t x r := by
  let Φ := realProdTangentSpaceIsometry (g t)
  have hd (p : ℝ × M) :
      riemannianEDist (𝓘(ℝ).prod I)
          (toWithMetric (lineProd (g t)) p)
          (toWithMetric (lineProd (g t)) (a, x)) =
        riemannianEDist (𝓘(ℝ).prod I) (p.1, toWithMetric (g t) p.2)
          (a, toWithMetric (g t) x) := by
    simpa only [Φ, realProdTangentSpaceIsometry_apply] using
      (Φ.riemannianEDist_eq (toWithMetric _ p) (toWithMetric _ (a, x))).symm
  rw [parabolicCurvatureBound_iff, parabolicCurvatureBound_iff]
  constructor
  · intro h s hs y hy
    have hslice := h s hs (a, y)
    simp only [hd, riemannianEDist_prod_same_left,
      ContMDiffRiemannianMetric.riemannCurvatureNorm_real_prodTangentSpace] at hslice
    exact hslice hy
  · intro h s hs p hp
    rw [hd] at hp
    rw [ContMDiffRiemannianMetric.riemannCurvatureNorm_real_prodTangentSpace]
    exact h s hs p.2 ((riemannianEDist_snd_le_prod _ _).trans_lt hp)

variable [T3Space M] [SecondCountableTopology M]

/-- If the fixed product with a standard line is parabolically `κ`-noncollapsed,
the factor is parabolically `κ / 2`-noncollapsed at the same scales. -/
theorem IsKappaNoncollapsedOn.of_real_prodTangentSpace {J : Set ℝ} {κ R : ℝ≥0∞}
    (h : IsKappaNoncollapsedOn (fun s ↦ lineProd (g s)) J κ R) :
    IsKappaNoncollapsedOn g J (κ / 2) R := by
  rw [isKappaNoncollapsedOn_iff] at h ⊢
  intro t x r hr hR hJ hc
  let ρ := ENNReal.ofReal r
  have hρ0 : ρ ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hρtop : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc' := (parabolicCurvatureBound_real_prodTangentSpace_iff g t 0 x r).mpr hc
  have hp := h t (0, x) r hr hR hJ hc'
  have hv := riemannianVolume_eball_real_prodTangentSpace_le (g t) 0 x r
  have hdim : Module.finrank ℝ (ℝ × E) = 1 + Module.finrank ℝ E := by
    simp [Module.finrank_prod]
  rw [hdim, pow_add, pow_one] at hp
  have htwo : ENNReal.ofReal (2 * r) = 2 * ρ := by
    rw [ENNReal.ofReal_mul (by positivity)]
    norm_num [ρ]
  rw [htwo] at hv
  have hpos : 2 * ρ ≠ 0 := mul_ne_zero (by norm_num) hρ0
  have hfin : 2 * ρ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hρtop
  apply (ENNReal.mul_le_mul_iff_right hpos hfin).mp
  calc
    (2 * ρ) * ((κ / 2) * ρ ^ Module.finrank ℝ E) =
        κ * (ρ * ρ ^ Module.finrank ℝ E) := by
      calc
        _ = (2 * (κ / 2)) * (ρ * ρ ^ Module.finrank ℝ E) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := hp.trans hv

end TauCeti.Manifold
