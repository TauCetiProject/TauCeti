/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap

/-!
# Covariant differentiation on a surface with a time-dependent connection

If time is the first parameter, commuting the two covariant derivatives in variation-then-time
order gives the curvature of the time slice minus the explicit time derivative of the connection.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate covariant derivative of a field on a variation surface in direction `d`. -/
def chartCovariantDerivative (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (d p : ℝ × ℝ) : E :=
  fderiv ℝ W p d + Γ (p.1, q p) (fderiv ℝ q p d) (W p)

/-- Evaluate the coordinate covariant derivative in direction `d`. -/
theorem chartCovariantDerivative_apply (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (d p : ℝ × ℝ) :
    chartCovariantDerivative Γ q W d p =
      fderiv ℝ W p d + Γ (p.1, q p) (fderiv ℝ q p d) (W p) := (rfl)

/-- The coordinate covariant derivative of a field on a variation surface in the time direction. -/
def chartTimeCovariantDerivative (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  chartCovariantDerivative Γ q W (1, 0) p

/-- Evaluate the coordinate covariant derivative in the time direction. -/
theorem chartTimeCovariantDerivative_apply (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) :
    chartTimeCovariantDerivative Γ q W p =
      fderiv ℝ W p (1, 0) + Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (W p) := (rfl)

/-- The coordinate covariant derivative of a field on a surface in the variation direction. -/
def chartVariationCovariantDerivative (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  chartCovariantDerivative Γ q W (0, 1) p

/-- Evaluate the coordinate covariant derivative in the variation direction. -/
theorem chartVariationCovariantDerivative_apply (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) :
    chartVariationCovariantDerivative Γ q W p =
      fderiv ℝ W p (0, 1) + Γ (p.1, q p) (fderiv ℝ q p (0, 1)) (W p) := (rfl)

section

variable {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
  {Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E} {q : ℝ × ℝ → E}

/-- A metric compatible spatial connection differentiates the pairing in the variation
direction by differentiating each field. -/
theorem _root_.DifferentiableAt.hasDerivAt_chartVariation_pairing {A B : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hq : DifferentiableAt ℝ q p) (hA : DifferentiableAt ℝ A p)
    (hB : DifferentiableAt ℝ B p) (hG : DifferentiableAt ℝ G (p.1, q p))
    (h : spatialFDeriv (𝕜 := ℝ) G (q p) p.1 (fderiv ℝ q p (0, 1)) (A p) (B p) =
      G (p.1, q p) (Γ (p.1, q p) (fderiv ℝ q p (0, 1)) (A p)) (B p) +
      G (p.1, q p) (A p) (Γ (p.1, q p) (fderiv ℝ q p (0, 1)) (B p))) :
    HasDerivAt (fun r ↦ G (p.1, q (p.1, r)) (A (p.1, r)) (B (p.1, r)))
      (G (p.1, q p) (chartVariationCovariantDerivative Γ q A p) (B p) +
        G (p.1, q p) (A p) (chartVariationCovariantDerivative Γ q B p)) p.2 := by
  obtain ⟨s, t⟩ := p
  have hGc := (hasFDerivAt_timeSlice (F := G) (t := s) (x := q (s, t)) hG).comp_hasDerivAt t
    (hasDerivAt_slice_right hq)
  have hd := hGc.clm_apply₂_add_correction (H := 0) (hasDerivAt_slice_right hA)
    (hasDerivAt_slice_right hB) (by simpa only [Function.comp_apply, zero_apply, add_zero] using h)
  simpa only [Function.comp_apply, chartVariationCovariantDerivative_apply, zero_apply, add_zero]
    using hd

/-- The time derivative of a chart pairing differentiates both fields covariantly and
adds the explicit time derivative of the metric. -/
theorem _root_.DifferentiableAt.hasDerivAt_chartTime_pairing {A B : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hq : DifferentiableAt ℝ q p) (hA : DifferentiableAt ℝ A p)
    (hB : DifferentiableAt ℝ B p) (hG : DifferentiableAt ℝ G (p.1, q p))
    (h : spatialFDeriv (𝕜 := ℝ) G (q p) p.1 (fderiv ℝ q p (1, 0)) (A p) (B p) =
      G (p.1, q p) (Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (A p)) (B p) +
      G (p.1, q p) (A p) (Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (B p))) :
    HasDerivAt (fun r ↦ G (r, q (r, p.2)) (A (r, p.2)) (B (r, p.2)))
      (G (p.1, q p) (chartTimeCovariantDerivative Γ q A p) (B p) +
        G (p.1, q p) (A p) (chartTimeCovariantDerivative Γ q B p) +
        timeFDeriv G p.1 (q p) (A p) (B p)) p.1 := by
  obtain ⟨s, t⟩ := p
  have hGc := hasDerivAt_comp_prodMk (F := G) (γ := fun r ↦ q (r, t)) (t := s) hG
    (hasDerivAt_parameterCurve hq)
  have hd := hGc.clm_apply₂_add_correction (H := timeFDeriv G s (q (s, t)))
    (hasDerivAt_parameterCurve hA) (hasDerivAt_parameterCurve hB) (by
      simp only [timeFDeriv_apply, add_apply]
      rw [h]
      ring)
  simpa only [Prod.mk.eta, timeFDeriv_apply, chartTimeCovariantDerivative_apply] using hd

end

/-- For a symmetric connection, the mixed coordinate covariant velocities in two directions
agree. -/
theorem chartCovariantDerivative_velocity_comm
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E) (d₁ d₂ : ℝ × ℝ)
    {p : ℝ × ℝ} (hq : ContDiffAt ℝ 2 q p)
    (hΓ : ∀ v w, Γ (p.1, q p) v w = Γ (p.1, q p) w v) :
    chartCovariantDerivative Γ q (fun r ↦ fderiv ℝ q r d₁) d₂ p =
      chartCovariantDerivative Γ q (fun r ↦ fderiv ℝ q r d₂) d₁ p := by
  rw [chartCovariantDerivative_apply, chartCovariantDerivative_apply,
    fderiv_fderiv_apply_comm hq (by rw [minSmoothness_of_isRCLikeNormedField]) d₁ d₂,
    hΓ _ (fderiv ℝ q p d₁)]

/-- For a symmetric connection, the two mixed coordinate covariant velocities agree. -/
theorem chartVariationCovariantDerivative_timeVelocity_eq
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E)
    {p : ℝ × ℝ} (hq : ContDiffAt ℝ 2 q p)
    (hΓ : ∀ v w, Γ (p.1, q p) v w = Γ (p.1, q p) w v) :
    chartVariationCovariantDerivative Γ q (fun r ↦ fderiv ℝ q r (1, 0)) p =
      chartTimeCovariantDerivative Γ q (fun r ↦ fderiv ℝ q r (0, 1)) p :=
  chartCovariantDerivative_velocity_comm Γ q (1, 0) (0, 1) hq hΓ

/-- The mixed commutator in a chart is the spatial curvature expression minus the explicit
time derivative of the connection applied to the variation velocity and the field. -/
theorem chartVariationCovariantDerivative_chartTimeCovariantDerivative_sub
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q W : ℝ × ℝ → E)
    {p : ℝ × ℝ} (hq : ContDiffAt ℝ 2 q p) (hW : ContDiffAt ℝ 2 W p)
    (hΓ : DifferentiableAt ℝ Γ (p.1, q p)) :
    let z := (p.1, q p)
    let u := fderiv ℝ q p (1, 0)
    let v := fderiv ℝ q p (0, 1)
    chartVariationCovariantDerivative Γ q (chartTimeCovariantDerivative Γ q W) p -
        chartTimeCovariantDerivative Γ q (chartVariationCovariantDerivative Γ q W) p =
      fderiv ℝ Γ z (0, v) u (W p) - fderiv ℝ Γ z (0, u) v (W p) +
        Γ z v (Γ z u (W p)) - Γ z u (Γ z v (W p)) - fderiv ℝ Γ z (1, 0) v (W p) := by
  dsimp only
  have hdq := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hdW := (hW.differentiableAt (by norm_num)).hasFDerivAt
  have hA := hq.hasFDerivAt_fderiv_apply le_rfl (1, 0)
  have hY := hq.hasFDerivAt_fderiv_apply le_rfl (0, 1)
  have hWt := hW.hasFDerivAt_fderiv_apply le_rfl (1, 0)
  have hWv := hW.hasFDerivAt_fderiv_apply le_rfl (0, 1)
  have hgraph : HasFDerivAt (fun r : ℝ × ℝ ↦ (r.1, q r))
      ((fst ℝ ℝ ℝ).prod (fderiv ℝ q p)) p := (fst ℝ ℝ ℝ).hasFDerivAt.prodMk hdq
  have hconn := hΓ.hasFDerivAt.comp p hgraph
  have ht := (hWt.add ((hconn.clm_apply hA).clm_apply hdW)).fderiv
  have hv := (hWv.add ((hconn.clm_apply hY).clm_apply hdW)).fderiv
  -- Fold the product-rule expressions into the two named covariant derivatives.
  change fderiv ℝ (chartTimeCovariantDerivative Γ q W) p = _ at ht
  change fderiv ℝ (chartVariationCovariantDerivative Γ q W) p = _ at hv
  have heq : ((1 : ℝ), fderiv ℝ q p (1, 0)) =
      (1, (0 : E)) + (0, fderiv ℝ q p (1, 0)) := by simp
  have htwo : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by rw [minSmoothness_of_isRCLikeNormedField]
  -- The two Fréchet derivative equations rewrite the linear maps before their evaluation.
  change fderiv ℝ (chartTimeCovariantDerivative Γ q W) p (0, 1) +
      Γ (p.1, q p) (fderiv ℝ q p (0, 1)) (chartTimeCovariantDerivative Γ q W p) -
    (fderiv ℝ (chartVariationCovariantDerivative Γ q W) p (1, 0) +
      Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (chartVariationCovariantDerivative Γ q W p)) = _
  rw [ht, hv]
  simp only [add_apply, comp_apply, Function.comp_apply, flip_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst']
  rw [hW.isSymmSndFDerivAt htwo (0, 1) (1, 0), hq.isSymmSndFDerivAt htwo (0, 1) (1, 0), heq]
  simp only [chartTimeCovariantDerivative_apply, chartVariationCovariantDerivative_apply,
    map_add, add_apply]
  abel

end TauCeti
