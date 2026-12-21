/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Bilinear
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Derivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul

/-!
# Levi-Civita connection variation under Ricci flow

The metric equation gives the first variation `-2 Ric + a g`, where `a` is spatially constant.
The Levi-Civita connection annihilates `a g`. The Koszul variation gives the connection velocity
as three covariant derivatives of Ricci, including the unforced case `a = 0`.

## References

* P. Topping, *Lectures on the Ricci Flow*, §2.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)

/-- The Ricci-flow metric equation at a fixed point, with velocity expressed as a
continuous bilinear map. -/
theorem hasDerivAt_metric_apply_apply_of_ricciFlow
    {cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov₀ ∞] {t : ℝ} (x : M) (u v : TangentSpace I x)
    (hflow : HasDerivAt (fun s ↦ g (s, x) u v) (-2 * cov₀.ricciTensor x u v) t) :
    HasDerivAt (fun s ↦ g.metric s x u v)
      (((-2 : ℝ) • (cov₀.ricciTensor x).toContinuousBilinearMap) u v) t := by
  simpa only [g.metric_apply, _root_.smul_apply, LinearMap.toContinuousBilinearMap_apply,
    smul_eq_mul] using hflow

variable
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [CovariantDerivative.ContMDiffCovariantDerivative (cov t) ∞]

/-- The Ricci-flow metric equation is the forced equation with coefficient zero. -/
theorem hasDerivAt_add_zero_mul_metric_of_ricciFlow
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * D.ricciTensor y u v) t)
    (y : M) (u v : TangentSpace I y) :
    HasDerivAt (fun s ↦ g (s, y) u v)
      (-2 * D.ricciTensor y u v + (0 : ℝ) * g (t, y) u v) t := by
  simpa only [zero_mul, add_zero] using hflow y u v

/-- The first metric variation for the Ricci equation with spatially constant metric forcing. -/
theorem variation_eq_neg_two_smul_ricciTensor_add_smul_metric (a : ℝ)
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * D.ricciTensor y u v + a * g (t, y) u v) t) :
    g.variation t 1 =
      (-2 : ℝ) • (fun y ↦ (D.ricciTensor y).toContinuousBilinearMap) +
        a • (fun y ↦ g.metric t y) := by
  funext y
  ext u v
  have h := (g.hasDerivAt_apply_apply_comp (c := id) (t := t) mdifferentiableAt_id y u v).unique
    (hflow y u v)
  simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, smul_eq_mul, LinearMap.toContinuousBilinearMap_apply,
    g.metric_apply] using h

/-- The first metric variation for unforced Ricci flow is `-2 Ric`. -/
theorem variation_eq_neg_two_smul_ricciTensor
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * D.ricciTensor y u v) t) :
    g.variation t 1 = (-2 : ℝ) • fun y ↦ (D.ricciTensor y).toContinuousBilinearMap := by
  have h := g.variation_eq_neg_two_smul_ricciTensor_add_smul_metric
    0 (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow)
  funext y
  ext u v
  simpa only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
    using congrArg (fun B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ ↦ B u v) (congrFun h y)

/-- The covariant derivative of the forced metric velocity is `-2 ∇ Ric`. -/
theorem derivBilinearTensor_variation_of_ricciFlow_add_metric (a : ℝ)
    {D : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative D ∞]
    (hcov : (g.metric t).IsMetricCompatible D)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * D.ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) (u v w : TangentSpace I x) :
    D.derivBilinearTensor (g.variation t 1) x u v w =
      -2 * D.derivRicciTensor x u v w := by
  let B := (-2 : ℝ) • fun y ↦ (D.ricciTensor y).toContinuousBilinearMap
  let G := fun y ↦ g.metric t y
  have hBs := D.contMDiff_ricciTensor.const_smul_section (a := (-2 : ℝ))
  have hGs := (g.metric t).contMDiff
  have hB := hBs.mdifferentiableAt (x := x) (by simp)
  have hG := hGs.mdifferentiableAt (x := x) (by simp)
  have hGa := (hGs.const_smul_section (a := a)).mdifferentiableAt (x := x) (by simp)
  have hzero : D.bilinear (a • G) x w u v = 0 := by
    rw [D.bilinear.isCovariantDerivativeOnUniv.smul_const a hG,
      hcov.bilinear_metric_eq_zero]
    simp only [Pi.zero_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero]
  have h := congrArg
    (fun K : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ K w u v)
    (D.bilinear.isCovariantDerivativeOnUniv.add (σ := B) (σ' := a • G) hB hGa)
  simp only [add_apply, hzero, add_zero] at h
  rw [D.bilinear_apply (mdifferentiableAt_add_section hB hGa),
    D.bilinear_apply hB] at h
  rw [g.variation_eq_neg_two_smul_ricciTensor_add_smul_metric a hflow]
  simpa only [B, G, derivBilinearTensor_const_smul, ← derivRicciTensor_def] using h

/-- A spatially constant multiple of the metric in the Ricci equation leaves the
Levi-Civita connection velocity equal to the three covariant derivatives of Ricci. -/
theorem apply_deriv_difference_eq_neg_derivRicciTensor_sub_add_of_ricciFlow_add_metric (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (y : M) (u v w : TangentSpace I y) :
    g (t, y) (deriv (fun s ↦ (cov s).difference (cov t) y) t u v) w =
      -(cov t).derivRicciTensor y u w v - (cov t).derivRicciTensor y v w u +
        (cov t).derivRicciTensor y v u w := by
  have heq := g.two_mul_apply_deriv_difference_eq_derivBilinearTensor
    (c := id) (t := t) mdifferentiableAt_id hcov y u v w
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] at heq
  simp only [g.derivBilinearTensor_variation_of_ricciFlow_add_metric
    a hcov.self_of_nhds.isMetricCompatible hflow] at heq
  linarith

/-- The actual Levi-Civita connection velocity under Ricci flow is given by the three
covariant derivatives of Ricci in the Koszul variation formula. -/
theorem apply_deriv_difference_eq_neg_derivRicciTensor_sub_add
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (y : M) (u v w : TangentSpace I y) :
    g (t, y) (deriv (fun s ↦ (cov s).difference (cov t) y) t u v) w =
      -(cov t).derivRicciTensor y u w v - (cov t).derivRicciTensor y v w u +
        (cov t).derivRicciTensor y v u w :=
  g.apply_deriv_difference_eq_neg_derivRicciTensor_sub_add_of_ricciFlow_add_metric
    0 hcov (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow) y u v w

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
