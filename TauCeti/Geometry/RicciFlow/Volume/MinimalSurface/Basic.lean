/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Slope
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.MinimalSurface
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Volume
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Volume.Immersion
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.GaussBonnet.Closed.OrientationCover
import TauCeti.Geometry.Manifold.Riemannian.Immersion.TangentialTrace.Ricci
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Area decay of compact minimal surfaces under Ricci flow

At a time when a compact immersed surface is minimal in a three-dimensional Ricci flow,
its fixed-map area derivative is bounded above by minus half the intrinsic scalar integral
and minus half the ambient scalar lower bound times its area. This is the smooth immersion
part of the least-sphere area comparison.

For a closed oriented surface, Gauss–Bonnet gives the upper bound
`-2πχ - (ρ / 2) A` for the derivative of `immersionVolume`, with Euler characteristic
`χ` and ambient scalar lower bound `ρ`. If a smooth minimal member attains the area
infimum of a fixed `C¹` family, the forward slopes of the infimum are eventually
strictly below the corresponding expression at its area plus any positive error.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11 and Claim 18.12.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {f : M → N} {G : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {S : Set ℝ} {t : ℝ}

open Bundle.ContMDiffRiemannianMetric

namespace IsRicciFlowOn

variable (hf : ContMDiff I J ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
variable [CompactSpace M]

/-- At a minimal time slice the fixed-immersion area derivative is at most
minus half the total intrinsic scalar curvature, minus half an ambient scalar lower bound
times the area. For a sphere the total intrinsic scalar integral is given by Gauss–Bonnet. -/
theorem
  exists_hasDerivAt_riemannianTotalVolume_pullback_le_of_forall_immersionMeanCurvatureVector_eq_zero
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 3)
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨((G t).pullback f (by simpa using hf) hinj).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := I) (leviCivitaConnection J N) f x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f x)) :
    ∃ d : ℝ, HasDerivAt (fun τ ↦ riemannianTotalVolume I
      (WithMetric (((G τ).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj))) d t ∧
      d ≤ -(∫ x, ((G t).pullback f (by simpa using hf) hinj).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I
          (WithMetric (((G t).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj))) / 2 -
        ρ / 2 * riemannianTotalVolume I
          (WithMetric (((G t).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj)) := by
  let m (τ : ℝ) := ((G τ).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj
  let μ := riemannianVolume I (WithMetric (m t))
  let m₀ := (G t).pullback f (by simpa using hf) hinj
  let trace (x : WithMetric (m t)) :=
    (G t).toRiemannianMetric.metricTracePullback f hinj (G t).ricciTensor x.ofWithMetric
  have htrace : Integrable trace μ :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_metricTracePullback_ricciTensor (hf.of_le (by simp)) hinj (G t)).comp
        WithMetric.continuous_ofWithMetric)
      (HasCompactSupport.of_compactSpace _)
  have hder := hasDerivAt_riemannianTotalVolume_pullback_of_ricciFlow
    (G := G) (hf.of_le (by simp)) hinj (t₀ := t)
    (fun x ↦ (hflow.isSmoothMetricFamilyOn.contMDiffAt
      (mem_interior_iff_mem_nhds.mp ht) (f x)).of_le (by simp))
    (fun x u v ↦ by simpa only [(G t).ricciTensor_def] using
      (hflow.isRicciFlowAt ht).hasDerivAt (f x) u v)
  refine ⟨-(∫ x, trace x ∂μ), ?_, ?_⟩
  · have hRic : (G t).ricciTensor =
        letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
        (leviCivitaConnection J N).ricciTensor := funext (G t).ricciTensor_def
    simpa only [m, μ, trace, hRic, integral_neg] using hder
  have hint : Integrable (fun x : WithMetric (m t) ↦ m₀.scalarCurvature x.ofWithMetric) μ :=
    Continuous.integrable_of_hasCompactSupport
      (m₀.continuous_scalarCurvature.comp WithMetric.continuous_ofWithMetric)
      (HasCompactSupport.of_compactSpace _)
  have htrace_bound :=
   add_div_two_le_metricTracePullback_ricciTensor_of_immersionMeanCurvatureVector_eq_zero
      (G t) hf hinj hE hF
  have hpoint (x : WithMetric (m t)) :
      ρ / 2 + m₀.scalarCurvature x.ofWithMetric / 2 ≤ trace x := by
    have h := htrace_bound x.ofWithMetric (hmin _)
    dsimp only [m₀, trace]
    linarith only [h, hρ x.ofWithMetric]
  have hbound : (∫ x, ρ / 2 + m₀.scalarCurvature x.ofWithMetric / 2 ∂μ) ≤ ∫ x, trace x ∂μ :=
    integral_mono ((integrable_const (ρ / 2)).add (hint.div_const 2)) htrace hpoint
  rw [integral_add (integrable_const _) (hint.div_const 2), integral_const, integral_div] at hbound
  rw [riemannianTotalVolume_def]
  simp only [μ, smul_eq_mul] at hbound
  linarith only [hbound]

end IsRicciFlowOn

end TauCeti

namespace TauCeti.IsRicciFlowOn

variable {E M : Type} {F K N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {G : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {S : Set ℝ} {t : ℝ}

/-- At an interior time when a closed oriented immersed surface is minimal,
its area derivative is at most `-2πχ - (ρ / 2) A`, where `ρ` is a lower bound for the
ambient scalar curvature along the surface and `χ` is the Euler characteristic. -/
theorem exists_hasDerivAt_immersionVolume_le_of_forall_immersionMeanCurvatureVector_eq_zero
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) J f x))
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hF : Module.finrank ℝ F = 3)
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        ⟨((G t).pullback f (by simpa using hf) hinj).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := 𝓘(ℝ, E)) (leviCivitaConnection J N) f x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f x)) :
    let _ := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    let A (τ : ℝ) := immersionVolume (G τ) f (hf.of_le (by simp)) hinj o
    ∃ d : ℝ, HasDerivAt A d t ∧ d ≤ -(2 * Real.pi * (eulerChar M : ℝ)) - ρ / 2 * A t := by
  intro cw A
  let g := (G t).pullback f (by simpa using hf) hinj
  let lower (τ : ℝ) := ((G τ).ofLE (m := 1) (by simp)).pullback f (hf.of_le (by simp)) hinj
  have hA : (fun τ ↦ riemannianTotalVolume 𝓘(ℝ, E) (WithMetric (lower τ))) = A := by
    funext τ
    exact (immersionVolume_eq_riemannianTotalVolume_ofLE (r := 1) (G τ)
      (by simp) f (hf.of_le (by simp)) (hf.of_le (by simp)) hinj o).symm
  have hlow : lower t = g.ofLE (m := 1) (by simp) := by
    ext x u v
    simp only [lower, g, ContMDiffRiemannianMetric.ofLE_inner,
      ContMDiffRiemannianMetric.pullback_inner]
  have hE : Module.finrank ℝ E = 2 := o.card_eq.symm
  have hcurv : (∫ x : WithMetric (lower t), g.scalarCurvature x.ofWithMetric
      ∂riemannianVolume 𝓘(ℝ, E) (WithMetric (lower t))) / 2 =
      2 * Real.pi * (eulerChar M : ℝ) := by
    borelize M
    rw [hlow, WithMetric.integral_comp_ofWithMetric, g.riemannianVolume_ofLE,
      ← WithMetric.integral_comp_ofWithMetric g]
    linarith only [g.integral_scalarCurvature_eq_four_pi_mul_eulerChar hE]
  obtain ⟨d, hd, hle⟩ :=
  exists_hasDerivAt_riemannianTotalVolume_pullback_le_of_forall_immersionMeanCurvatureVector_eq_zero
    hf hinj hflow ht hE hF hmin hρ
  refine ⟨d, ?_, ?_⟩
  · rw [← hA]
    exact hd
  -- The bound from the variation theorem uses the same metrics as the local bindings.
  have hle' : d ≤ -(∫ x : WithMetric (lower t), g.scalarCurvature x.ofWithMetric
      ∂riemannianVolume 𝓘(ℝ, E) (WithMetric (lower t))) / 2 -
      ρ / 2 * riemannianTotalVolume 𝓘(ℝ, E) (WithMetric (lower t)) := hle
  rwa [neg_div, hcurv, congrFun hA t] at hle'

/-- If a smooth minimal immersion attains the area infimum of a fixed `C¹` family at an
interior time, the forward slopes of the infimum are eventually below
`-2πχ - (ρ / 2) A + ε` for every `ε > 0`. -/
theorem eventually_slope_iInf_immersionVolume_lt_of_forall_immersionMeanCurvatureVector_eq_zero
    {ι : Type*} (f : ι → M → N) (hf : ∀ i, ContMDiff 𝓘(ℝ, E) J 1 (f i))
    (hinj : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, E) J (f i) x))
    (hflow : IsRicciFlowOn G S) (ht : t ∈ interior S)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hF : Module.finrank ℝ F = 3)
    (i : ι) (hfi : ContMDiff 𝓘(ℝ, E) J ∞ (f i))
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(G t).toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        ⟨((G t).pullback (f i) (by simpa using hfi) (hinj i)).toRiemannianMetric⟩
      ∀ x, immersionMeanCurvatureVector (I := 𝓘(ℝ, E)) (leviCivitaConnection J N) (f i) x = 0)
    {ρ : ℝ} (hρ : ∀ x, ρ ≤ (G t).scalarCurvature (f i x)) :
    let _ := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    let A (j : ι) (τ : ℝ) := immersionVolume (G τ) (f j) (hf j) (hinj j) o
    (∀ j, A i t ≤ A j t) →
      let W (τ : ℝ) := ⨅ j, A j τ
      ∀ ε > 0, ∀ᶠ τ in 𝓝[>] t,
        slope W t τ < -(2 * Real.pi * (eulerChar M : ℝ)) - ρ / 2 * W t + ε := by
  intro cw A hleast W ε hε
  have hA : (fun τ ↦ immersionVolume (G τ) (f i) (hfi.of_le (by simp)) (hinj i) o) = A i :=
    rfl
  obtain ⟨d, hd, hle⟩ :=
    exists_hasDerivAt_immersionVolume_le_of_forall_immersionMeanCurvatureVector_eq_zero
      hfi (hinj i) hflow ht o hF hmin hρ
  have hleast' : IsLeast (Set.range fun j ↦ A j t) (A i t) :=
    ⟨⟨i, rfl⟩, Set.forall_mem_range.mpr hleast⟩
  have hWt : W t = A i t := hleast'.isGLB.iInf_eq
  have hbdd (τ : ℝ) : BddBelow (Set.range fun j ↦ A j τ) :=
    ⟨0, Set.forall_mem_range.mpr fun j ↦ immersionVolume_nonneg _ _ _ _ _⟩
  rw [hA] at hd hle
  apply hd.hasDerivWithinAt.eventually_slope_lt_of_eventually_le hWt
    (Filter.Eventually.of_forall fun τ ↦ ciInf_le (hbdd τ) i)
  rw [hWt]
  exact lt_add_of_le_of_pos hle hε

end TauCeti.IsRicciFlowOn
