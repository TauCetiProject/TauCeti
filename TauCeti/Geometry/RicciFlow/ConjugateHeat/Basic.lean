/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.Variation
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.RicciFlow.Equation
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Integration of the conjugate heat equation along Ricci flow

On a manifold without boundary, a test function with common compact spatial support
has an evolving-volume pairing derivative that moves the Laplacian to the test
function and retains the conjugate-heat residual. For a solution of
`∂ₜu = -Δu + Scal u`, the pairing against `v` has derivative `∫ (∂ₜv - Δv) u dV`.
On a compact manifold this gives conservation of total mass and constant pairing with
a forward heat solution. Pairing with a forward heat subsolution is nonincreasing
when the conjugate-heat density is nonnegative.

All integrals use the native Riemannian volume at the corresponding time.
Only the monotonicity statement requires a nonnegative density. Time-set conclusions assume
continuity of the actual pairing on the set and the differential hypotheses only on its interior.
No orientation is needed.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Function
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {u : ℝ → M → ℝ} {t₀ : ℝ}

section Boundaryless

variable [I.Boundaryless]

omit [I.Boundaryless] in
private theorem pairing_deriv_residual {K : Set M} {v : ℝ → M → ℝ}
    (hzero : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, v t x = 0)
    (hu : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hv : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t₀, x))
    (x : WithMetric (g t₀)) :
    deriv (fun t ↦ v t x.ofWithMetric * u t x.ofWithMetric) t₀ -
      (g t₀).scalarCurvature x.ofWithMetric * (v t₀ x.ofWithMetric * u t₀ x.ofWithMetric) =
    deriv (fun t ↦ v t x.ofWithMetric) t₀ * u t₀ x.ofWithMetric +
      v t₀ x.ofWithMetric * (deriv (fun t ↦ u t x.ofWithMetric) t₀ -
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) := by
  by_cases hx : x.ofWithMetric ∈ K
  · rw [deriv_fun_mul ((hv _ hx).differentiableAt_slice_fst one_ne_zero)
      ((hu _ hx).differentiableAt_slice_fst one_ne_zero)]
    ring
  · have hvz : (fun t ↦ v t x.ofWithMetric) =ᶠ[𝓝 t₀] fun _ ↦ 0 :=
      hzero.mono fun t h ↦ h _ hx
    have hpz : (fun t ↦ v t x.ofWithMetric * u t x.ofWithMetric) =ᶠ[𝓝 t₀] fun _ ↦ 0 :=
      hvz.mono fun _ h ↦ by simp only [h, zero_mul]
    simp only [hvz.deriv_eq, hpz.deriv_eq, deriv_const, hzero.self_of_nhds _ hx, zero_mul,
      mul_zero, sub_zero, add_zero]

section CommonSupport

variable [LindelofSpace M]

/-- Green's identity transfers the Laplacian between the two factors at a fixed metric. -/
private theorem integral_pairing_eq_heat_add_residual
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f v a b c : WithMetric g₀ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (hvc : HasCompactSupport v) (hbc : HasCompactSupport b)
    (hb : Continuous b) (hva : Continuous (fun x ↦ v x * (a x - c x))) :
    (∫ x, b x * f x + v x * (a x - c x) ∂riemannianVolume I (WithMetric g₀)) =
      (∫ x, (b x - Manifold.laplaceBeltrami I v x) * f x
        ∂riemannianVolume I (WithMetric g₀)) +
      ∫ x, v x * (a x + Manifold.laplaceBeltrami I f x - c x)
        ∂riemannianVolume I (WithMetric g₀) := by
  let μ := riemannianVolume I (WithMetric g₀)
  have hi₁ : Integrable (b * f) μ :=
    (hb.mul hf.continuous).integrable_of_hasCompactSupport hbc.mul_right
  have hi₂ : Integrable (Manifold.laplaceBeltrami I v * f) μ :=
    ((Manifold.continuous_laplaceBeltrami hv).mul hf.continuous).integrable_of_hasCompactSupport
      (hvc.laplaceBeltrami I).mul_right
  have hi₃ : Integrable (fun x ↦ v x * (a x - c x)) μ :=
    hva.integrable_of_hasCompactSupport hvc.mul_right
  have hi₄ : Integrable (v * Manifold.laplaceBeltrami I f) μ :=
    (hv.continuous.mul (Manifold.continuous_laplaceBeltrami hf)).integrable_of_hasCompactSupport
      hvc.mul_right
  have hgreen := Manifold.integral_mul_laplaceBeltrami_right_eq_left hv hvc hf
  simp only [Pi.mul_def] at hi₁ hi₂ hi₃ hi₄ hgreen
  have hres (x : WithMetric g₀) :
      v x * (a x + Manifold.laplaceBeltrami I f x - c x) =
        v x * (a x - c x) + v x * Manifold.laplaceBeltrami I f x := by
    ring
  simp_rw [sub_mul, hres]
  rw [integral_add hi₁ hi₃, integral_sub hi₁ hi₂, integral_add hi₃ hi₄, hgreen]
  ring

/-- The pairing derivative along Ricci flow is the forward heat pairing plus the test
function paired with the conjugate-heat residual. The test has common compact spatial support. -/
theorem hasDerivAt_integral_mul_riemannianVolume_of_ricciFlow_of_common_compact_support
    {K : Set M} {v : ℝ → M → ℝ} (hK : IsCompact K)
    (hzero : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, v t x = 0)
    (hg : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : ∀ x ∈ K, ∀ v w, HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (g t₀).ricciTensor x v w) t₀)
    (hu : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hv : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀)) (hv₂ : ContMDiff I 𝓘(ℝ) 2 (v t₀)) :
    HasDerivAt (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))
      ((∫ x, (deriv (fun t ↦ v t x.ofWithMetric) t₀ -
        Manifold.laplaceBeltrami I (v t₀ ∘ WithMetric.ofWithMetric) x) * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) +
        ∫ x, v t₀ x.ofWithMetric * (deriv (fun t ↦ u t x.ofWithMetric) t₀ +
          Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x -
          (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric)
          ∂riemannianVolume I (WithMetric (g t₀))) t₀ := by
  have hv' := contMDiffAt_uncurry_of_eventually_const_off hK.isClosed hzero hv
  have hvc := HasCompactSupport.intro hK (fun x hx ↦ hzero.self_of_nhds x hx)
  have hDc : HasCompactSupport (fun x ↦ deriv (fun t ↦ v t x) t₀) :=
    hK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_deriv_slice_fst_subset hK.isClosed hzero)
  have hprodZero : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, v t x * u t x = 0 :=
    hzero.mono fun t ht x hx ↦ by rw [ht x hx, zero_mul]
  have h := hasDerivAt_integral_riemannianVolume_of_ricciFlow_of_isCompact
    (g := g) (u := fun t x ↦ v t x * u t x) hK hprodZero hg
    (fun x hx v w ↦ by simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using hflow x hx v w)
    (fun x hx ↦ (hv x hx).mul (hu x hx))
  simp only [pairing_deriv_residual (g := g) hzero hu hv] at h
  have hp := WithMetric.continuous_ofWithMetric (g := g t₀)
  have hsp := WithMetric.contMDiff_ofWithMetric (g := g t₀) (k := 2)
  have hweighted :=
    continuous_mul_deriv_slice_fst_of_zero_off hK.isClosed hv₂.continuous hzero.self_of_nhds hu
  have hweight :
      Continuous (fun x : WithMetric (g t₀) ↦ v t₀ x.ofWithMetric *
        (deriv (fun t ↦ u t x.ofWithMetric) t₀ -
          (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric)) := by
    simp_rw [mul_sub]
    exact (hweighted.comp hp).sub
      ((hv₂.continuous.comp hp).mul (((g t₀).continuous_scalarCurvature.comp hp).mul
        (hu₂.continuous.comp hp)))
  have hpair := integral_pairing_eq_heat_add_residual (g t₀) (hu₂.comp hsp) (hv₂.comp hsp)
    (hvc.comp_ofWithMetric (g := g t₀)) (hDc.comp_ofWithMetric (g := g t₀))
    ((continuous_deriv_slice_fst_of_contMDiffAt hv').comp hp) hweight
  simp only [Function.comp_apply] at hpair
  rw [hpair] at h
  exact h

/-- **Duality for the heat and conjugate-heat operators.** Pairing a conjugate-heat
solution `u` with a test function `v` moves the spatial Laplacian onto `v`:
`d/dt ∫ v u dV = ∫ (∂ₜv - Δv) u dV`. The test has common compact spatial support near the base
time. -/
theorem hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_common_compact_support
    {K : Set M} {v : ℝ → M → ℝ} (hK : IsCompact K)
    (hzero : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, v t x = 0)
    (hg : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : ∀ x ∈ K, ∀ v w, HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (g t₀).ricciTensor x v w) t₀)
    (hu : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hv : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀)) (hv₂ : ContMDiff I 𝓘(ℝ) 2 (v t₀))
    (hheat : ∀ x : WithMetric (g t₀), x.ofWithMetric ∈ K → deriv (fun t ↦ u t x.ofWithMetric) t₀ =
      -Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x +
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) :
    HasDerivAt (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))
      (∫ x, (deriv (fun t ↦ v t x.ofWithMetric) t₀ -
        Manifold.laplaceBeltrami I (v t₀ ∘ WithMetric.ofWithMetric) x) * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) t₀ := by
  have hres (x : WithMetric (g t₀)) :
      v t₀ x.ofWithMetric * (deriv (fun t ↦ u t x.ofWithMetric) t₀ +
        Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x -
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) = 0 := by
    by_cases hx : x.ofWithMetric ∈ K
    · rw [hheat x hx]
      ring
    · rw [hzero.self_of_nhds _ hx, zero_mul]
  simpa only [hres, integral_zero, add_zero] using
    hasDerivAt_integral_mul_riemannianVolume_of_ricciFlow_of_common_compact_support
      hK hzero hg hflow hu hv hu₂ hv₂

end CommonSupport

end Boundaryless

variable [CompactSpace M]

/-- On a compact manifold, the pairing derivative along Ricci flow is the forward heat
pairing plus the test function paired with the conjugate-heat residual.
Only the base-time slices need be `C²`. -/
theorem hasDerivAt_integral_mul_riemannianVolume_of_ricciFlow [I.Boundaryless]
    {v : ℝ → M → ℝ}
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : IsRicciFlowAt g t₀)
    (hu : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hv : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀)) (hv₂ : ContMDiff I 𝓘(ℝ) 2 (v t₀)) :
    HasDerivAt (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))
      ((∫ x, (deriv (fun t ↦ v t x.ofWithMetric) t₀ -
        Manifold.laplaceBeltrami I (v t₀ ∘ WithMetric.ofWithMetric) x) * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) +
        ∫ x, v t₀ x.ofWithMetric * (deriv (fun t ↦ u t x.ofWithMetric) t₀ +
          Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x -
          (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric)
          ∂riemannianVolume I (WithMetric (g t₀))) t₀ :=
  hasDerivAt_integral_mul_riemannianVolume_of_ricciFlow_of_common_compact_support
    isCompact_univ (Eventually.of_forall fun _ _ hx ↦ (hx trivial).elim)
    (fun x _ ↦ hg x) (fun x _ ↦ hflow.hasDerivAt x) (fun x _ ↦ hu x) (fun x _ ↦ hv x) hu₂ hv₂

/-- **Duality for the heat and conjugate-heat operators.** Pairing a conjugate-heat
solution `u` with a test function `v` moves the spatial Laplacian onto `v`:
`d/dt ∫ v u dV = ∫ (∂ₜv - Δv) u dV`. The manifold is compact and only the base-time
slices need be `C²`. -/
theorem hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat [I.Boundaryless]
    {v : ℝ → M → ℝ}
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : IsRicciFlowAt g t₀)
    (hu : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hv : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀)) (hv₂ : ContMDiff I 𝓘(ℝ) 2 (v t₀))
    (hheat : ∀ x : WithMetric (g t₀), deriv (fun t ↦ u t x.ofWithMetric) t₀ =
      -Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x +
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) :
    HasDerivAt (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))
      (∫ x, (deriv (fun t ↦ v t x.ofWithMetric) t₀ -
        Manifold.laplaceBeltrami I (v t₀ ∘ WithMetric.ofWithMetric) x) * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) t₀ :=
  hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_common_compact_support
    isCompact_univ (Eventually.of_forall fun _ _ hx ↦ (hx trivial).elim)
    (fun x _ ↦ hg x) (fun x _ ↦ hflow.hasDerivAt x) (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    hu₂ hv₂ (fun x _ ↦ hheat x)

/-- On a compact manifold without boundary, a conjugate-heat solution along Ricci flow
has total mass derivative zero. No positivity or unit-mass normalization is assumed. -/
theorem hasDerivAt_integral_riemannianVolume_zero_of_conjugateHeat [I.Boundaryless]
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hflow : IsRicciFlowAt g t₀)
    (hu : ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀))
    (hheat : ∀ x : WithMetric (g t₀), deriv (fun t ↦ u t x.ofWithMetric) t₀ =
      -Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x +
        (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) :
    HasDerivAt (fun t ↦ ∫ x, u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t)))
      0 t₀ := by
  simpa only [one_mul, deriv_const, comp_def, Manifold.laplaceBeltrami_const,
    sub_self, zero_mul, integral_zero] using
    hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat (v := fun _ _ ↦ 1) hg hflow hu
      (fun _ ↦ contMDiffAt_const) hu₂ contMDiff_const hheat

/-- A forward heat solution and a conjugate-heat solution have constant pairing against
the evolving Riemannian volume on any convex time set. Continuity is required through the endpoints;
the flow and heat equations are only assumed at interior times. Neither solution needs a sign. -/
theorem integral_mul_riemannianVolume_eq_of_heat_conjugateHeat [I.Boundaryless]
    {v : ℝ → M → ℝ} {s : Set ℝ} (hsc : Convex ℝ s)
    (hcont : ContinuousOn (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) s)
    (hg : ∀ t ∈ interior s, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ interior s, IsRicciFlowAt g t)
    (hu : ∀ t ∈ interior s, ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hv : ∀ t ∈ interior s, ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t, x))
    (hu₂ : ∀ t ∈ interior s, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hv₂ : ∀ t ∈ interior s, ContMDiff I 𝓘(ℝ) 2 (v t))
    (hheat : ∀ t ∈ interior s, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hvheat : ∀ t ∈ interior s, ∀ x : WithMetric (g t), deriv (fun τ ↦ v τ x.ofWithMetric) t =
      Manifold.laplaceBeltrami I (v t ∘ WithMetric.ofWithMetric) x)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    (∫ x, v a x.ofWithMetric * u a x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g a))) =
      ∫ x, v b x.ofWithMetric * u b x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g b)) := by
  have hd (t : ℝ) (ht : t ∈ interior s) : HasDerivAt
      (fun τ ↦ ∫ x, v τ x.ofWithMetric * u τ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g τ))) 0 t := by
    simpa only [hvheat t ht, sub_self, zero_mul, integral_zero] using
      hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat
        (hg t ht) (hflow t ht) (hu t ht) (hv t ht) (hu₂ t ht) (hv₂ t ht) (hheat t ht)
  have hdiff : DifferentiableOn ℝ
      (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t))) (interior s) :=
    fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg hsc hcont hdiff fun t ht ↦ (hd t ht).deriv.ge
  have hanti := antitoneOn_of_deriv_nonpos hsc hcont hdiff fun t ht ↦ (hd t ht).deriv.le
  rcases le_total a b with hab | hab
  · exact le_antisymm (hmono ha hb hab) (hanti ha hb hab)
  · exact (le_antisymm (hmono hb ha hab) (hanti hb ha hab)).symm

/-- Total mass is constant on a convex time set when it is continuous through its endpoints
and the Ricci-flow and conjugate-heat hypotheses hold at interior times. -/
theorem integral_riemannianVolume_eq_of_conjugateHeat [I.Boundaryless]
    {s : Set ℝ} (hsc : Convex ℝ s)
    (hcont : ContinuousOn (fun t ↦ ∫ x, u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) s)
    (hg : ∀ t ∈ interior s, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ interior s, IsRicciFlowAt g t)
    (hu : ∀ t ∈ interior s, ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hu₂ : ∀ t ∈ interior s, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hheat : ∀ t ∈ interior s, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    (∫ x, u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a))) =
      ∫ x, u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b)) := by
  simpa only [one_mul] using
    integral_mul_riemannianVolume_eq_of_heat_conjugateHeat (v := fun _ _ ↦ 1) hsc
      (by simpa only [one_mul] using hcont) hg hflow hu
      (fun _ _ _ ↦ contMDiffAt_const) hu₂ (fun _ _ ↦ contMDiff_const) hheat
      (fun _ _ _ ↦ by simp only [deriv_const, comp_def, Manifold.laplaceBeltrami_const]) ha hb

/-- Pairing a forward heat subsolution with a nonnegative conjugate-heat solution is
nonincreasing on any convex time set. Continuity is required through the endpoints; the
flow, PDE and sign hypotheses are only assumed at interior times. -/
theorem antitoneOn_integral_mul_riemannianVolume_of_conjugateHeat_of_heat_subsolution
    [I.Boundaryless]
    {v : ℝ → M → ℝ} {s : Set ℝ} (hsc : Convex ℝ s)
    (hcont : ContinuousOn (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) s)
    (hg : ∀ t ∈ interior s, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ interior s, IsRicciFlowAt g t)
    (hu : ∀ t ∈ interior s, ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hv : ∀ t ∈ interior s, ∀ x, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t, x))
    (hu₂ : ∀ t ∈ interior s, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hv₂ : ∀ t ∈ interior s, ContMDiff I 𝓘(ℝ) 2 (v t))
    (hheat : ∀ t ∈ interior s, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hu₀ : ∀ t ∈ interior s, ∀ x, 0 ≤ u t x)
    (hvheat : ∀ t ∈ interior s, ∀ x : WithMetric (g t), deriv (fun τ ↦ v τ x.ofWithMetric) t ≤
      Manifold.laplaceBeltrami I (v t ∘ WithMetric.ofWithMetric) x) :
    AntitoneOn (fun t ↦ ∫ x, v t x.ofWithMetric * u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) s := by
  have hd (t : ℝ) (ht : t ∈ interior s) :=
    hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat
      (hg t ht) (hflow t ht) (hu t ht) (hv t ht) (hu₂ t ht) (hv₂ t ht) (hheat t ht)
  apply antitoneOn_of_deriv_nonpos hsc hcont
  · intro t ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t ht).deriv]
    exact integral_nonpos fun x ↦ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hvheat t ht x))
      (hu₀ t ht x.ofWithMetric)

end TauCeti
