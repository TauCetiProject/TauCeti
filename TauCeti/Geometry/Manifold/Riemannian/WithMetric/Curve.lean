/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Curve speed, length and energy in a chosen metric

The tautological map to `WithMetric g` transports a curve to the copy carrying `g`.
Its speed, extended and real path lengths, and energy are computed from `g.inner`
and the original curve velocity. The extended length is the integral of the
`g`-speed, with no differentiability assumption on the curve. At nondifferentiable
points the speed and energy integrands use the totalized zero velocity.

If the squared speed in the first metric is at most `c` times that in the second
almost everywhere, the extended length in the first metric is at most `√c` times
the extended length in the second.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : ℝ → M}

variable [IsManifold I 1 M] {n : ℕ∞ω}

/-- The speed of a curve in the copy carrying `g₀` is the square root of its squared norm
computed with `g₀`. No differentiability assumption on the curve is required. -/
theorem norm_curveVelocity_toWithMetric
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (u : ℝ) :
    ‖curveVelocity I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) u‖ =
      Real.sqrt (g₀.inner (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) := by
  have hv : curveVelocity I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) u =
      mfderiv I I (TauCeti.WithMetric.toWithMetric g₀) (γ u) (curveVelocity I γ u) := by
    rw [curveVelocity_apply, curveVelocity_apply,
      ← TauCeti.WithMetric.coe_diffeomorph_symm 1,
      Diffeomorph.mfderiv_diffeomorph_comp _ (by simp)]
    rfl
  have hback : mfderiv I I TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric g₀ (γ u))
      (curveVelocity I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) u) = curveVelocity I γ u :=
    (congrArg (mfderiv I I TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric g₀ (γ u))) hv).trans
        (TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric _ _)
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def]
  simpa only [Function.comp_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric] using
    congrArg Real.sqrt (congrArg₂ (fun v w ↦ g₀.inner (γ u) v w) hback hback)

section Length

variable {m : ℕ∞ω}

/-- The extended length in a chosen metric is the integral of its speed over `Ioo a b`.
The velocity is totalized, so no differentiability assumption is needed. -/
theorem pathELength_toWithMetric_eq_lintegral_inner
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (a b : ℝ) :
    Manifold.pathELength I (TauCeti.WithMetric.toWithMetric g ∘ γ) a b =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.sqrt
        (g.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
  congr 1
  funext t
  rw [← ofReal_norm, norm_curveVelocity_toWithMetric]

/-- An almost-everywhere quadratic bound along the curve velocity bounds the length in `g₁`
by `√c` times the length in `g₀`, including for curves of infinite length. -/
theorem pathELength_toWithMetric_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g₁ : ContMDiffRiemannianMetric I m E (TangentSpace I : M → Type _))
    {a b c : ℝ} (h : ∀ᵐ t ∂volume.restrict (Ioo a b),
      let v := curveVelocity I γ t
      g₁.inner (γ t) v v ≤ c * g₀.inner (γ t) v v) :
    Manifold.pathELength I (TauCeti.WithMetric.toWithMetric g₁ ∘ γ) a b ≤
      ENNReal.ofReal (Real.sqrt c) *
        Manifold.pathELength I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) a b := by
  rw [pathELength_toWithMetric_eq_lintegral_inner, pathELength_toWithMetric_eq_lintegral_inner,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun t ht ↦ ?_)
  have hv : 0 ≤ g₀.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t) :=
    g₀.toRiemannianMetric.inner_self_nonneg (γ t) (curveVelocity I γ t)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul' c hv]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ht)

end Length

/-- The native length of a `C¹` curve in the copy carrying `g₀` is the integral of its speed
computed with `g₀`, on a positively oriented interval. -/
theorem toReal_pathELength_toWithMetric_eq_integral
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {a b : ℝ} (hab : a ≤ b) (hγ : ∀ u ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ u) :
    (Manifold.pathELength I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) a b).toReal =
      ∫ u in a..b, Real.sqrt (g₀.inner (γ u) (curveVelocity I γ u)
        (curveVelocity I γ u)) := by
  let O := {u | ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ u}
  have hOo : IsOpen O := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hγO : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ O := fun _ hu ↦ hu.contMDiffWithinAt
  have hc := (TauCeti.WithMetric.contMDiff_toWithMetric (g := g₀)).comp_contMDiffOn hγO
  rw [hc.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hγ,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab (fun _ _ ↦ norm_nonneg _))]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc a b := by simpa only [uIcc_of_le hab] using hu
  dsimp only
  rw [curveVelocityWithin_of_mem_nhds (hOo.mem_nhds (hγ u hu'))]
  exact norm_curveVelocity_toWithMetric g₀ u

/-- The native energy of a curve in the copy carrying `g₀` is half the integral of its
squared speed computed with `g₀`. Both interval orientations and zero velocities are allowed. -/
theorem energy_toWithMetric_eq_integral
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (a b : ℝ) :
    energy I (TauCeti.WithMetric.toWithMetric g₀ ∘ γ) a b =
      (∫ u in a..b, g₀.inner (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) / 2 := by
  rw [energy_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [norm_curveVelocity_toWithMetric g₀ u, Real.sq_sqrt]
  by_cases hv : curveVelocity I γ u = 0
  · simp [hv]
  · exact (g₀.pos (γ u) _ hv).le

end Bundle.ContMDiffRiemannianMetric
