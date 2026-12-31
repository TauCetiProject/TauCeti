/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.JointConvergence

/-!
# Line integrals along converging curves

Let `φ` be a continuous `1`-form on a manifold `M`, and let `C¹` curves `γ i` converge to a curve
`x` in the `C¹` sense: the points `γ i t` together with the velocities `(γ i)' t` converge in the
tangent bundle to `x t₀` and `x' t₀`, jointly as `i` tends along a filter and `t` tends to `t₀`
within `[a, b]`. Then the line integrals of `φ` along `γ i` over `a..b` converge to the line
integral along `x` (`TauCeti.IsSmoothForm.tendsto_pathIntegral`). No regularity of `x` is assumed:
the limit of the integrands is continuous because the convergence is joint.

The convergence is stated in the tangent bundle because a manifold carries no uniform structure in
which to ask for uniform convergence of the velocities. Joint convergence at every parameter of
the compact interval `[a, b]` is the manifold form of uniform `C¹` convergence there. It is how the
loops `t ↦ u (s, t)` of a cylinder converge to an asymptotic loop at an end `s → ±∞`, along which
the action `-∫_γ α - ∫₀¹ H(t, γ(t)) dt` of an exact symplectic form `dα` converges to the action of
the asymptotic loop. For the loops `t ↦ u k (s₀, t)` of `C¹` maps `u k` of the plane that converge
in the compact-open topology, with their derivatives in charts, the hypothesis holds, so their line
integrals converge (`TauCeti.IsSmoothForm.tendsto_pathIntegral_apply_prodMk`).

If instead the integrals of `‖φ((γ i)')‖` tend to zero, as for loops shrinking to a point in `C¹`,
then so do the line integrals of `φ` (`TauCeti.tendsto_pathIntegral_zero_of_tendsto_norm`).
-/

public section

open Filter Set
open scoped Manifold Topology Interval

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the integrals over `a..b` of the norm of `φ` on the velocities of the curves `γ i` tend to
zero, then so do the line integrals of `φ` along `γ i`. This applies to loops shrinking to a point
in `C¹`. -/
theorem tendsto_pathIntegral_zero_of_tendsto_norm {φ : RoughForm I M F 1} {ι : Type*}
    {l : Filter ι} {γ : ι → ℝ → M} {a b : ℝ}
    (h : Tendsto (fun i ↦ ∫ t in a..b, ‖φ (γ i t) fun _ ↦ Manifold.curveVelocity I (γ i) t‖) l
      (𝓝 0)) :
    Tendsto (fun i ↦ pathIntegral φ (γ i) a b) l (𝓝 0) := by
  simp only [pathIntegral_def]
  exact squeeze_zero_norm (fun i ↦ intervalIntegral.norm_integral_le_abs_integral_norm)
    (by simpa using h.abs)

variable [IsManifold I 1 M]

/-- **Line integrals along curves converging in `C¹`.** Let `φ` be a continuous `1`-form, and let
the curves `γ i` be eventually `C¹`. If, for every `t₀ ∈ [a, b]`, the tangent vectors `(γ i)' t`
at `γ i t` tend to `x' t₀` at `x t₀` in the tangent bundle as `i` tends along `l` and `t` tends to
`t₀` within `[a, b]`, then the line integrals of `φ` along `γ i` over `a..b` tend to the line
integral along `x`. -/
theorem IsSmoothForm.tendsto_pathIntegral {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {γ : ι → ℝ → M} {x : ℝ → M} {a b : ℝ}
    (hγ : ∀ᶠ i in l, ContMDiff 𝓘(ℝ, ℝ) I 1 (γ i))
    (hlim : ∀ t ∈ [[a, b]], Tendsto (fun p : ι × ℝ ↦
      (⟨γ p.1 p.2, Manifold.curveVelocity I (γ p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 ⟨x t, Manifold.curveVelocity I x t⟩)) :
    Tendsto (fun i ↦ pathIntegral φ (γ i) a b) l (𝓝 (pathIntegral φ x a b)) := by
  simp only [pathIntegral_def]
  refine tendsto_intervalIntegral_of_tendsto_prod
    (hγ.mono fun i hi ↦ (hφ.continuous_apply_curveVelocity hi).continuousOn) fun t ht ↦ ?_
  -- The base points converge with the tangent vectors, and `φ` is continuous on the bundle.
  have hbase : Tendsto (fun p : ι × ℝ ↦ γ p.1 p.2) (l ×ˢ 𝓝[[[a, b]]] t) (𝓝 (x t)) :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hlim t ht)
  exact hφ.tendsto_apply (v := fun p _ ↦ Manifold.curveVelocity I (γ p.1) p.2) hbase
    fun _ ↦ hlim t ht

/-- **Line integrals along the loops of converging cylinders.** Let `φ` be a continuous `1`-form on
a locally compact Hausdorff manifold, and let maps `u k` of the plane, eventually `C¹`, converge
to a `C¹` map `v` in the compact-open topology as `k` tends along `l`. For every `t ∈ [a, b]`, let
their derivatives converge locally uniformly in the extended chart at `v (s₀, t)`, where `v` takes
values in its source. Then the line integrals of `φ` along `t ↦ u k (s₀, t)` over `a..b` tend to the
one along `t ↦ v (s₀, t)`. -/
theorem IsSmoothForm.tendsto_pathIntegral_apply_prodMk [T2Space M] [LocallyCompactSpace M]
    {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → C(ℝ × ℝ, M)} {v : C(ℝ × ℝ, M)}
    (hu : ∀ᶠ k in l, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (h : Tendsto u l (𝓝 v)) {s₀ a b : ℝ}
    (hd : ∀ t ∈ [[a, b]], TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I (v (s₀, t)) ∘ u k))
      (fderiv ℝ (extChartAt I (v (s₀, t)) ∘ v)) l (v ⁻¹' (extChartAt I (v (s₀, t))).source)) :
    Tendsto (fun k ↦ pathIntegral φ (fun t ↦ u k (s₀, t)) a b) l
      (𝓝 (pathIntegral φ (fun t ↦ v (s₀, t)) a b)) :=
  hφ.tendsto_pathIntegral
    (hu.mono fun _ hk ↦ hk.comp (contDiff_const.prodMk contDiff_id).contMDiff) fun t ht ↦
      (tendsto_tangentBundle_curveVelocity_of_tendsto
        (hu.mono fun _ hk ↦ hk.mdifferentiable one_ne_zero) hv h (hd t ht)).mono_left
          (prod_mono_right _ nhdsWithin_le_nhds)

end TauCeti
