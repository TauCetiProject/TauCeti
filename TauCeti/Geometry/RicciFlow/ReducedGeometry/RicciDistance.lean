/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison
import TauCeti.Analysis.Real.Sqrt

/-!
# Short-time reduced distance under Ricci flow

A uniform Ricci quadratic bound gives exponential comparison of kinetic
energies with the terminal metric. Along with a scalar-curvature bound,
this recovers the terminal metric distance squared as the limit of the
rescaled reduced distance.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T : ℝ} {p q : M}

/-- On a backward terminal slab of a smooth metric family, the Ricci-flow equation and uniform
bounds on scalar curvature and on the Ricci quadratic form imply
`4 τ ℓ(p,q,τ) → d(p,q)²` for endpoints at finite terminal distance `d(p,q)`. -/
theorem tendsto_four_mul_reducedDistance_of_ricci_bound (hpq : edist p q < ⊤)
    {S : Set ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hinterval : Icc (T - δ) T ⊆ S) (hg : IsSmoothMetricFamilyOn g S)
    (href : ∀ x : M, ∀ v : TangentSpace I x, (g T).inner x v v = ‖v‖ ^ 2)
    (heq : ∀ t ∈ Icc (T - δ) T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun r ↦ (g r).inner x v v)
        (-2 * (letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)) (Icc (T - δ) T) t)
    {K C : ℝ} (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Icc (T - δ) T, ∀ x (v : TangentSpace I x),
      |(letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)| ≤ K * (g t).inner x v v)
    (hR : ∀ t ∈ Icc (T - δ) T, ∀ x : M, |(g t).scalarCurvature x| ≤ C) :
    Tendsto (fun τ ↦ 4 * τ * (reducedDistance I g S T p q τ).toReal)
      (𝓝[>] 0) (𝓝 ((edist p q).toReal ^ 2)) := by
  have hτ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with τ h₁ h₂
    exact ⟨h₁, h₂⟩
  have hslab {τ : ℝ} (hτd : τ ∈ Ioo 0 δ) : Icc (T - τ) T ⊆ S :=
    (Icc_subset_Icc_left (sub_le_sub_left hτd.2.le _)).trans hinterval
  have hterm : T ∈ Icc (T - δ) T := ⟨sub_le_self _ hδ.le, le_rfl⟩
  have hfactor : Tendsto (fun τ ↦ Real.exp (2 * K * τ)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hscale := (tendsto_const_nhds (x := 2 * K)).mul ht
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hscale
  apply tendsto_four_mul_reducedDistance_of_kinetic_comparison hpq hg hfactor hfactor
    (hτ.mono fun _ h ↦ hslab h)
    (hτ.mono fun τ h t ht ↦ hR t (Icc_subset_Icc_left (sub_le_sub_left h.2.le T) ht))
  filter_upwards [hτ] with τ hτd s hs x v
  have hts : T - s ^ 2 ∈ Icc (T - τ) T := by
    simpa only [Real.sq_sqrt hτd.1.le] using
      Real.mapsTo_sub_sq_Icc (T := T) (Real.sqrt_nonneg τ) (Ioo_subset_Icc_self hs)
  have hbefore := Icc_subset_Icc_left (sub_le_sub_left hτd.2.le T) hts
  have hss : s ^ 2 ≤ τ := by linarith only [hts.1]
  have habs : |T - (T - s ^ 2)| = s ^ 2 := by
    rw [sub_sub_cancel, abs_of_nonneg (sq_nonneg s)]
  have hmin : Real.exp (2 * K * |T - (T - s ^ 2)|) ≤ Real.exp (2 * K * τ) := by
    rw [habs]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hss (by positivity))
  have hcomparison := inner_self_exp_bounds_of_ricci_bound g (convex_Icc (T - δ) T) x v
    (fun t ht ↦ heq t ht x v) K (fun t ht ↦ hRic t ht x v) hbefore hterm
  have hcomparison' := inner_self_exp_bounds_of_ricci_bound g (convex_Icc (T - δ) T) x v
    (fun t ht ↦ heq t ht x v) K (fun t ht ↦ hRic t ht x v) hterm hbefore
  rw [abs_sub_comm (T - s ^ 2), href x v] at hcomparison'
  rw [href x v] at hcomparison
  exact ⟨hcomparison.2.trans (mul_le_mul_of_nonneg_right hmin
      ((g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg x v)),
    hcomparison'.2.trans (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖))⟩

end TauCeti.Manifold
