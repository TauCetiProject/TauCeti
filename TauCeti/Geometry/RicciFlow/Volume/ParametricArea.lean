/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.MetricComparison
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.RicciFlow.MetricComparison

/-!
# Parametric area comparison along Ricci flow

A quadratic Ricci bound controls the area of any fixed parametrization between two
time slices. For a planar parametrization the comparison factor is
`exp (2 K |t - s|)`.
The same factor applies intrinsically to a two-dimensional manifold source, even
when the differential of the parametrization drops rank.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- For two times in a convex epoch, a quadratic Ricci bound on the image of a fixed
parametrization gives exponential comparison of its areas. Swapping the two times
gives the reverse comparison. -/
theorem parametricAreaOn_le_exp_mul_of_ricci_bound
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f : F → M) {A : Set F} (hA : MeasurableSet A) {S : Set ℝ} (hS : Convex ℝ S)
    (heq : ∀ t ∈ S, ∀ x ∈ A, ∀ v : TangentSpace I (f x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner (f x) v v)
        (-2 * (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
          ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor (f x) v v)) S t)
    (K : ℝ) (hRic : ∀ t ∈ S, ∀ x ∈ A, ∀ v : TangentSpace I (f x),
      |(letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor (f x) v v)| ≤
          K * (g t).inner (f x) v v)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g b).toRiemannianMetric⟩
     parametricAreaOn I f A) ≤
      ENNReal.ofReal (Real.exp (Module.finrank ℝ F * K * |b - a|)) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g a).toRiemannianMetric⟩
         parametricAreaOn I f A) := by
  have hfactor : Real.sqrt (Real.exp ((2 * K) * |b - a|)) ^ Module.finrank ℝ F =
      Real.exp (Module.finrank ℝ F * K * |b - a|) := by
    rw [← Real.exp_half, ← Real.exp_natCast_mul]
    congr 1
    ring
  rw [← hfactor]
  refine (g a).parametricAreaOn_le_of_inner_le (g b) f hA (Real.exp_pos _).le ?_
  exact fun x hx v ↦ (inner_self_exp_bounds_of_ricci_bound g hS (f x) v
    (fun t ht ↦ heq t ht x hx v) K (fun t ht ↦ hRic t ht x hx v) ha hb).2

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {E F H L M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace L] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F L} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [LindelofSpace M] [TopologicalSpace N] [ChartedSpace L N] [T2Space N] [IsManifold J ∞ N]
  {n : ℕ∞ω}

/-- A Ricci quadratic bound along the image of `f` controls the change of area between
time slices. For a two-dimensional source the factor is `exp (2 * K * |b - a|)`. -/
theorem parametricArea_le_exp_mul_of_ricci_bound
    (g₀ : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (f : M → N) {S : Set ℝ} (hS : Convex ℝ S)
    (heq : ∀ t ∈ S, ∀ x (v : TangentSpace J (f x)),
      HasDerivWithinAt (fun τ ↦ (g τ).inner (f x) v v)
        (-2 * (letI : RiemannianBundle (TangentSpace J : N → Type _) :=
          ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection J N).ricciTensor (f x) v v)) S t)
    (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace J (f x)),
      |(letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨(g t).toRiemannianMetric⟩
        (CovariantDerivative.leviCivitaConnection J N).ricciTensor (f x) v v)| ≤
        K * (g t).inner (f x) v v)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    g₀.parametricArea (g b) f ≤
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E : ℝ) * K * |b - a|)) *
        g₀.parametricArea (g a) f := by
  have hle (x : M) (v : TangentSpace J (f x)) :=
    inner_self_le_exp_sq_of_ricci_bound g hS (f x) v
      (fun t ht ↦ heq t ht x v) K (fun t ht ↦ hRic t ht x v) ha hb
  have harea := g₀.parametricArea_le_of_inner_le (g a) f (g b) (sq_nonneg _) hle
  rwa [Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← mul_assoc] at harea

end Bundle.ContMDiffRiemannianMetric
