/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Bounds
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.SquaredComparison
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance

/-!
# Tangential divergence of the radial field on a normal ball

Let `B_R(x)` be a normal ball in a Riemannian manifold on which the sectional curvatures of the
planes containing the radial direction are at most `κ`, and let `r` be the distance from `x`. The
radial field `r ∇r = ½ ∇r²` is smooth on the ball. This file bounds its tangential divergence below
along every `k`-plane `S`:

`div_S (r ∇r) ≥ k √κ r cot(√κ r)` for `κ ≥ 0`, and `div_S (r ∇r) ≥ k (1 - √κ r)` when
`√κ r ≤ π / 2`, where `√κ = 0` for `κ < 0`.

The statements are for `∇r²`, and the model function `√κ cot(√κ r)` is
`TauCeti.curvatureCotangent κ r`, which is `1 / r` for `κ = 0`. These bounds are the only place
where the curvature enters the monotonicity formula for varifolds on a manifold.

## Main results

* `TauCeti.grassmannBundle.mul_min_le_tangentialDivergence_mgradient_dist_sq`: the bound for every
  `κ : ℝ`.
* `TauCeti.grassmannBundle.mul_curvatureCotangent_le_tangentialDivergence_mgradient_dist_sq`: the
  first bound above.
* `TauCeti.grassmannBundle.mul_one_sub_le_tangentialDivergence_mgradient_dist_sq`: the second bound
  above, which holds also at the centre.

## References

* C. Scharrer, *Some geometric inequalities for varifolds on Riemannian manifolds based on
  monotonicity identities*, Ann. Global Anal. Geom. (2022), arXiv 2105.13211v2, Lemma 2.7.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Metric Set
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Real

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {k : ℕ} {x : M} {U : Set (TangentSpace I x)} {R κ : ℝ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

variable (h : IsNormalDomain I M x U) (hU : ball 0 R ⊆ U)
  (hK : ∀ q ∈ ball x R, q ≠ x → ∀ a : TangentSpace I q,
    LinearIndependent ℝ ![a, mgradient I (fun y ↦ dist x y) q] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) q a
        (mgradient I (fun y ↦ dist x y) q) ≤ κ)

include h hU hK in
/-- On a normal ball of radius `R` about `x` on which the radial sectional curvatures are at most
`κ`, and below the radius `π / √κ` when `κ > 0`, the tangential divergence of `∇r²` along every
`k`-plane is at least `k min(2, 2 r c(r))`, where `r` is the distance from `x` and `c` is the model
cotangent `TauCeti.curvatureCotangent κ`. -/
theorem mul_min_le_tangentialDivergence_mgradient_dist_sq {p : G k} (hp : proj p ∈ ball x R)
    (hne : proj p ≠ x) (hmodel : 0 < κ → dist x (proj p) < π / √κ) :
    k * min 2 (2 * dist x (proj p) * curvatureCotangent κ (dist x (proj p))) ≤
      tangentialDivergence I (mgradient I fun y ↦ dist x y ^ 2) p := by
  have hrank : Module.finrank ℝ p.val.snd.range = k :=
    Euclidean.grassmannian.finrank_range (mem_grassmannBundle.mp p.property)
  let b := stdOrthonormalBasis ℝ p.val.snd.range
  have hnorm (i) : ‖(b i : TangentSpace I p.val.proj)‖ = 1 := b.orthonormal.1 i
  rw [tangentialDivergence_mgradient_eq_sum_hessian I _ p b]
  rw [proj_apply] at hp hne hmodel ⊢
  calc k * min 2 (2 * dist x p.val.proj * curvatureCotangent κ (dist x p.val.proj))
      = ∑ i, min 2 (2 * dist x p.val.proj * curvatureCotangent κ (dist x p.val.proj)) *
          ‖(b i : TangentSpace I p.val.proj)‖ ^ 2 := by simp [hnorm, hrank]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
        h.min_mul_norm_sq_le_hessian_dist_sq hU hK hp hne hmodel _

include h hU hK in
/-- **The divergence of the radial field along a `k`-plane.** On a normal ball about `x` on which
the radial sectional curvatures are at most `κ ≥ 0`, and below the radius `π / √κ` when `κ > 0`,
`div_S (r ∇r) ≥ k √κ r cot(√κ r)` for every `k`-plane `S`, stated for `∇r² = 2 r ∇r`. -/
theorem mul_curvatureCotangent_le_tangentialDivergence_mgradient_dist_sq (hκ : 0 ≤ κ) {p : G k}
    (hp : proj p ∈ ball x R) (hne : proj p ≠ x) (hmodel : 0 < κ → dist x (proj p) < π / √κ) :
    2 * (k * (dist x (proj p) * curvatureCotangent κ (dist x (proj p)))) ≤
      tangentialDivergence I (mgradient I fun y ↦ dist x y ^ 2) p := by
  have h1 := mul_curvatureCotangent_le_one hκ dist_nonneg hmodel
  refine le_trans (le_of_eq ?_)
    (mul_min_le_tangentialDivergence_mgradient_dist_sq h hU hK hp hne hmodel)
  rw [min_eq_right (by linarith)]
  ring

include h hU hK in
/-- On a normal ball about `x` on which the radial sectional curvatures are at most `κ`,
`div_S (r ∇r) ≥ k (1 - √κ r)` for every `k`-plane `S` at the points with `√κ r ≤ π / 2`, the centre
included, stated for `∇r² = 2 r ∇r`. For `κ ≤ 0` the lower bound is `k`. -/
theorem mul_one_sub_le_tangentialDivergence_mgradient_dist_sq {p : G k}
    (hp : proj p ∈ ball x R) (hmodel : √κ * dist x (proj p) ≤ π / 2) :
    2 * (k * (1 - √κ * dist x (proj p))) ≤
      tangentialDivergence I (mgradient I fun y ↦ dist x y ^ 2) p := by
  rcases eq_or_ne (proj p) x with hpx | hne
  · -- At the centre the Hessian of `r²` is twice the metric.
    have hrank : Module.finrank ℝ p.val.snd.range = k :=
      Euclidean.grassmannian.finrank_range (mem_grassmannBundle.mp p.property)
    let b := stdOrthonormalBasis ℝ p.val.snd.range
    have hnorm (i) : ‖(b i : TangentSpace I p.val.proj)‖ = 1 := b.orthonormal.1 i
    rw [tangentialDivergence_mgradient_eq_sum_hessian I _ p b]
    have hpx' : p.val.proj = x := by rwa [proj_apply] at hpx
    rw [hpx, dist_self, mul_zero, sub_zero, mul_one]
    have hterm (i) : hessian I (fun y ↦ dist x y ^ 2) p.val.proj (b i) (b i) = 2 := by
      have := hessian_dist_sq_self (I := I) p.val.proj (b i : TangentSpace I p.val.proj) (b i)
      rw [real_inner_self_eq_norm_sq] at this
      simpa [hpx', hnorm] using this
    simp [hterm, hrank, mul_comm]
  · have h1 := one_sub_sqrt_mul_le_mul_curvatureCotangent (dist_pos.2 hne.symm) hmodel
    have h2 : 0 ≤ √κ * dist x (proj p) := by positivity
    refine le_trans ?_ (mul_min_le_tangentialDivergence_mgradient_dist_sq
      h hU hK hp hne fun hκ ↦ ?_)
    · rw [mul_left_comm]
      gcongr
      exact le_min (by linarith) (by linarith)
    · rw [lt_div_iff₀ (Real.sqrt_pos.2 hκ), mul_comm]
      linarith [Real.pi_pos]

end TauCeti.grassmannBundle
