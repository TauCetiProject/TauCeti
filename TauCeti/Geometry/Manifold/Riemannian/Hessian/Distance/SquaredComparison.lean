/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance

/-!
# Hessian comparison for squared distance

On a metric normal ball, an upper radial sectional-curvature bound gives a lower
bound on the Hessian of the squared distance. The radial coefficient is two, and
the transverse coefficient is twice the distance times the model cotangent.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Metric Set
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {R κ : ℝ}

/-- Squared-distance Hessian comparison retains the radial differential term. -/
theorem le_hessian_dist_sq
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hmodel : 0 < κ → dist p q < π / √κ) (v : TangentSpace I q) :
    2 * mvfderiv I (fun x ↦ dist p x) q v ^ 2 +
        2 * dist p q * curvatureCotangent κ (dist p q) *
          (‖v‖ ^ 2 - mvfderiv I (fun x ↦ dist p x) q v ^ 2) ≤
      hessian I (fun x ↦ dist p x ^ 2) q v v := by
  rw [hessian_sq ((h.contMDiffAt_dist hU hq hne).of_le (by simp)) v v]
  have hb := h.curvatureCotangent_mul_norm_sq_sub_mvfderiv_sq_le_hessian_dist
    hU hK hq hne hmodel v
  have hscale : 0 ≤ 2 * dist p q := by positivity
  have hmul := mul_le_mul_of_nonneg_left hb hscale
  nlinarith only [hmul]

/-- The Hessian of squared distance dominates the smaller of its radial and model transverse
coefficients times the squared norm. -/
theorem min_mul_norm_sq_le_hessian_dist_sq
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hmodel : 0 < κ → dist p q < π / √κ) (v : TangentSpace I q) :
    min 2 (2 * dist p q * curvatureCotangent κ (dist p q)) * ‖v‖ ^ 2 ≤
      hessian I (fun x ↦ dist p x ^ 2) q v v := by
  let a := mvfderiv I (fun x ↦ dist p x) q v
  let c := 2 * dist p q * curvatureCotangent κ (dist p q)
  have ha : |a| ≤ ‖v‖ := by
    dsimp only [a]
    rw [← inner_mgradient]
    simpa only [h.norm_mgradient_dist hU hq hne, one_mul] using
      abs_real_inner_le_norm (mgradient I (fun x ↦ dist p x) q) v
  have hd : 0 ≤ ‖v‖ ^ 2 - a ^ 2 := by
    rw [sub_nonneg, ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hradial := mul_le_mul_of_nonneg_right (min_le_left (2 : ℝ) c) (sq_nonneg a)
  have htransverse := mul_le_mul_of_nonneg_right (min_le_right (2 : ℝ) c) hd
  have hb := h.le_hessian_dist_sq hU hK hq hne hmodel v
  calc
    _ = min 2 c * a ^ 2 + min 2 c * (‖v‖ ^ 2 - a ^ 2) := by ring
    _ ≤ 2 * a ^ 2 + c * (‖v‖ ^ 2 - a ^ 2) := add_le_add hradial htransverse
    _ ≤ _ := hb

/-- Below the positive-curvature half-model radius, squared distance has positive Hessian
on every nonzero tangent vector, including at the center of the normal ball. -/
theorem hessian_dist_sq_pos
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    {q : M} (hq : q ∈ Metric.ball p R)
    (hmodel : 0 < κ → dist p q < π / (2 * √κ)) {v : TangentSpace I q} (hv : v ≠ 0) :
    0 < hessian I (fun x ↦ dist p x ^ 2) q v v := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rcases eq_or_ne q p with rfl | hne
  · rw [hessian_dist_sq_self, real_inner_self_eq_norm_sq]
    positivity
  have hd : 0 < dist p q := dist_pos.mpr hne.symm
  have hπ (hκ : 0 < κ) : dist p q < π / √κ := by
    apply (hmodel hκ).trans
    rw [mul_comm, ← div_div]
    exact half_lt_self (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))
  have hc := curvatureCotangent_pos hd hmodel
  exact (mul_pos (lt_min two_pos (by positivity)) hn).trans_le
    (h.min_mul_norm_sq_le_hessian_dist_sq hU hK hq hne hπ v)

end TauCeti.Manifold.IsNormalDomain
