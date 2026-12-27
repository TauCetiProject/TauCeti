/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Bounds
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Bound

/-!
# Hessian comparison for squared distance

On a metric normal ball, an upper radial sectional-curvature bound gives a lower
bound on the Hessian of the squared distance. The radial coefficient is two, and
the transverse coefficient is twice the distance times the model cotangent.

Near a compact set of centres the curvature is bounded, so one normal radius and one constant `C`
serve for all centres, with `Δ d² ≥ 2 dim M - C d²`. The error is of second order in the distance,
which is what is needed to correct a truncated fundamental solution to a superharmonic function.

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

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Laplacian comparison for the squared distance.** On a normal ball about `p` of radius at most
half the model radius, where the radial sectional curvatures are at most `κ > 0`, the squared
distance satisfies `Δ d(p, ·)² ≥ 2 n - 2 κ n d(p, ·)²`, `n = dim M`. -/
theorem IsNormalDomain.sub_mul_le_laplaceBeltrami_dist_sq {p q : M} {R κ : ℝ}
    (hn : IsNormalDomain I M p (Metric.ball 0 R)) (hκ : 0 < κ)
    (hsec : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun x ↦ dist p x) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun x ↦ dist p x) q) ≤ κ)
    (hq : q ∈ Metric.ball p R) (hdκ : √κ * dist p q ≤ π / 2) :
    2 * Module.finrank ℝ E - 2 * κ * Module.finrank ℝ E * dist p q ^ 2 ≤
      laplaceBeltrami I (fun y ↦ dist p y ^ 2) q := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases eq_or_ne q p with rfl | hne
  · rw [laplaceBeltrami_eq_sum_hessian I _ q (stdOrthonormalBasis ℝ (TangentSpace I q))]
    simp [hessian_dist_sq_self, show Module.finrank ℝ (TangentSpace I q) = Module.finrank ℝ E from
      rfl, mul_comm]
  have hd : 0 < dist p q := dist_pos.2 hne.symm
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hdκ' : dist p q < π / √κ := by
    rw [lt_div_iff₀ hsκ]
    linarith [Real.pi_pos]
  have hcot := one_sub_mul_sq_le_mul_curvatureCotangent hκ hd hdκ
  have hmin : 2 - 2 * κ * dist p q ^ 2 ≤
      min 2 (2 * dist p q * curvatureCotangent κ (dist p q)) :=
    le_min (by linarith [mul_nonneg hκ.le (sq_nonneg (dist p q))]) (by linarith)
  have e := stdOrthonormalBasis ℝ (TangentSpace I q)
  rw [laplaceBeltrami_eq_sum_hessian I _ q e]
  calc 2 * (Module.finrank ℝ E : ℝ) - 2 * κ * Module.finrank ℝ E * dist p q ^ 2
      = ∑ i, (2 - 2 * κ * dist p q ^ 2) * ‖e i‖ ^ 2 := by
        simp only [e.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [show Module.finrank ℝ (TangentSpace I q) = Module.finrank ℝ E from rfl]
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans
          (hn.min_mul_norm_sq_le_hessian_dist_sq subset_rfl hsec hq hne (fun _ ↦ hdκ') (e i))

/-- **Laplacian comparison for the squared distance, uniform in the centre.** A compact set of
centres `p` admits one positive normal radius and one constant `C` with
`Δ d(p, ·)² ≥ 2 dim M - C d(p, ·)²` on the normal balls. In Euclidean space equality holds with
`C = 0`. -/
theorem _root_.IsCompact.exists_pos_isNormalDomain_ball_sub_mul_le_laplaceBeltrami_dist_sq
    {K : Set M} (hK : IsCompact K) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ p ∈ K, IsNormalDomain I M p (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball p r,
        2 * Module.finrank ℝ E - C * dist p q ^ 2 ≤ laplaceBeltrami I (fun y ↦ dist p y ^ 2) q := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- The sectional curvatures are bounded near `K`.
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  obtain ⟨C₀, hC₀⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M) hK'
  set κ := max C₀ 1
  have hκ : 0 < κ := one_pos.trans_le (le_max_right _ _)
  have : 0 < √κ := Real.sqrt_pos.2 hκ
  obtain ⟨r, hr, hball⟩ :=
    hK.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (I := I) one_lt_two
  set R := min (min r δ) (π / (2 * √κ))
  have hR : 0 < R := by positivity
  have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨R, hR, 2 * κ * Module.finrank ℝ E, by positivity, fun p hp ↦ ?_⟩
  have hn : IsNormalDomain I M p (Metric.ball 0 R) :=
    (hball p hp).1.ball (Metric.ball_subset_ball hRr) hR
  refine ⟨hn, fun q hq ↦ hn.sub_mul_le_laplaceBeltrami_dist_sq hκ (fun y hy _ a ha ↦ ?_) hq ?_⟩
  · have hy' : y ∈ K' := interior_subset (hthick (mem_thickening_iff.2 ⟨p, hp,
      (mem_ball.1 hy).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩))
    refine sectionalCurvature_le_of_norm_curvatureTensor_le _ (fun u v w ↦ ?_) _ _ ha
    refine (hC₀ y hy' u v w).trans ?_
    gcongr
    exact le_max_left _ _
  · have hdR : dist p q < π / (2 * √κ) := (mem_ball'.1 hq).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hdR
    linarith

end TauCeti.Manifold
