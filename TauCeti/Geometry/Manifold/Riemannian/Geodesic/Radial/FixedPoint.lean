/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Radial.Convexity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.CompactBall
import TauCeti.Topology.MetricSpace.Orbit.Energy

/-!
# Fixed points for short periodic motions on a normal ball

`IsNormalDomain.exists_fixedPoint_of_period_of_dist_iterate_le` gives a fixed point within
`r / 8` of the center of a compact normal ball of radius `r`. The continuous periodic map
must have small orbit displacement and its iterates must preserve geodesics on the half ball.
Radial sectional curvature is bounded above by `κ`, with `r ≤ π / (2 * √κ)` for positive `κ`.
This excludes short local periods of exponential lifts in injectivity radius estimates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Function Metric Set
open scoped ContDiff Manifold Real

namespace TauCeti.Manifold

/-- If a positive number of orbit terms fits within the energy budget, the displacement
bound is less than one eighth of the radius. -/
theorem displacement_lt_of_orbit_energy {r δ : ℝ} {k : ℕ} (hk : 0 < k) (hr : 0 < r)
    (henergy : (k : ℝ) * δ ^ 2 < (r / 8) ^ 2) : δ < r / 8 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hle := mul_le_mul_of_nonneg_right hk' (sq_nonneg δ)
  nlinarith [hle]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A map whose `k`-th iterate is the identity on the closed normal ball of radius `r` has
a fixed point within `r / 8` if its iterates below `k` increase the distance to the center
by at most `δ`, with `k * δ ^ 2 < (r / 8) ^ 2`, and its iterates below `k` send geodesics
in the ball of radius `r / 2` to geodesics. The radial sectional curvature is at most `κ`,
and if `κ > 0` then `r ≤ π / (2 * √κ)`. The closed ball of radius `r` is compact,
and the map is continuous on the closed ball of radius `r + δ`. -/
theorem IsNormalDomain.exists_fixedPoint_of_period_of_dist_iterate_le
    {p : M} {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    {r δ κ : ℝ} (hr : 0 < r) (hU : Metric.ball 0 r ⊆ U) (hK : IsCompact (closedBall p r))
    (hcurv : ∀ q ∈ Metric.ball p r, q ≠ p → ∀ v : TangentSpace I q,
      LinearIndependent ℝ ![v, mgradient I (fun z ↦ dist p z) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q v
          (mgradient I (fun z ↦ dist p z) q) ≤ κ)
    (hmodel : 0 < κ → r ≤ π / (2 * √κ))
    {k : ℕ} (hk : 0 < k) (d : M → M)
    (hper : EqOn (d^[k]) id (closedBall p r))
    (hcont : ContinuousOn d (closedBall p (r + δ)))
    (hbound : ∀ i < k, ∀ x ∈ closedBall p r, dist p (d^[i] x) ≤ dist p x + δ)
    (henergy : (k : ℝ) * δ ^ 2 < (r / 8) ^ 2)
    (hgeo : ∀ i < k, ∀ {a b : ℝ} {γ : ℝ → M}, IsGeodesicCurveOn I γ (Icc a b) →
      MapsTo γ (Icc a b) (Metric.ball p (r / 2)) → IsGeodesicCurveOn I (d^[i] ∘ γ) (Icc a b)) :
    ∃ x ∈ Metric.ball p (r / 8), d x = x := by
  by_contra! hfree
  have hδsmall := displacement_lt_of_orbit_energy hk hr henergy
  have hcont' (i : ℕ) (hi : i ≤ k) : ContinuousOn (d^[i]) (closedBall p r) := by
    induction i with
    | zero => exact continuousOn_id
    | succ i ih =>
      rw [iterate_succ']
      exact hcont.comp (ih (Nat.le_of_succ_le hi)) fun x hx ↦ mem_closedBall'.mpr
        ((hbound i (Nat.lt_of_succ_le hi) x hx).trans <|
          add_le_add_left (mem_closedBall'.mp hx) _)
  have hcenter : (∑ i : Fin k, dist (d^[i.val] p) p ^ 2) ≤ (k : ℝ) * δ ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin k, δ ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ dist_nonneg (by
          simpa [dist_comm] using hbound i.val i.isLt p (mem_closedBall_self hr.le)) 2
      _ = _ := by simp
  obtain ⟨x, hne, hx, hdx, _, _, hmin, hmin'⟩ :=
    hK.exists_ne_isMinOn_birkhoffSum_dist_sq hk (by positivity : 0 < r / 8) (by linarith)
      d (fun i ↦ hcont' i.val i.isLt.le) (hcenter.trans_lt henergy) hper hfree
  have hsum : (fun y ↦ ∑ i : Fin k, dist p (d^[i.val] y) ^ 2) =
      birkhoffSum d (fun z ↦ dist z p ^ 2) k := by
    funext y
    simpa only [birkhoffSum, dist_comm p] using
      Fin.sum_univ_eq_sum_range (fun i ↦ dist (d^[i] y) p ^ 2) k
  rw [← hsum] at hmin hmin'
  have hsmall : dist p x + dist x (d x) < r / 2 := by
    linarith [dist_triangle x p (d x), dist_comm x p, dist_comm (d x) p]
  obtain ⟨γ, hγ, h₀, h₁, hγball⟩ := exists_isGeodesicCurveOn_mapsTo_ball (I := I)
    (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith)))
    hne hsmall
  have hstrict := h.strictConvexOn_sum_dist_sq_comp_geodesic hU hcurv hmodel
    (Finset.univ : Finset (Fin k)) (fun i ↦ d^[i.val] ∘ γ)
    (fun i _ ↦ hgeo i.val i.isLt hγ hγball)
    (fun i _ t ht ↦ mem_ball'.mpr <| (hbound i.val i.isLt (γ t)
      (mem_closedBall'.mpr (by linarith [mem_ball'.mp (hγball ht)]))).trans_lt
      (by linarith [mem_ball'.mp (hγball ht)]))
    (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simpa [h₀, h₁] using hne)
  have hcover := hγball.mono_right (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (by linarith : r / 2 ≤ r)))
  have hb := dist_pos.mpr hne
  have heq : 0 = dist x (d x) := hstrict.eq_of_isMinOn (hmin.comp_of_mapsTo hcover h₀)
    (hmin'.comp_of_mapsTo hcover h₁) ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩
  exact hb.ne' heq.symm

end TauCeti.Manifold
