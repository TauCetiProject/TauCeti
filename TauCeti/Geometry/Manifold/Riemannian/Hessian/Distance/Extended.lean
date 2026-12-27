/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Radial
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.SquaredComparison
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance
import TauCeti.Geometry.Manifold.Riemannian.Restriction.NormalDomain

/-!
# Distance from the centre of a normal ball in an extended metric space

The Riemannian distance of a manifold with several components is infinite between different
components, so such a manifold is an extended metric space and not a metric space. The distance from
the centre `p` of a normal ball of radius `R` is nevertheless finite on the ball, where
`r(q) = (edist p q).toReal` has the same properties as in a metric space. They are deduced here from
the metric case, applied to the open submanifold of the points at finite distance from `p`
(`TauCeti.eballTopOpens`): the inclusion of this submanifold is a local isometry, and the normal
ball lies in it.

## Main results

* `TauCeti.Manifold.IsNormalDomain.contMDiffAt_toReal_edist`: `r` is smooth on the ball away from
  `p`.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_toReal_edist`: `|∇r| = 1` away from `p`.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_toReal_edist_sq`: `|∇r²| = 2 r` on the ball.
* `TauCeti.Manifold.hessian_toReal_edist_sq_self`: the Hessian of `r²` at `p` is `2 g_p`.
* `TauCeti.Manifold.IsNormalDomain.min_mul_norm_sq_le_hessian_toReal_edist_sq`: the Hessian
  comparison for `r²` under an upper bound on the radial sectional curvatures.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 6 and 11.
-/

public section

open Bundle CovariantDerivative Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p q : M} {U : Set (TangentSpace I p)} {R κ : ℝ}

/-- `p`, as a point of its finite-distance component. -/
private abbrev centre (p : M) : eballTopOpens p := ⟨p, mem_eball_self ENNReal.zero_lt_top⟩

omit [ChartedSpace H M] in
private theorem toReal_edist_comp_val (p : M) :
    (fun y ↦ (edist p y).toReal) ∘ (Subtype.val : eballTopOpens p → M) =
      fun y ↦ dist (centre p) y := by
  funext y
  rw [dist_edist]
  rfl

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem mfderiv_mgradient_dist_centre {y : eballTopOpens p}
    (hy : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ (edist p z).toReal) (y : M)) :
    mfderiv I I (Subtype.val : eballTopOpens p → M) y (mgradient I (fun z ↦ dist (centre p) z) y) =
      mgradient I (fun z ↦ (edist p z).toReal) (y : M) := by
  rw [← toReal_edist_comp_val p]
  exact (IsLocalRiemannianIsometry.subtype_val (I := I) _).mfderiv_mgradient_comp hy

/-- A normal ball at `p` is a normal ball of the finite-distance component of `p`. -/
private theorem isNormalDomain_ball_centre (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hR : 0 < R) : IsNormalDomain I (eballTopOpens p) (centre p) (Metric.ball 0 R) := by
  have hp := IsNormalDomain.preimage_mfderiv_subtype_val (W := eballTopOpens p) (p := centre p)
    (h.ball hU hR) (by
      rw [centre, h.image_riemannianExp_ball hU]
      exact eball_subset_eball le_top)
  convert hp using 1
  obtain ⟨e, he⟩ := (IsLocalRiemannianIsometry.subtype_val (I := I)
    (eballTopOpens p)).exists_linearIsometryEquiv_eq_mfderiv (centre p)
  ext v
  refine mem_ball_zero_iff.trans (Iff.trans ?_ mem_ball_zero_iff.symm)
  rw [← he v, e.norm_map]

namespace IsNormalDomain

/-- The distance from the centre is smooth at each noncentral point of a normal ball. -/
theorem contMDiffAt_toReal_edist (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) (hq : q ∈ eball p (ENNReal.ofReal R)) (hne : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (edist p y).toReal) q := by
  have hpos : 0 < (edist p q).toReal :=
    ENNReal.toReal_pos (edist_pos.2 hne.symm).ne' (mem_eball'.1 hq).ne_top
  have hsq := (h.contMDiffOn_toReal_edist_sq hU).contMDiffAt (isOpen_eball.mem_nhds hq)
  have := (Real.contDiffAt_sqrt (n := ∞) (pow_pos hpos 2).ne').contMDiffAt.comp q hsq
  exact this.congr_of_eventuallyEq (.of_forall fun y ↦ (Real.sqrt_sq ENNReal.toReal_nonneg).symm)

/-- The gradient of the distance from the centre of a normal ball has norm `1` away from the
centre. -/
theorem norm_mgradient_toReal_edist (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ eball p (ENNReal.ofReal R)) (hne : q ≠ p) :
    ‖mgradient I (fun y ↦ (edist p y).toReal) q‖ = 1 := by
  have hR : 0 < R := ENNReal.ofReal_pos.1 (pos_of_mem_eball hq)
  let q' : eballTopOpens p := ⟨q, eball_subset_eball le_top hq⟩
  have hd := (h.contMDiffAt_toReal_edist hU hq hne).mdifferentiableAt (by simp)
  have hn := (IsLocalRiemannianIsometry.subtype_val (I := I) (eballTopOpens p)).norm_mgradient_comp
    (x := q') hd
  rw [← hn, toReal_edist_comp_val]
  refine (isNormalDomain_ball_centre h hU hR).norm_mgradient_dist subset_rfl (r := R) ?_
    fun heq ↦ hne (congrArg Subtype.val heq)
  rw [← eball_ofReal]
  exact hq

/-- The gradient of the squared distance from the centre of a normal ball has norm twice the
distance. -/
theorem norm_mgradient_toReal_edist_sq (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    (hq : q ∈ eball p (ENNReal.ofReal R)) :
    ‖mgradient I (fun y ↦ (edist p y).toReal ^ 2) q‖ = 2 * (edist p q).toReal := by
  have hR : 0 < R := ENNReal.ofReal_pos.1 (pos_of_mem_eball hq)
  let q' : eballTopOpens p := ⟨q, eball_subset_eball le_top hq⟩
  have hd := ((h.contMDiffOn_toReal_edist_sq hU).contMDiffAt
    (isOpen_eball.mem_nhds hq)).mdifferentiableAt (by simp)
  have hn := (IsLocalRiemannianIsometry.subtype_val (I := I) (eballTopOpens p)).norm_mgradient_comp
    (x := q') hd
  have hq' : q' ∈ Metric.ball (centre p) R := by rw [← eball_ofReal]; exact hq
  rw [← hn]
  have := (isNormalDomain_ball_centre h hU hR).norm_mgradient_dist_sq subset_rfl hq'
  simp only [dist_edist] at this
  exact this

/-- **Hessian comparison for the squared distance.** On a normal ball about `p` on which the radial
sectional curvatures are at most `κ`, and below the radius `π / √κ` when `κ > 0`, the Hessian of the
squared distance `r²` from `p` is at least `min(2, 2 r c(r))` times the metric, where `c` is the
model cotangent `TauCeti.curvatureCotangent κ`. -/
theorem min_mul_norm_sq_le_hessian_toReal_edist_sq (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U)
    (hK : ∀ q ∈ eball p (ENNReal.ofReal R), q ≠ p → ∀ a : TangentSpace I q,
      LinearIndependent ℝ ![a, mgradient I (fun y ↦ (edist p y).toReal) q] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) q a
          (mgradient I (fun y ↦ (edist p y).toReal) q) ≤ κ)
    (hq : q ∈ eball p (ENNReal.ofReal R)) (hne : q ≠ p)
    (hmodel : 0 < κ → (edist p q).toReal < π / √κ) (v : TangentSpace I q) :
    min 2 (2 * (edist p q).toReal * curvatureCotangent κ (edist p q).toReal) * ‖v‖ ^ 2 ≤
      hessian I (fun y ↦ (edist p y).toReal ^ 2) q v v := by
  have hR : 0 < R := ENNReal.ofReal_pos.1 (pos_of_mem_eball hq)
  have hf := IsLocalRiemannianIsometry.subtype_val (I := I) (eballTopOpens p)
  let q' : eballTopOpens p := ⟨q, eball_subset_eball le_top hq⟩
  have hq' : q' ∈ Metric.ball (centre p) R := by rw [← eball_ofReal]; exact hq
  obtain ⟨w, rfl⟩ := hf.mfderiv_surjective q' v
  have hd : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (edist p y).toReal ^ 2) q :=
    ((h.contMDiffOn_toReal_edist_sq hU).contMDiffAt (isOpen_eball.mem_nhds hq)).of_le (by simp)
  have hH := hf.hessian_comp (x := q') hd w w
  have hmain := (isNormalDomain_ball_centre h hU hR).min_mul_norm_sq_le_hessian_dist_sq
    (κ := κ) subset_rfl (fun y hy hyne a ha ↦ ?_) hq' (fun heq ↦ hne (congrArg Subtype.val heq))
    (by rw [dist_edist]; exact hmodel) w
  · rw [hf.norm_mfderiv, ← hH]
    simp only [dist_edist] at hmain
    exact hmain
  · have hyM : (y : M) ∈ eball p (ENNReal.ofReal R) := by rw [← eball_ofReal] at hy; exact hy
    have hyne' : (y : M) ≠ p := fun heq ↦ hyne (Subtype.ext heq)
    have hg := mfderiv_mgradient_dist_centre
      ((h.contMDiffAt_toReal_edist hU hyM hyne').mdifferentiableAt (by simp))
    rw [← hf.sectionalCurvature_mfderiv, hg]
    refine hK y hyM hyne' _ ?_
    have := ha.map' (mfderiv I I (Subtype.val : eballTopOpens p → M) y).toLinearMap
      (LinearMap.ker_eq_bot.2 (hf.mfderiv_injective y))
    convert this using 1
    ext i
    fin_cases i
    · rfl
    · exact hg.symm

end IsNormalDomain

/-- The Hessian of the squared distance from `p` at `p` is twice the Riemannian inner product. -/
theorem hessian_toReal_edist_sq_self (p : M) (v w : TangentSpace I p) :
    hessian I (fun y ↦ (edist p y).toReal ^ 2) p v w = 2 * ⟪v, w⟫_ℝ := by
  obtain ⟨R, hR, h⟩ := exists_isNormalDomain_ball (I := I) p
  have hf := IsLocalRiemannianIsometry.subtype_val (I := I) (eballTopOpens p)
  have hd : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (edist p y).toReal ^ 2) (centre p : M) :=
    ((h.contMDiffOn_toReal_edist_sq subset_rfl).contMDiffAt
      (eball_mem_nhds p (ENNReal.ofReal_pos.2 hR))).of_le (by simp)
  obtain ⟨v, rfl⟩ := hf.mfderiv_surjective (centre p) v
  obtain ⟨w, rfl⟩ := hf.mfderiv_surjective (centre p) w
  have := hessian_dist_sq_self (I := I) (centre p) v w
  simp only [dist_edist] at this
  exact (hf.hessian_comp hd v w).symm.trans (this.trans
    (congrArg (2 * ·) (hf.inner_mfderiv (centre p) v w).symm))

end TauCeti.Manifold
