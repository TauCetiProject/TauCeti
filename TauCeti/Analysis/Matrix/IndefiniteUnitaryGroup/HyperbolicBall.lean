/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The unit ball with its invariant metric

The open unit ball of `EuclideanSpace 𝕜 q`, with `𝕜` equal to `ℝ` or `ℂ`, carries the Euclidean
metric as a subtype. The type `TauCeti.HyperbolicBall 𝕜 q` is a copy of the ball with the metric
`TauCeti.ballDist`, for which the action of `PU(1, q)` is isometric. So the general theory of
isometric actions, for instance `TauCeti.translationLength`, applies to it.

The two metrics define the same topology (`TauCeti.HyperbolicBall.homeomorphBall`), and closed balls
of the invariant metric are compact, so the invariant metric is complete.

## Main definitions and results

* `TauCeti.HyperbolicBall`: the open unit ball with the metric `TauCeti.ballDist`.
* `TauCeti.HyperbolicBall.homeomorphBall`: the homeomorphism to the ball with its Euclidean metric.
* `TauCeti.HyperbolicBall.cosh_dist_div_sq` expresses the distance in Euclidean coordinates,
  with positive denominator factors by `TauCeti.HyperbolicBall.defect_pos`.
* `TauCeti.HyperbolicBall.dist_le_iff` and `TauCeti.HyperbolicBall.dist_lt_iff` describe closed and
  open balls by inequalities in Euclidean coordinates.
* `TauCeti.HyperbolicBall.exists_dist_lt_of_ne` gives a point strictly inside every closed ball
  containing two given distinct points.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Filter Metric MulAction Real Topology TauCeti.Matrix

namespace TauCeti

/-- The open unit ball of `EuclideanSpace 𝕜 q` **with the invariant metric** `TauCeti.ballDist`. -/
@[ext]
structure HyperbolicBall (𝕜 q : Type*) [RCLike 𝕜] [Fintype q] where
  /-- The point of the open unit ball. -/
  toBall : ball (0 : EuclideanSpace 𝕜 q) 1

namespace HyperbolicBall

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The points of `HyperbolicBall 𝕜 q` are those of the open unit ball. -/
def equivBall : HyperbolicBall 𝕜 q ≃ ball (0 : EuclideanSpace 𝕜 q) 1 where
  toFun := toBall
  invFun := mk

@[simp]
theorem equivBall_apply (x : HyperbolicBall 𝕜 q) : equivBall x = x.toBall :=
  (rfl)

@[simp]
theorem equivBall_symm_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) : equivBall.symm w = ⟨w⟩ :=
  (rfl)

instance : Nonempty (HyperbolicBall 𝕜 q) := ⟨⟨0, mem_ball_self one_pos⟩⟩

/-- The points of `HyperbolicBall 𝕜 q` have norm less than `1`. -/
theorem norm_toBall_lt_one (x : HyperbolicBall 𝕜 q) : ‖(x.toBall : EuclideanSpace 𝕜 q)‖ < 1 :=
  mem_ball_zero_iff.1 x.toBall.property

/-- **`TauCeti.ballDist` is a metric on the open unit ball.** -/
noncomputable instance : MetricSpace (HyperbolicBall 𝕜 q) where
  dist x y := ballDist x.toBall.val y.toBall.val
  dist_self x := ballDist_self _
  dist_comm x y := ballDist_comm _ _
  dist_triangle x y z := ballDist_triangle x.norm_toBall_lt_one.le y.norm_toBall_lt_one _
  eq_of_dist_eq_zero {x y} h := HyperbolicBall.ext <| Subtype.ext <|
    (ballDist_eq_zero_iff x.norm_toBall_lt_one y.norm_toBall_lt_one).1 h

/-- The distance of `HyperbolicBall 𝕜 q` is `TauCeti.ballDist`. -/
theorem dist_def (x y : HyperbolicBall 𝕜 q) : dist x y = ballDist x.toBall.val y.toBall.val :=
  (rfl)

/-! ### Distance bounds in Euclidean coordinates -/

/-- The defect `1 - ‖x‖ ^ 2` in the distance formula is positive inside the unit ball. -/
theorem defect_pos (x : HyperbolicBall 𝕜 q) : 0 < 1 - ‖x.toBall.val‖ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr x.norm_toBall_lt_one)

/-- The squared hyperbolic cosine of the scaled distance in Euclidean coordinates. -/
theorem cosh_dist_div_sq (x y : HyperbolicBall 𝕜 q) :
    cosh (dist x y / √2) ^ 2 =
      ‖1 - inner 𝕜 x.toBall.val y.toBall.val‖ ^ 2 /
        ((1 - ‖x.toBall.val‖ ^ 2) * (1 - ‖y.toBall.val‖ ^ 2)) := by
  rw [dist_def]
  exact cosh_ballDist_div_sq x.norm_toBall_lt_one y.norm_toBall_lt_one

/-- The sublevel condition for the distance to `a`, with the denominator cleared. -/
theorem dist_le_iff {a x : HyperbolicBall 𝕜 q} {r : ℝ} (hr : 0 ≤ r) :
    dist x a ≤ r ↔
      ‖1 - inner 𝕜 a.toBall.val x.toBall.val‖ ^ 2 ≤
        (cosh (r / √2) ^ 2 * (1 - ‖a.toBall.val‖ ^ 2)) * (1 - ‖x.toBall.val‖ ^ 2) := by
  have h := strictMonoOn_cosh_div_sq (by positivity : √2 ≠ 0)
  rw [dist_comm x a, ← h.le_iff_le (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr hr),
    cosh_dist_div_sq, div_le_iff₀ (mul_pos (defect_pos a) (defect_pos x)), mul_assoc]

/-- The strict sublevel condition for the distance to `a`, with the denominator cleared. -/
theorem dist_lt_iff {a x : HyperbolicBall 𝕜 q} {r : ℝ} (hr : 0 ≤ r) :
    dist x a < r ↔
      ‖1 - inner 𝕜 a.toBall.val x.toBall.val‖ ^ 2 <
        (cosh (r / √2) ^ 2 * (1 - ‖a.toBall.val‖ ^ 2)) * (1 - ‖x.toBall.val‖ ^ 2) := by
  have h := strictMonoOn_cosh_div_sq (by positivity : √2 ≠ 0)
  rw [dist_comm x a, ← h.lt_iff_lt (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr hr),
    cosh_dist_div_sq, div_lt_iff₀ (mul_pos (defect_pos a) (defect_pos x)), mul_assoc]

/-- For distinct `x,y` there is a point strictly inside every closed hyperbolic ball
containing them both. The point used here is the affine midpoint in the bounded model. -/
theorem exists_dist_lt_of_ne {x y : HyperbolicBall 𝕜 q} (hne : x ≠ y) :
    ∃ m : HyperbolicBall 𝕜 q, ∀ a : HyperbolicBall 𝕜 q, ∀ r : ℝ,
      dist x a ≤ r → dist y a ≤ r → dist m a < r := by
  let u := x.toBall.val
  let v := y.toBall.val
  let w := (2 : 𝕜)⁻¹ • (u + v)
  have huv : u ≠ v := fun h ↦ hne (HyperbolicBall.ext (Subtype.ext h))
  have hw : 2 * ‖w‖ ^ 2 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    dsimp only [w]
    rw [norm_smul, norm_inv, RCLike.norm_ofNat]
    nlinarith [parallelogram_law_with_norm 𝕜 u v, sq_pos_of_pos (norm_sub_pos_iff.mpr huv)]
  have hw1 : ‖w‖ < 1 := by
    have hu : ‖u‖ < 1 := x.norm_toBall_lt_one
    have hv : ‖v‖ < 1 := y.norm_toBall_lt_one
    nlinarith [norm_nonneg u, norm_nonneg v]
  let m : HyperbolicBall 𝕜 q := ⟨w, mem_ball_zero_iff.mpr hw1⟩
  refine ⟨m, fun a r hx hy ↦ ?_⟩
  have hr := dist_nonneg.trans hx
  let z := a.toBall.val
  let C := cosh (r / √2) ^ 2 * (1 - ‖z‖ ^ 2)
  have hC : 0 < C := mul_pos (sq_pos_of_pos (cosh_pos _)) (defect_pos a)
  have hmid : 1 - inner 𝕜 z w =
      (2 : 𝕜)⁻¹ * ((1 - inner 𝕜 z u) + (1 - inner 𝕜 z v)) := by
    rw [inner_smul_right, inner_add_right]
    ring
  have hle : 2 * ‖1 - inner 𝕜 z w‖ ^ 2 ≤
      ‖1 - inner 𝕜 z u‖ ^ 2 + ‖1 - inner 𝕜 z v‖ ^ 2 := by
    rw [hmid, norm_mul, norm_inv, RCLike.norm_ofNat]
    nlinarith [parallelogram_law_with_norm 𝕜 (1 - inner 𝕜 z u) (1 - inner 𝕜 z v),
      sq_nonneg ‖(1 - inner 𝕜 z u) - (1 - inner 𝕜 z v)‖]
  have hlt : ‖1 - inner 𝕜 z w‖ ^ 2 < C * (1 - ‖w‖ ^ 2) := by
    linarith only [hle, (dist_le_iff hr).mp hx, (dist_le_iff hr).mp hy,
      mul_lt_mul_of_pos_left hw hC]
  exact (dist_lt_iff hr).mpr hlt

/-! ### The action of `PU(1, q)` -/

section Action

variable [DecidableEq q]

/-- `PU(1, q)` acts on `HyperbolicBall 𝕜 q` as on the open unit ball. -/
noncomputable instance :
    MulAction (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (HyperbolicBall 𝕜 q) :=
  equivBall.mulAction _

/-- The action on `HyperbolicBall 𝕜 q` is the action on the open unit ball. -/
@[simp]
theorem toBall_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (x : HyperbolicBall 𝕜 q) :
    (γ • x).toBall = γ • x.toBall :=
  (rfl)

/-- `PU(1, q)` acts transitively on `HyperbolicBall 𝕜 q`, as on the open unit ball. -/
instance : IsPretransitive (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (HyperbolicBall 𝕜 q) :=
  ⟨fun x y ↦ (exists_smul_eq _ x.toBall y.toBall).imp fun _ h ↦
    HyperbolicBall.ext (by rw [toBall_smul, h])⟩

/-- **`PU(1, q)` acts by isometries** on the ball with its invariant metric. -/
instance : IsIsometricSMul (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (HyperbolicBall 𝕜 q) where
  isometry_smul γ := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_def, dist_def, toBall_smul, toBall_smul,
      ProjectiveIndefiniteUnitaryGroup.ballDist_smul_smul]

/-- An element of `PU(1, q)` has the same fixed points for both metrics of the ball. -/
theorem mem_fixedBy_iff {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜}
    {x : HyperbolicBall 𝕜 q} :
    x ∈ fixedBy (HyperbolicBall 𝕜 q) γ ↔
      x.toBall ∈ fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ := by
  rw [mem_fixedBy, mem_fixedBy, HyperbolicBall.ext_iff, toBall_smul]

end Action

/-! ### The topology -/

private theorem continuous_mk :
    Continuous (mk : ball (0 : EuclideanSpace 𝕜 q) 1 → HyperbolicBall 𝕜 q) := by
  refine continuous_iff_continuousAt.2 fun w ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h : Continuous fun w' : ball (0 : EuclideanSpace 𝕜 q) 1 ↦ ballDist w'.val w.val :=
    continuousOn_ballDist.comp_continuous (f := fun w' : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      (w'.val, w.val)) (by fun_prop) fun w' ↦ ⟨w'.property, w.property⟩
  simpa only [dist_def, ballDist_self] using h.tendsto w

/-- At the origin, `‖w‖ = tanh (d(0, w) / √2)` tends to `0` with the distance. -/
private theorem continuousAt_toBall_zero :
    ContinuousAt toBall (⟨0, mem_ball_self one_pos⟩ : HyperbolicBall 𝕜 q) := by
  refine tendsto_subtype_rng.2 (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  have h : Continuous fun x : HyperbolicBall 𝕜 q ↦
      tanh (dist (⟨0, mem_ball_self one_pos⟩ : HyperbolicBall 𝕜 q) x / √2) :=
    continuous_tanh.comp (by fun_prop)
  have h0 := h.tendsto ⟨0, mem_ball_self one_pos⟩
  rw [dist_self, zero_div, tanh_zero] at h0
  refine h0.congr fun x ↦ ?_
  rw [dist_def, ballDist_zero_left, mul_div_cancel_left₀ _ (by positivity),
    tanh_artanh ⟨by linarith [norm_nonneg x.toBall.val], x.norm_toBall_lt_one⟩]

private theorem continuous_toBall :
    Continuous (toBall : HyperbolicBall 𝕜 q → ball (0 : EuclideanSpace 𝕜 q) 1) := by
  classical
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  -- Move `x` to the origin by an element of `PU(1, q)`, which is continuous for both metrics.
  obtain ⟨γ, hγ⟩ := exists_smul_eq (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) x.toBall
    ⟨0, mem_ball_self one_pos⟩
  have hx : γ • x = ⟨0, mem_ball_self one_pos⟩ := HyperbolicBall.ext hγ
  have h := (continuous_const_smul γ⁻¹).continuousAt.comp
    ((hx ▸ continuousAt_toBall_zero).comp
      (isometry_smul (HyperbolicBall 𝕜 q) γ).continuous.continuousAt)
  exact h.congr (.of_forall fun y ↦ by simp)

/-- **The invariant metric and the Euclidean metric define the same topology** on the ball. -/
def homeomorphBall : HyperbolicBall 𝕜 q ≃ₜ ball (0 : EuclideanSpace 𝕜 q) 1 where
  toEquiv := equivBall
  continuous_toFun := continuous_toBall
  continuous_invFun := continuous_mk

@[simp]
theorem homeomorphBall_apply (x : HyperbolicBall 𝕜 q) : homeomorphBall x = x.toBall :=
  (rfl)

@[simp]
theorem homeomorphBall_symm_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    homeomorphBall.symm w = ⟨w⟩ :=
  (rfl)

/-- **The ball with its invariant metric is a proper space**: a closed ball about the origin is a
Euclidean closed ball of radius less than `1` (`TauCeti.setOf_ballDist_zero_le`), so it is compact.
In particular the invariant metric is complete. -/
instance : ProperSpace (HyperbolicBall 𝕜 q) := by
  refine .of_seq_closedBall (x := ⟨0, mem_ball_self one_pos⟩) tendsto_natCast_atTop_atTop
    (.of_forall fun n ↦ ?_)
  have hemb : IsEmbedding fun x : HyperbolicBall 𝕜 q ↦ (x.toBall : EuclideanSpace 𝕜 q) :=
    .comp .subtypeVal homeomorphBall.isEmbedding
  have himage : (fun x : HyperbolicBall 𝕜 q ↦ (x.toBall : EuclideanSpace 𝕜 q)) ''
      closedBall ⟨0, mem_ball_self one_pos⟩ n = closedBall 0 (tanh (n / √2)) := by
    rw [← setOf_ballDist_zero_le]
    ext w
    simp only [Set.mem_image, mem_closedBall', dist_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hw⟩ ↦ hw ▸ ⟨x.norm_toBall_lt_one, hx⟩,
      fun ⟨hw, h⟩ ↦ ⟨⟨w, mem_ball_zero_iff.2 hw⟩, h, rfl⟩⟩
  have := FiniteDimensional.proper_rclike 𝕜 (EuclideanSpace 𝕜 q)
  rw [hemb.isCompact_iff, himage]
  exact isCompact_closedBall _ _

end HyperbolicBall

end TauCeti
