/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Exhaustion

/-!
# Distance comparison across coordinate annuli

On an asymptotically Euclidean end of order `0 < t < 1`, the distance to a fixed point
differs from the coordinate radius by `O(r^(1-t))`. The bound on a single annulus comes
from the differential estimate for the end chart. For the upper bound we follow a radial
segment. For the lower bound we split every competing path where it meets the inner
coordinate sphere, allowing it to leave the chart afterwards. The errors on successive
dyadic annuli form a geometric sum dominated by its last term.
-/

public section

open Bornology Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {t R : ℝ}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] [IsManifold I ∞ M]
  {φ : EuclideanSpace ℝ (Fin n) → M} {p : M} {x : EuclideanSpace ℝ (Fin n)}

/-- A distance lower bound can be checked by splitting at a separating coordinate sphere.
No minimizing geodesic or completeness assumption is needed. -/
theorem le_dist_of_forall_norm_eq (h : IsAsymptoticallyEuclideanEnd I t R φ) (ht : 0 < t)
    {a B : ℝ} (ha : R < a) (hp : p ∉ φ '' (closedBall 0 a)ᶜ) (hx : a ≤ ‖x‖)
    (hB : ∀ y, ‖y‖ = a → B ≤ dist p (φ y) + dist (φ y) (φ x)) :
    B ≤ dist p (φ x) := by
  let U := φ '' (closedBall 0 a)ᶜ
  let S := φ '' {y | a ≤ ‖y‖}
  have hU : IsOpen U := h.isOpen_image_of_subset isClosed_closedBall.isOpen_compl
    (compl_subset_compl.2 (closedBall_subset_closedBall ha.le))
  have hUS : U ⊆ S := image_mono fun y hy ↦ (lt_of_not_ge (mem_closedBall_zero_iff.not.mp hy)).le
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, IsRiemannianManifold.out (I := I)]
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h₀ h₁ hγ ↦ ?_
  have hc := isPreconnected_Icc.image γ hγ.continuousOn
  have hcover : γ '' Icc 0 1 ⊆ S ∪ Uᶜ := fun z _ ↦ or_iff_not_imp_right.2 fun hz ↦
    hUS (not_not.mp hz)
  obtain ⟨_, ⟨s, hs, rfl⟩, ⟨y, hy, he⟩, hout⟩ := isPreconnected_closed_iff.1 hc S Uᶜ
    (h.isClosed_image_setOf_le_norm ht ha) hU.isClosed_compl hcover
    ⟨φ x, ⟨1, right_mem_Icc.2 zero_le_one, h₁⟩, x, hx, rfl⟩
    ⟨p, ⟨0, left_mem_Icc.2 zero_le_one, h₀⟩, hp⟩
  have hya : ‖y‖ = a := le_antisymm (le_of_not_gt fun hlt ↦
    hout ⟨y, by simpa using hlt, he⟩) hy
  have hsplit := ENNReal.ofReal_le_ofReal (hB y hya)
  rw [he, ← h₀, ← h₁] at hsplit
  rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    at hsplit
  rw [← pathELength_add hs.1 hs.2]
  exact hsplit.trans (add_le_add
    (IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc_right hs.2)) hs.1)
    (IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc_left hs.1)) hs.2))

/-- Propagate a uniform distance error on a sphere to twice its radius, paying the
differential distortion only over the intervening annulus. -/
private theorem abs_dist_sub_norm_le_double (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) {a D ε : ℝ} (ha : R < a) (hp : p ∉ φ '' (closedBall 0 a)ᶜ)
    (hx : ‖x‖ = 2 * a) (hD : ∀ y, ‖y‖ = a → |dist p (φ y) - a| ≤ D)
    (hε : ∀ z, a ≤ ‖z‖ → ∀ v : EuclideanSpace ℝ (Fin n),
      |‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z v‖ - ‖v‖| ≤ ε * ‖v‖) :
    |dist p (φ x) - ‖x‖| ≤ D + ε * a := by
  have ha₀ := h.radius_pos.trans ha
  rw [hx, abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · refine h.le_dist_of_forall_norm_eq ht ha hp (by linarith) fun y hy ↦ ?_
    have hout : φ y ∉ φ '' (closedBall 0 a)ᶜ := by
      rintro ⟨z, hz, he⟩
      have hz' : a < ‖z‖ := by simpa using hz
      have hzy := h.injOn (by simpa using ha.trans hz') (by simpa [hy] using ha) he
      exact hz'.ne (hzy ▸ hy.symm)
    have hlow : (1 - ε) * a ≤ dist (φ y) (φ x) := by
      rcases le_total (1 - ε) 0 with he | he
      · exact (mul_nonpos_of_nonpos_of_nonneg he ha₀.le).trans dist_nonneg
      have hb := h.ofReal_mul_sub_le_riemannianEDist ha.le he (fun z hz v ↦ by
        have hz' : a < ‖z‖ := by simpa using hz
        linarith [(abs_le.mp (hε z hz'.le v)).1]) hout x
      rw [← IsRiemannianManifold.out, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
        dist_comm, hx] at hb
      linarith
    linarith [(abs_le.mp (hD y hy)).1]
  · let y := (1 / 2 : ℝ) • x
    have hy : ‖y‖ = a := by simp [y, norm_smul, hx]
    have hv : ‖x - y‖ = a := by
      rw [show x - y = y by dsimp [y]; module, hy]
    have hseg {z} (hz : z ∈ segment ℝ y x) : a ≤ ‖z‖ := by
      rw [segment_eq_image'] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      have he : y + θ • (x - y) = (1 + θ) • y := by dsimp [y]; module
      beta_reduce
      rw [he, norm_smul, Real.norm_of_nonneg (by linarith [hθ.1]), hy]
      nlinarith [hθ.1]
    have hu : dist (φ y) (φ x) ≤ a + ε * a := by
      refine h.dist_le_of_norm_mfderiv_le (fun z hz ↦ by simpa using ha.trans_le (hseg hz))
        fun z hz ↦ ?_
      linarith [hv ▸ (abs_le.mp (hε z (hseg hz) (x - y))).2]
    linarith [(abs_le.mp (hD y hy)).2, dist_triangle p (φ y) (φ x)]

/-- A bound of order `1 - t` that absorbs the error of one doubling propagates from
the initial closed annulus to the whole exterior. -/
private theorem abs_dist_sub_norm_le_of_annulus (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) {b C K : ℝ} (hb : R < b) (hp : ∀ a ≥ b, p ∉ φ '' (closedBall 0 a)ᶜ)
    (hC : 0 ≤ C) (hd : ∀ z ∈ (closedBall 0 R)ᶜ, ∀ v : EuclideanSpace ℝ (Fin n),
      |‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z v‖ - ‖v‖| ≤ C * ‖z‖ ^ (-t) * ‖v‖)
    (hK : C ≤ K * (2 ^ (1 - t) - 1))
    (hbase : ∀ y, b ≤ ‖y‖ → ‖y‖ ≤ 2 * b → |dist p (φ y) - ‖y‖| ≤ K * ‖y‖ ^ (1 - t))
    (hx : b ≤ ‖x‖) : |dist p (φ x) - ‖x‖| ≤ K * ‖x‖ ^ (1 - t) := by
  have hb₀ := h.radius_pos.trans hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x‖ / b) (by norm_num : (1 : ℝ) < 2)
  have hbound := (div_lt_iff₀ hb₀).mp hk
  clear hk
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hbound
    exact (hbound.not_ge hx).elim
  | succ k ih =>
    rcases le_or_gt ‖x‖ (2 * b) with hsmall | hlarge
    · exact hbase x hx hsmall
    let a := ‖x‖ / 2
    have ha : b ≤ a := by dsimp [a]; linarith
    have ha₀ := hb₀.trans_le ha
    have he : ‖x‖ = 2 * a := by dsimp [a]; ring
    have hD (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ = a) :
        |dist p (φ y) - a| ≤ K * a ^ (1 - t) := by
      rw [← hy]
      rw [pow_succ] at hbound
      exact ih (ha.trans_eq hy.symm) (by linarith)
    refine (h.abs_dist_sub_norm_le_double ht (hb.trans_le ha) (hp a ha) he hD
      (ε := C * a ^ (-t)) ?_).trans ?_
    · intro z hz v
      exact (hd z (by simpa using hb.trans_le (ha.trans hz)) v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha₀ hz (neg_nonpos.mpr ht.le)) hC) (norm_nonneg v))
    · have hpow : a ^ (-t) * a = a ^ (1 - t) := by
        rw [← Real.rpow_add_one ha₀.ne', sub_eq_neg_add]
      rw [mul_assoc C, hpow, he, Real.mul_rpow (by norm_num) ha₀.le]
      linarith [mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ha₀.le (1 - t))]

/-- On an asymptotically Euclidean end of order `0 < t < 1`, the distance from any fixed
point differs from the coordinate radius by at most a constant times `‖x‖ ^ (1 - t)`
outside a sufficiently large ball. -/
theorem isBigO_dist_sub_norm (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) (ht' : t < 1) (p : M) :
    (fun x ↦ dist p (φ x) - ‖x‖) =O[cobounded (EuclideanSpace ℝ (Fin n))]
      (fun x ↦ ‖x‖ ^ (1 - t)) := by
  obtain ⟨C, hd⟩ := h.exists_abs_norm_mfderiv_sub_norm_le
  obtain ⟨b, hbAll⟩ := eventually_atTop.1 ((eventually_gt_atTop R).and
    ((eventually_ge_atTop 1).and (h.eventually_notMem_image_compl_closedBall p)))
  obtain ⟨hb, hb₁, -⟩ := hbAll b le_rfl
  have hp := fun a ha ↦ (hbAll a ha).2.2
  let S := closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * b) \ ball 0 b
  have hs : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have hφ : ContinuousOn φ S := h.contMDiffOn.continuousOn.mono
    ((sdiff_subset_compl _ _).trans (compl_subset_compl.2 (closedBall_subset_ball hb)))
  have hdₚ : Continuous fun y : M ↦ dist p y := continuous_const.dist continuous_id
  have hc : ContinuousOn (fun x ↦ dist p (φ x) - ‖x‖) S :=
    (hdₚ.comp_continuousOn hφ).sub continuous_norm.continuousOn
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn hc
  have hpos := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr ht'))
  let K := max D (|C| / (2 ^ (1 - t) - 1))
  have hK : |C| ≤ K * (2 ^ (1 - t) - 1) := (div_le_iff₀ hpos).mp (le_max_right _ _)
  have hK₀ : 0 ≤ K := (div_nonneg (abs_nonneg _) hpos.le).trans (le_max_right _ _)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_cobounded_le_norm b] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine h.abs_dist_sub_norm_le_of_annulus ht hb hp (abs_nonneg C) ?_ hK ?_ hx
  · intro z hz v
    exact (hd z hz v).trans (by gcongr; exact le_abs_self C)
  · intro y hy hy'
    have hym : y ∈ S := ⟨mem_closedBall_zero_iff.mpr hy', mem_ball_zero_iff.not.mpr hy.not_gt⟩
    rw [← Real.norm_eq_abs]
    exact (hD y hym).trans ((le_max_left _ _).trans (le_mul_of_one_le_right hK₀
      (Real.one_le_rpow (hb₁.trans hy) (sub_nonneg.mpr ht'.le))))

end TauCeti.IsAsymptoticallyEuclideanEnd
