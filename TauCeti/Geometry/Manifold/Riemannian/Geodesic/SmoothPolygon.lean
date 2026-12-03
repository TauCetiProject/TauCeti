/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath

/-!
# Smooth geodesic polygons

When each vertex has a normal ball of radius `r`, consecutive vertices closer than `r`
can be joined by short geodesics. The collared time changes make the result smooth
with length equal to the sum of the side lengths. Open neighbourhoods with a common
normal radius also give joint continuity in the vertices and time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

section Definition

variable (I) (r : ℝ) (v : ℤ → M)

/-- A short geodesic side with its time changed to be constant near both endpoints. -/
private def smoothGeodesicSide (k : ℤ) (t : ℝ) : M :=
  riemannianExp I M (v k) (collaredSmoothTransition (t - k) •
    riemannianLog I M (v k) (ball 0 r) (v (k + 1)))

/-- The collared radial interpolant of the vertices `v k`. If the vertices admit normal
balls of radius `r` and successive vertices have distance less than `r`, the interpolant
passes through them at integer times and follows a short geodesic on each unit interval. -/
def smoothGeodesicPolygon (t : ℝ) : M :=
  smoothGeodesicSide I r v ⌊t⌋ t

end Definition

variable {r : ℝ} {v : ℤ → M} (hr : ∀ k, IsNormalDomain I M (v k) (ball 0 r))
  (hv : ∀ k, dist (v k) (v (k + 1)) < r)

omit [IsRiemannianManifold I M] in
private theorem smoothGeodesicSide_eq_start {k : ℤ} {t : ℝ} (ht : t - k ≤ 1 / 4) :
    smoothGeodesicSide I r v k t = v k := by
  simp [smoothGeodesicSide, collaredSmoothTransition_eq_zero_of_le ht]

include hr hv in
private theorem smoothGeodesicSide_eq_end {k : ℤ} {t : ℝ} (ht : 3 / 4 ≤ t - k) :
    smoothGeodesicSide I r v k t = v (k + 1) := by
  rw [smoothGeodesicSide, collaredSmoothTransition_eq_one_of_ge ht, one_smul]
  exact riemannianExp_riemannianLog
    ((hr k).mem_image_riemannianExp_ball subset_rfl (hv k))

include hr hv in
private theorem smoothGeodesicPolygon_eqOn_side (k : ℤ) :
    EqOn (smoothGeodesicPolygon I r v) (smoothGeodesicSide I r v k) (Icc (k : ℝ) (k + 1)) := by
  intro t ht
  obtain h | h := ht.2.lt_or_eq
  · rw [smoothGeodesicPolygon, Int.floor_eq_iff.2 ⟨ht.1, h⟩]
  have hk : ⌊t⌋ = k + 1 := by rw [h, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
  rw [smoothGeodesicPolygon, hk, smoothGeodesicSide_eq_start,
    smoothGeodesicSide_eq_end hr hv]
  · rw [h]
    linarith
  · rw [h, Int.cast_add, Int.cast_one]
    norm_num

include hr hv in
/-- On the closed interval from `k` to `k+1`, the polygon follows the collared
parametrization of the short geodesic between the two vertices. -/
theorem smoothGeodesicPolygon_apply_of_mem_Icc {k : ℤ} {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    smoothGeodesicPolygon I r v t =
      riemannianExp I M (v k) (collaredSmoothTransition (t - k) •
        riemannianLog I M (v k) (ball 0 r) (v (k + 1))) :=
  smoothGeodesicPolygon_eqOn_side hr hv k ht

include hr hv in
/-- The smooth polygon is constant near a vertex. -/
theorem smoothGeodesicPolygon_eq_of_dist_lt {k : ℤ} {t : ℝ} (ht : dist t k < 1 / 4) :
    smoothGeodesicPolygon I r v t = v k := by
  rw [Real.dist_eq, abs_lt] at ht
  obtain h | h := le_or_gt (k : ℝ) t
  · rw [smoothGeodesicPolygon_eqOn_side hr hv k ⟨h, by linarith [ht.2]⟩]
    exact smoothGeodesicSide_eq_start ht.2.le
  · rw [smoothGeodesicPolygon_eqOn_side hr hv (k - 1) (by
      simp only [Int.cast_sub, Int.cast_one]
      exact ⟨by linarith [ht.1], by linarith⟩)]
    rw [smoothGeodesicSide_eq_end hr hv (by
      simp only [Int.cast_sub, Int.cast_one]
      linarith [ht.1]), sub_add_cancel]

omit [IsRiemannianManifold I M] in
/-- The smooth polygon passes through each vertex at its assigned time. -/
@[simp]
theorem smoothGeodesicPolygon_intCast (k : ℤ) :
    smoothGeodesicPolygon I r v (k : ℝ) = v k := by
  rw [smoothGeodesicPolygon, Int.floor_intCast]
  exact smoothGeodesicSide_eq_start (by simp)

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- A period in the integer vertex sequence is also a period of the smooth polygon. -/
theorem smoothGeodesicPolygon_periodic {m : ℤ} (hp : Periodic v m) :
    Periodic (smoothGeodesicPolygon I r v) (m : ℝ) := by
  intro t
  have hnext : v (⌊t⌋ + m + 1) = v (⌊t⌋ + 1) := by
    rw [add_right_comm, hp]
  unfold smoothGeodesicPolygon smoothGeodesicSide
  rw [Int.floor_add_intCast, hp ⌊t⌋, hnext, Int.cast_add, add_sub_add_right_eq_sub]

include hr hv in
/-- Every point of a side stays within the distance between its endpoints
of the starting vertex. -/
theorem dist_smoothGeodesicPolygon_le {k : ℤ} {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    dist (smoothGeodesicPolygon I r v t) (v k) ≤ dist (v k) (v (k + 1)) := by
  let h := hr k
  have hy := h.mem_image_riemannianExp_ball subset_rfl (hv k)
  have hs := collaredSmoothTransition_mem (t - k)
  rw [smoothGeodesicPolygon_apply_of_mem_Icc hr hv ht, dist_comm _ (v k),
    h.dist_riemannianExp_eq_of_mem_ball subset_rfl (h.smul_mem (riemannianLog_mem hy) hs.1 hs.2),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hd := congrArg ENNReal.toReal (h.edist_eq_enorm_riemannianLog_of_mem_ball subset_rfl hy)
  rw [← dist_edist, toReal_eNorm] at hd
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_eq hd.symm

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem smoothGeodesicSide_eq_comp (k : ℤ) :
    smoothGeodesicSide I r v k =
      (fun s : ℝ ↦ riemannianExp I M (v k)
        (s • riemannianLog I M (v k) (ball 0 r) (v (k + 1)))) ∘
          (fun t : ℝ ↦ collaredSmoothTransition (t - k)) := by
  rfl

include hr hv in
private theorem contMDiffAt_smoothGeodesicSidePath (k : ℤ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContMDiffAt 𝓘(ℝ) I ∞ (fun u : ℝ ↦ riemannianExp I M (v k)
      (u • riemannianLog I M (v k) (ball 0 r) (v (k + 1)))) s := by
  have h := hr k
  have hy := h.mem_image_riemannianExp_ball subset_rfl (hv k)
  have hseg := contMDiffAt_riemannianExp
    (h.subset_expDomain (h.smul_mem (riemannianLog_mem hy) hs.1 hs.2))
  exact hseg.comp s (contMDiffAt_id.smul contMDiffAt_const)

private theorem contDiff_smoothGeodesicSideTime (k : ℤ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ collaredSmoothTransition (s - k)) :=
  (contDiff_collaredSmoothTransition le_rfl).comp (contDiff_id.sub contDiff_const)

include hr hv in
/-- The collar preserves the length of a side, which equals the distance
between the two vertices. -/
theorem pathELength_smoothGeodesicPolygon_side (k : ℤ) :
    pathELength I (smoothGeodesicPolygon I r v) k (k + 1) = edist (v k) (v (k + 1)) := by
  let σ : ℝ → ℝ := fun t ↦ collaredSmoothTransition (t - k)
  let γ : ℝ → M := fun s ↦ riemannianExp I M (v k)
    (s • riemannianLog I M (v k) (ball 0 r) (v (k + 1)))
  have hσ : ContDiff ℝ ∞ σ := contDiff_smoothGeodesicSideTime k
  have hmono : Monotone σ := by
    intro a b hab
    simp only [σ, collaredSmoothTransition_def]
    exact Real.smoothTransition.monotone (by linarith)
  have h₀ : σ k = 0 := collaredSmoothTransition_eq_zero_of_le (by simp)
  have h₁ : σ (k + 1) = 1 := collaredSmoothTransition_eq_one_of_ge (by
    rw [add_sub_cancel_left]
    norm_num)
  have hy := (hr k).mem_image_riemannianExp_ball subset_rfl (hv k)
  have hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1) := by
    intro s hs
    exact (contMDiffAt_smoothGeodesicSidePath hr hv k hs).contMDiffWithinAt
  have heq : EqOn (smoothGeodesicPolygon I r v) (γ ∘ σ) (Icc (k : ℝ) (k + 1)) := by
    simpa only [smoothGeodesicSide_eq_comp k, γ, σ] using
      smoothGeodesicPolygon_eqOn_side hr hv k
  have hγ' : MDifferentiableOn 𝓘(ℝ) I γ (Icc (σ k) (σ (k + 1))) := by
    rw [h₀, h₁]
    exact hγ.mdifferentiableOn (by simp)
  rw [pathELength_congr heq, pathELength_comp_of_monotoneOn
    (by linarith : (k : ℝ) ≤ k + 1) (hmono.monotoneOn _)
    (hσ.differentiable (by simp)).differentiableOn hγ', h₀, h₁]
  exact (hr k).pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hy

include hr hv in
/-- The length from `0` to `n` is the sum of the `n` chord lengths `edist (v i) (v (i + 1))`. -/
theorem pathELength_smoothGeodesicPolygon (n : ℕ) :
    pathELength I (smoothGeodesicPolygon I r v) 0 n =
      ∑ i : Fin n, edist (v i.val) (v ((i.val : ℤ) + 1)) := by
  let τ : Fin (n + 1) → ℝ := fun i ↦ i.val
  have hτ (i : Fin n) : τ i.castSucc ≤ τ i.succ := by
    dsimp [τ]
    exact_mod_cast Nat.le_succ i.val
  have hsum := sum_pathELength_eq (I := I) (γ := smoothGeodesicPolygon I r v) τ hτ
  simp only [τ, Fin.val_zero, Nat.cast_zero, Fin.val_last] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simpa only [τ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, Int.cast_natCast]
    using pathELength_smoothGeodesicPolygon_side hr hv (i.val : ℤ)

/-! ### Smoothness in time and continuity in the vertices -/

include hr hv in
private theorem contMDiff_smoothGeodesicSide (k : ℤ) :
    ContMDiff 𝓘(ℝ) I ∞ (smoothGeodesicSide I r v k) := by
  rw [smoothGeodesicSide_eq_comp k]
  intro t
  exact (contMDiffAt_smoothGeodesicSidePath hr hv k
    (collaredSmoothTransition_mem (t - k))).comp t
      (contDiff_smoothGeodesicSideTime k).contMDiff.contMDiffAt

private theorem smoothGeodesicPolygon_eventually_eq_side_or_vertex (t : ℝ) :
    ∃ k : ℤ,
      (∀ᶠ s in 𝓝 t, ∀ (v : ℤ → M), (∀ i, IsNormalDomain I M (v i) (ball 0 r)) →
        (∀ i, dist (v i) (v (i + 1)) < r) →
        smoothGeodesicPolygon I r v s = smoothGeodesicSide I r v k s) ∨
      (∀ᶠ s in 𝓝 t, ∀ (v : ℤ → M), (∀ i, IsNormalDomain I M (v i) (ball 0 r)) →
        (∀ i, dist (v i) (v (i + 1)) < r) →
        smoothGeodesicPolygon I r v s = v k) := by
  let k := ⌊t⌋
  refine ⟨k, ?_⟩
  obtain h | h := (Int.floor_le t).lt_or_eq
  · left
    have ht : t ∈ Ioo (k : ℝ) (k + 1) := ⟨h, Int.lt_floor_add_one t⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    intro v hr hv
    exact smoothGeodesicPolygon_eqOn_side hr hv k ⟨hs.1.le, hs.2.le⟩
  · right
    have hk : (k : ℝ) = t := h
    have ht : t ∈ ball (k : ℝ) (1 / 4) := by rw [hk]; norm_num
    filter_upwards [isOpen_ball.mem_nhds ht] with s hs
    intro v hr hv
    exact smoothGeodesicPolygon_eq_of_dist_lt hr hv hs

include hr hv in
/-- The collared sides give a smooth curve, including at the integer vertices. -/
theorem contMDiff_smoothGeodesicPolygon : ContMDiff 𝓘(ℝ) I ∞ (smoothGeodesicPolygon I r v) := by
  intro t
  obtain ⟨k, h | h⟩ :=
    smoothGeodesicPolygon_eventually_eq_side_or_vertex (I := I) (M := M) (r := r) t
  · exact ((contMDiff_smoothGeodesicSide hr hv k) t).congr_of_eventuallyEq
      (h.mono fun _ hs ↦ hs v hr hv)
  · exact (contMDiffAt_const (c := v k)).congr_of_eventuallyEq (h.mono fun _ hs ↦ hs v hr hv)

variable {U : Set M} (hU : IsOpen U) (hnorm : ∀ q ∈ U, IsNormalDomain I M q (ball 0 r))
variable {X : Type*} [TopologicalSpace X] {q : X → ℤ → M}
  (hqmem : ∀ x k, q x k ∈ U)
  (hq : ∀ x k, dist (q x k) (q x (k + 1)) < r)

include hU hnorm hqmem hq in
private theorem continuous_smoothGeodesicSide (hc : ∀ k, Continuous (q · k)) (k : ℤ) :
    Continuous (fun p : X × ℝ ↦ smoothGeodesicSide I r (q p.1) k p.2) := by
  have hpair : Continuous (fun p : X × ℝ ↦ (q p.1 k, q p.1 (k + 1))) :=
    ((hc k).comp continuous_fst).prodMk ((hc (k + 1)).comp continuous_fst)
  exact (contMDiffOn_riemannianExp_smul_riemannianLog hU hnorm).continuousOn.comp_continuous
    (hpair.prodMk ((contDiff_smoothGeodesicSideTime k).continuous.comp continuous_snd))
    fun p ↦ ⟨⟨hqmem p.1 k, (hnorm _ (hqmem p.1 k)).mem_image_riemannianExp_ball
      subset_rfl (hq p.1 k)⟩, collaredSmoothTransition_mem (p.2 - k)⟩

include hU hnorm hqmem hq in
/-- A family of smooth geodesic polygons is jointly continuous in the parameter
and time whenever each vertex depends continuously on the parameter. -/
theorem continuous_smoothGeodesicPolygon (hc : ∀ k, Continuous (q · k)) :
    Continuous (fun p : X × ℝ ↦ smoothGeodesicPolygon I r (q p.1) p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨k, h | h⟩ :=
    smoothGeodesicPolygon_eventually_eq_side_or_vertex (I := I) (M := M) (r := r) p.2
  · apply (continuous_smoothGeodesicSide hU hnorm hqmem hq hc k).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := p) h] with s hs
    exact hs (q s.1) (fun i ↦ hnorm _ (hqmem s.1 i)) (hq s.1)
  · apply ((hc k).comp continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := p) h] with s hs
    exact hs (q s.1) (fun i ↦ hnorm _ (hqmem s.1 i)) (hq s.1)

end TauCeti.Manifold
