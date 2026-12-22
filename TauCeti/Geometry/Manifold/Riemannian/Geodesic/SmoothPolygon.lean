/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Broken
public import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath

/-!
# Smooth geodesic polygons

For a sequence of vertices at integer times, join each consecutive pair by a short
geodesic. The collared smooth transition stops the curve near each vertex. The
result depends continuously on the vertices and is smooth in time, including at
the vertices.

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
  [IsRiemannianManifold I M] {r : ℝ}
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {v : ℤ → M} (hv : ∀ k, dist (v k) (v (k + 1)) < r)

/-- A short geodesic side with its time changed to be constant near both endpoints. -/
private def smoothGeodesicSide (k : ℤ) (t : ℝ) : M :=
  geodesicSegmentUnitPath hr ⟨(v k, v (k + 1)), hv k⟩
    (collaredSmoothTransitionUnit (t - k))

/-- The smooth polygon through vertices `v k` at integer times, obtained by
following the short geodesic on each unit interval and stopping near its endpoints. -/
def smoothGeodesicPolygon (t : ℝ) : M :=
  smoothGeodesicSide hr hv ⌊t⌋ t

private theorem smoothGeodesicSide_eq_start {k : ℤ} {t : ℝ} (ht : t - k ≤ 1 / 4) :
    smoothGeodesicSide hr hv k t = v k := by
  simp [smoothGeodesicSide, collaredSmoothTransitionUnit_eq_zero_of_le ht]

private theorem smoothGeodesicSide_eq_end {k : ℤ} {t : ℝ} (ht : 3 / 4 ≤ t - k) :
    smoothGeodesicSide hr hv k t = v (k + 1) := by
  simp [smoothGeodesicSide, collaredSmoothTransitionUnit_eq_one_of_ge ht]

private theorem smoothGeodesicPolygon_eqOn_side (k : ℤ) :
    EqOn (smoothGeodesicPolygon hr hv) (smoothGeodesicSide hr hv k) (Icc (k : ℝ) (k + 1)) := by
  intro t ht
  obtain h | h := ht.2.lt_or_eq
  · rw [smoothGeodesicPolygon, Int.floor_eq_iff.2 ⟨ht.1, h⟩]
  have hk : ⌊t⌋ = k + 1 := by rw [h, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
  rw [smoothGeodesicPolygon, hk, smoothGeodesicSide_eq_start hr hv,
    smoothGeodesicSide_eq_end hr hv]
  · rw [h]
    linarith
  · rw [h, Int.cast_add, Int.cast_one]
    norm_num

/-- On the closed interval from `k` to `k+1`, the polygon follows the collared
parametrization of the short geodesic between the two vertices. -/
theorem smoothGeodesicPolygon_apply_of_mem_Icc {k : ℤ} {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    smoothGeodesicPolygon hr hv t =
      geodesicSegmentUnitPath hr ⟨(v k, v (k + 1)), hv k⟩
        (collaredSmoothTransitionUnit (t - k)) :=
  smoothGeodesicPolygon_eqOn_side hr hv k ht

/-- The smooth polygon is constant near a vertex. -/
theorem smoothGeodesicPolygon_eq_of_dist_lt {k : ℤ} {t : ℝ} (ht : dist t k < 1 / 4) :
    smoothGeodesicPolygon hr hv t = v k := by
  rw [Real.dist_eq, abs_lt] at ht
  obtain h | h := le_or_gt (k : ℝ) t
  · rw [smoothGeodesicPolygon_eqOn_side hr hv k ⟨h, by linarith [ht.2]⟩]
    exact smoothGeodesicSide_eq_start hr hv ht.2.le
  · rw [smoothGeodesicPolygon_eqOn_side hr hv (k - 1) (by
      simp only [Int.cast_sub, Int.cast_one]
      exact ⟨by linarith [ht.1], by linarith⟩)]
    rw [smoothGeodesicSide_eq_end hr hv (by
      simp only [Int.cast_sub, Int.cast_one]
      linarith [ht.1]), sub_add_cancel]

/-- The smooth polygon passes through each vertex at its assigned time. -/
@[simp]
theorem smoothGeodesicPolygon_intCast (k : ℤ) :
    smoothGeodesicPolygon hr hv (k : ℝ) = v k :=
  smoothGeodesicPolygon_eq_of_dist_lt hr hv (by rw [dist_self]; norm_num)

/-- A period in the integer vertex sequence is also a period of the smooth polygon. -/
theorem smoothGeodesicPolygon_periodic {m : ℤ} (hp : Periodic v m) :
    Periodic (smoothGeodesicPolygon hr hv) (m : ℝ) := by
  intro t
  have hnext : v (⌊t⌋ + m + 1) = v (⌊t⌋ + 1) := by
    rw [add_right_comm, hp]
  simp only [smoothGeodesicPolygon, smoothGeodesicSide, Int.floor_add_intCast,
    geodesicSegmentUnitPath_apply, hp ⌊t⌋, hnext, Int.cast_add, add_sub_add_right_eq_sub]

/-- Every point of a side stays within the distance between its endpoints
of the starting vertex. -/
theorem dist_smoothGeodesicPolygon_le {k : ℤ} {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    dist (smoothGeodesicPolygon hr hv t) (v k) ≤ dist (v k) (v (k + 1)) := by
  let p : {p : M × M // dist p.1 p.2 < r} := ⟨(v k, v (k + 1)), hv k⟩
  rw [smoothGeodesicPolygon_apply_of_mem_Icc hr hv ht]
  exact dist_geodesicSegmentUnitPath_le_dist hr p _

private theorem smoothGeodesicSide_eq_comp (k : ℤ) :
    smoothGeodesicSide hr hv k =
      (fun s : ℝ ↦ riemannianExp I M (v k)
        (s • riemannianLog I M (v k) (ball 0 r) (v (k + 1)))) ∘
          (fun t : ℝ ↦ collaredSmoothTransition (t - k)) := by
  funext t
  simp only [smoothGeodesicSide, geodesicSegmentUnitPath_apply,
    coe_collaredSmoothTransitionUnit_eq, comp_apply]

include hr hv in
private theorem contMDiffAt_smoothGeodesicSidePath (k : ℤ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContMDiffAt 𝓘(ℝ) I ∞ (fun u : ℝ ↦ riemannianExp I M (v k)
      (u • riemannianLog I M (v k) (ball 0 r) (v (k + 1)))) s := by
  have hy := (hr (v k)).mem_image_riemannianExp_ball subset_rfl (hv k)
  have hseg := contMDiffAt_riemannianExp_smul_riemannianLog
    (I := I) (M := M) isOpen_univ (fun x _ ↦ hr x) (mem_univ (v k)) hy
    ((hr (v k)).subset_expDomain ((hr (v k)).smul_mem (riemannianLog_mem hy) hs.1 hs.2))
  exact hseg.comp s (contMDiffAt_const.prodMk contMDiffAt_id)

private theorem contDiff_smoothGeodesicSideTime (k : ℤ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ collaredSmoothTransition (s - k)) :=
  (contDiff_collaredSmoothTransition le_rfl).comp (contDiff_id.sub contDiff_const)

/-- The collar preserves the length of a side, which equals the distance
between the two vertices. -/
theorem pathELength_smoothGeodesicPolygon_side (k : ℤ) :
    pathELength I (smoothGeodesicPolygon hr hv) k (k + 1) = edist (v k) (v (k + 1)) := by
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
  have hy := (hr (v k)).mem_image_riemannianExp_ball subset_rfl (hv k)
  have hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1) := by
    intro s hs
    exact (contMDiffAt_smoothGeodesicSidePath hr hv k hs).contMDiffWithinAt
  have heq : EqOn (smoothGeodesicPolygon hr hv) (γ ∘ σ) (Icc (k : ℝ) (k + 1)) := by
    simpa only [smoothGeodesicSide_eq_comp hr hv k, γ, σ] using
      smoothGeodesicPolygon_eqOn_side hr hv k
  have hγ' : MDifferentiableOn 𝓘(ℝ) I γ (Icc (σ k) (σ (k + 1))) := by
    rw [h₀, h₁]
    exact hγ.mdifferentiableOn (by simp)
  rw [pathELength_congr heq, pathELength_comp_of_monotoneOn
    (by linarith : (k : ℝ) ≤ k + 1) (hmono.monotoneOn _)
    (hσ.differentiable (by simp)).differentiableOn hγ', h₀, h₁]
  exact (hr (v k)).pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hy

/-- The length from `0` to `n` is the sum of the `n` chord lengths `edist (v i) (v (i + 1))`. -/
theorem pathELength_smoothGeodesicPolygon (n : ℕ) :
    pathELength I (smoothGeodesicPolygon hr hv) 0 n =
      ∑ i : Fin n, edist (v i.val) (v ((i.val : ℤ) + 1)) := by
  let τ : Fin (n + 1) → ℝ := fun i ↦ i.val
  have hτ (i : Fin n) : τ i.castSucc ≤ τ i.succ := by
    dsimp [τ]
    exact_mod_cast Nat.le_succ i.val
  have hsum := sum_pathELength_eq (I := I) (γ := smoothGeodesicPolygon hr hv) τ hτ
  simp only [τ, Fin.val_zero, Nat.cast_zero, Fin.val_last] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simpa only [τ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, Int.cast_natCast]
    using pathELength_smoothGeodesicPolygon_side hr hv (i.val : ℤ)

/-! ### Smoothness in time and continuity in the vertices -/

private theorem contMDiff_smoothGeodesicSide (k : ℤ) :
    ContMDiff 𝓘(ℝ) I ∞ (smoothGeodesicSide hr hv k) := by
  rw [smoothGeodesicSide_eq_comp hr hv k]
  intro t
  exact (contMDiffAt_smoothGeodesicSidePath hr hv k (collaredSmoothTransition_mem (t - k))).comp t
    (contDiff_smoothGeodesicSideTime k).contMDiff.contMDiffAt

private theorem smoothGeodesicPolygon_eventually_eq_side_or_vertex (t : ℝ) :
    ∃ k : ℤ,
      (∀ᶠ s in 𝓝 t, ∀ (v : ℤ → M) (hv : ∀ i, dist (v i) (v (i + 1)) < r),
        smoothGeodesicPolygon hr hv s = smoothGeodesicSide hr hv k s) ∨
      (∀ᶠ s in 𝓝 t, ∀ (v : ℤ → M) (hv : ∀ i, dist (v i) (v (i + 1)) < r),
        smoothGeodesicPolygon hr hv s = v k) := by
  let k := ⌊t⌋
  refine ⟨k, ?_⟩
  obtain h | h := (Int.floor_le t).lt_or_eq
  · left
    have ht : t ∈ Ioo (k : ℝ) (k + 1) := ⟨h, Int.lt_floor_add_one t⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    intro v hv
    exact smoothGeodesicPolygon_eqOn_side hr hv k ⟨hs.1.le, hs.2.le⟩
  · right
    have hk : (k : ℝ) = t := h
    have ht : t ∈ ball (k : ℝ) (1 / 4) := by rw [hk]; norm_num
    filter_upwards [isOpen_ball.mem_nhds ht] with s hs
    intro v hv
    exact smoothGeodesicPolygon_eq_of_dist_lt hr hv hs

/-- The collared sides give a smooth curve, including at the integer vertices. -/
theorem contMDiff_smoothGeodesicPolygon : ContMDiff 𝓘(ℝ) I ∞ (smoothGeodesicPolygon hr hv) := by
  intro t
  obtain ⟨k, h | h⟩ := smoothGeodesicPolygon_eventually_eq_side_or_vertex hr t
  · exact ((contMDiff_smoothGeodesicSide hr hv k) t).congr_of_eventuallyEq
      (h.mono fun _ hs ↦ hs v hv)
  · exact (contMDiffAt_const (c := v k)).congr_of_eventuallyEq (h.mono fun _ hs ↦ hs v hv)

variable {X : Type*} [TopologicalSpace X] {q : X → ℤ → M}
  (hq : ∀ x k, dist (q x k) (q x (k + 1)) < r)

private theorem continuous_smoothGeodesicSide (hc : ∀ k, Continuous (q · k)) (k : ℤ) :
    Continuous (fun p : X × ℝ ↦ smoothGeodesicSide hr (hq p.1) k p.2) := by
  have hpair : Continuous (fun p : X × ℝ ↦ (q p.1 k, q p.1 (k + 1))) :=
    ((hc k).comp continuous_fst).prodMk ((hc (k + 1)).comp continuous_fst)
  have hpath := (geodesicSegmentUnitPath hr).continuous.comp
    (hpair.subtype_mk (fun p : X × ℝ ↦ hq p.1 k))
  exact hpath.eval (continuous_collaredSmoothTransitionUnit.comp
    (continuous_snd.sub continuous_const))

/-- A family of smooth geodesic polygons is jointly continuous in the parameter
and time whenever each vertex depends continuously on the parameter. -/
theorem continuous_smoothGeodesicPolygon (hc : ∀ k, Continuous (q · k)) :
    Continuous (fun p : X × ℝ ↦ smoothGeodesicPolygon hr (hq p.1) p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨k, h | h⟩ := smoothGeodesicPolygon_eventually_eq_side_or_vertex hr p.2
  · apply (continuous_smoothGeodesicSide hr hq hc k).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := p) h] with s hs
    exact hs (q s.1) (hq s.1)
  · apply ((hc k).comp continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := p) h] with s hs
    exact hs (q s.1) (hq s.1)

end TauCeti.Manifold
