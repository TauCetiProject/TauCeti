/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Lifting
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness

/-!
# Exponential fiber multiplicity from the center fiber

A nonsingular tangent ball has at least as many inverse images over each point of a smaller
intrinsic extended-metric ball as there are sufficiently interior inverse images over the
center. Lifts of near-minimizing curves populate a compact fiber. A vector of least norm
there gives a radial minimizing geodesic, whose lifts stay distinct.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A curve shorter than `r` gives a fiber point of norm at most `r` by lifting from zero. -/
private theorem exists_riemannianExp_eq_and_mem_closedBall_of_edist_lt {p x : M} {r R : ℝ}
    (hx : edist p x < ENNReal.ofReal r) (hrR : r < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    ∃ v : TangentSpace I p, v ∈ closedBall 0 r ∧ riemannianExp I M p v = x := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hx)
  have hdist : riemannianEDist I p x < ENNReal.ofReal r := by
    rwa [← IsRiemannianManifold.out (I := I) p x]
  obtain ⟨c, h₀, h₁, hc, hlen⟩ := exists_lt_of_riemannianEDist_lt hdist
  obtain ⟨l, -, -, hp, hm⟩ := exists_lift_riemannianExp_Icc hr.le hrR hinj hc h₀ hlen.le
  have one_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨l 1, hm one_mem, (hp one_mem).trans h₁⟩

/-- A least-norm vector in the compact confined fiber has norm equal to the extended distance. -/
private theorem exists_riemannianExp_eq_and_norm_eq_edist_toReal {p x : M} {r R : ℝ}
    (hx : edist p x < ENNReal.ofReal r) (hrR : r < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = x ∧ ‖v‖ = (edist p x).toReal := by
  let F := {v ∈ closedBall (0 : TangentSpace I p) r | riemannianExp I M p v = x}
  have hdom : closedBall (0 : TangentSpace I p) r ⊆ expDomain I M p := fun v hv ↦
    mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v (closedBall_subset_ball hrR hv))
  have hF : IsCompact F := (isCompact_closedBall (0 : TangentSpace I p) r).of_isClosed_subset
    (isClosed_closedBall.isClosed_eq
      ((contMDiffOn_riemannianExp (I := I) p).continuousOn.mono hdom) continuousOn_const)
    fun _ hv ↦ hv.1
  have hne : F.Nonempty := exists_riemannianExp_eq_and_mem_closedBall_of_edist_lt hx hrR hinj
  obtain ⟨v, hv, hmin⟩ := hF.exists_isMinOn hne continuous_norm.continuousOn
  have hfinite : edist p x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
  have hd : (edist p x).toReal < r := by
    have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hx)
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 (by rwa [ENNReal.ofReal_toReal hfinite])
  refine ⟨v, hv.2, le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨s, hds, hs⟩ := exists_between (lt_min h hd)
    have hsx : edist p x < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal hfinite]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hds)).2 hds
    obtain ⟨w, hw, hpw⟩ := exists_riemannianExp_eq_and_mem_closedBall_of_edist_lt
      hsx ((hs.trans_le (min_le_right _ _)).trans hrR) hinj
    have hwF : w ∈ F := ⟨closedBall_subset_closedBall (hs.le.trans (min_le_right _ _)) hw, hpw⟩
    exact (hmin hwF).not_gt
      ((mem_closedBall_zero_iff.mp hw).trans_lt (hs.trans_le (min_le_left _ _)))
  · have hbound := edist_riemannianExp_le (I := I) p v
    rw [hv.2, ← ofReal_norm] at hbound
    simpa only [ENNReal.toReal_ofReal (norm_nonneg v)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- A chosen family of distinct center preimages with radial margin `r` lifts to a family of
the same size in each fiber over the intrinsic ball of radius `r`. Every new preimage has norm
at most the starting norm plus the distance travelled. -/
theorem exists_injective_riemannianExp_fiber_of_mem_eball {p x : M} {ι : Type*}
    {r R : ℝ} (hx : x ∈ eball p (ENNReal.ofReal r))
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {y : ι → TangentSpace I p} (hy : Injective y)
    (hproj : ∀ i, riemannianExp I M p (y i) = p) (hmargin : ∀ i, ‖y i‖ + r < R) :
    ∃ z : ι → TangentSpace I p, Injective z ∧
      ∀ i, ‖z i‖ ≤ ‖y i‖ + (edist p x).toReal ∧ riemannianExp I M p (z i) = x := by
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · exact ⟨y, hy, fun j ↦ (hempty.false j).elim⟩
  obtain ⟨i⟩ := hnonempty
  have hrR : r < R := (le_add_of_nonneg_left (norm_nonneg (y i))).trans_lt (hmargin i)
  have hdom : ball (0 : TangentSpace I p) R ⊆ expDomain I M p :=
    fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)
  have hx' := mem_eball'.mp hx
  obtain ⟨v, hvx, hv⟩ :=
    exists_riemannianExp_eq_and_norm_eq_edist_toReal hx' hrR hinj
  have hfinite : edist p x ≠ ⊤ := (hx'.trans ENNReal.ofReal_lt_top).ne
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hx')
  have hdist : (edist p x).toReal < r := (ENNReal.ofReal_lt_ofReal_iff hr).1
    (by rwa [ENNReal.ofReal_toReal hfinite])
  have hvdom : v ∈ expDomain I M p := hdom (mem_ball_zero_iff.mpr (hv ▸ hdist.trans hrR))
  have hmaps : MapsTo (fun t : ℝ ↦ t • v) (Icc 0 1) (expDomain I M p) :=
    fun _ ht ↦ (starConvex_expDomain p).smul_mem hvdom ht.1 ht.2
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc 0 1) :=
    ((contMDiffOn_riemannianExp (I := I) p).of_le (by simp)).comp
      (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn hmaps
  have hlen : pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 ≤
      ENNReal.ofReal (edist p x).toReal := by
    rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval zero_mem_geodesicInterval
      (mem_expDomain_iff.mp hvdom), sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm, hv]
  obtain ⟨z, hz, hzp⟩ := exists_injective_riemannianExp_fiber_at_curve_endpoint
    ENNReal.toReal_nonneg hinj zero_le_one hs hlen hy
    (fun i ↦ by simpa only [zero_smul, riemannianExp_zero] using hproj i)
    (fun i ↦ (add_le_add (le_refl ‖y i‖) hdist.le).trans_lt (hmargin i))
  exact ⟨z, hz, fun i ↦ ⟨(hzp i).1, by simpa only [one_smul, hvx] using (hzp i).2⟩⟩

end TauCeti.Manifold
