/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Lifting
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Exponential fiber multiplicity from the center fiber

A nonsingular tangent ball has at least as many inverse images over each point of a smaller
intrinsic ball as there are sufficiently interior inverse images over the center. The radial
minimizing geodesic has length less than the smaller radius, and its lifts stay distinct.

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
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- A chosen family of distinct center preimages with radial margin `r` lifts to a family of
the same size in each fiber over the intrinsic ball of radius `r`. Every new preimage has norm
at most the starting norm plus the distance travelled. -/
theorem exists_injective_riemannianExp_fiber_of_mem_ball {p x : M} {ι : Type*}
    {r R : ℝ} (hx : x ∈ ball p r)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {y : ι → TangentSpace I p} (hy : Injective y)
    (hproj : ∀ i, riemannianExp I M p (y i) = p) (hmargin : ∀ i, ‖y i‖ + r < R) :
    ∃ z : ι → TangentSpace I p, Injective z ∧
      ∀ i, ‖z i‖ ≤ ‖y i‖ + dist p x ∧ riemannianExp I M p (z i) = x := by
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · exact ⟨y, hy, fun j ↦ (hempty.false j).elim⟩
  obtain ⟨i⟩ := hnonempty
  have hrR : r ≤ R := ((le_add_of_nonneg_left (norm_nonneg (y i))).trans_lt (hmargin i)).le
  have hdom : ball (0 : TangentSpace I p) R ⊆ expDomain I M p :=
    fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)
  have hdist : dist p x < r := by simpa only [mem_ball, dist_comm p x] using hx
  obtain ⟨v, hvx, hv⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain hdom (hdist.trans_le hrR)
  have hvdom : v ∈ expDomain I M p := hdom (mem_ball_zero_iff.mpr (hv ▸ hdist.trans_le hrR))
  have hmaps : MapsTo (fun t : ℝ ↦ t • v) (Icc 0 1) (expDomain I M p) :=
    fun _ ht ↦ (starConvex_expDomain p).smul_mem hvdom ht.1 ht.2
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc 0 1) :=
    ((contMDiffOn_riemannianExp (I := I) p).of_le (by simp)).comp
      (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn hmaps
  have hlen : pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 ≤
      ENNReal.ofReal (dist p x) := by
    rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval zero_mem_geodesicInterval
      (mem_expDomain_iff.mp hvdom), sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm, hv]
  obtain ⟨z, hz, hzp⟩ := exists_injective_riemannianExp_fiber_at_curve_endpoint
    dist_nonneg hinj zero_le_one hs hlen hy
    (fun i ↦ by simpa only [zero_smul, riemannianExp_zero] using hproj i)
    (fun i ↦ (add_le_add (le_refl ‖y i‖) hdist.le).trans_lt (hmargin i))
  exact ⟨z, hz, fun i ↦ ⟨(hzp i).1, by simpa only [one_smul, hvx] using (hzp i).2⟩⟩

end TauCeti.Manifold
