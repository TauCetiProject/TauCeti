/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# The differential of the squared distance in both endpoints

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r > 0` be a
radius whose tangent balls are normal domains. For two points `x`, `y` closer than `r`, moving the
end point `y` changes `dist x y ^ 2` at the rate `-2 ⟪log_y x, ·⟫`
(`TauCeti.Manifold.IsNormalDomain.mvfderiv_dist_sq_apply`): the squared distance grows fastest
directly away from `x`. Since the squared distance is jointly smooth in both end points
(`TauCeti.Manifold.contMDiffAt_dist_sq`), its differential on `M × M` is the sum of the two
partial differentials:

`d(dist²)_(x, y) (u, v) = -2 ⟪log_x y, u⟫ - 2 ⟪log_y x, v⟫`

(`TauCeti.Manifold.mvfderiv_dist_sq_prod_apply`). Read on a finite product `Mᶥ`, the squared
distance between two vertices `q i` and `q j` of a tuple has differential
`w ↦ -2 ⟪log_(q i) (q j), w i⟫ - 2 ⟪log_(q j) (q i), w j⟫`
(`TauCeti.Manifold.mvfderiv_dist_sq_apply_apply`). This is the term-by-term differential of the
discrete energies `½ ∑ dist(qᵢ, qᵢ₋₁)² / τᵢ` of Milnor's finite-dimensional approximations of path
and loop spaces by broken geodesics.

The logarithm also records the velocity at the far end of a segment: the radial geodesic
`s ↦ exp_x (s • log_x y)` arrives at `y` with velocity `-log_y x`
(`TauCeti.Manifold.riemannianLog_eq_neg_mfderiv_riemannianExp_riemannianLog`). So the partial
differential of the squared distance in `x` pairs with minus twice the velocity with which the
segment leaves `x`, and the one in `y` with twice the velocity with which it arrives at `y`.

## Main results

* `TauCeti.Manifold.mvfderiv_dist_sq_prod_apply`: the differential of `(x, y) ↦ dist x y ^ 2`.
* `TauCeti.Manifold.mvfderiv_dist_sq_apply_apply`: the differential of
  `q ↦ dist (q i) (q j) ^ 2` on a finite product of copies of `M`.
* `TauCeti.Manifold.riemannianLog_eq_neg_mfderiv_riemannianExp_riemannianLog`: the geodesic
  segment from `x` to `y` arrives at `y` with velocity `-log_y x`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {W : Set M} {r : ℝ}

/-- **The differential of the squared distance in both end points.** Let `x` lie in an open set
`W` on which the tangent balls of radius `r` are normal domains, let the tangent ball of radius `r`
at `y` be a normal domain, and let `dist x y < r`. Then the differential of
`(x, y) ↦ dist x y ^ 2` at `(x, y)` sends `(u, v)` to `-2 ⟪log_x y, u⟫ - 2 ⟪log_y x, v⟫`. -/
theorem mvfderiv_dist_sq_prod_apply (hWo : IsOpen W)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) {x y : M} (hx : x ∈ W)
    (hy : IsNormalDomain I M y (Metric.ball 0 r)) (hxy : dist x y < r)
    (v : TangentSpace (I.prod I) (x, y)) :
    mvfderiv (I.prod I) (fun z : M × M ↦ dist z.1 z.2 ^ 2) (x, y) v =
      -2 * inner ℝ (riemannianLog I M x (Metric.ball 0 r) y) (v.1 : TangentSpace I x) -
        2 * inner ℝ (riemannianLog I M y (Metric.ball 0 r) x) (v.2 : TangentSpace I y) := by
  have hd := (contMDiffAt_dist_sq hWo hW hx hxy).mdifferentiableAt (by simp)
  have hswap : (fun z : M ↦ dist z y ^ 2) = fun z ↦ dist y z ^ 2 :=
    funext fun z ↦ by rw [dist_comm]
  have h₁ := hy.mvfderiv_dist_sq_apply subset_rfl (hW x hx) subset_rfl
    (by rwa [dist_comm]) (v.1 : TangentSpace I x)
  have h₂ := (hW x hx).mvfderiv_dist_sq_apply subset_rfl hy subset_rfl hxy
    (v.2 : TangentSpace I y)
  rw [← hswap] at h₁
  rw [hd.mvfderiv_prod_eq_add_apply]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (by ring)

/-- **The differential of the squared distance between two vertices of a tuple.** If the tangent
balls of radius `r` are normal domains and `dist (q i) (q j) < r`, the differential of
`q ↦ dist (q i) (q j) ^ 2` on the product `Mᶥ` sends `w` to
`-2 ⟪log_(q i) (q j), w i⟫ - 2 ⟪log_(q j) (q i), w j⟫`. -/
theorem mvfderiv_dist_sq_apply_apply {ι : Type*} [Fintype ι]
    (hr : ∀ x : M, IsNormalDomain I M x (Metric.ball 0 r)) {q : ι → M} {i j : ι}
    (hq : dist (q i) (q j) < r) (w : ∀ k, TangentSpace I (q k)) :
    mvfderiv (ModelWithCorners.pi fun _ : ι ↦ I) (fun q : ι → M ↦ dist (q i) (q j) ^ 2) q w =
      -2 * inner ℝ (riemannianLog I M (q i) (Metric.ball 0 r) (q j)) (w i) -
        2 * inner ℝ (riemannianLog I M (q j) (Metric.ball 0 r) (q i)) (w j) := by
  have hf : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ I) (I.prod I)
      (fun q : ι → M ↦ (q i, q j)) q :=
    mdifferentiableAt_apply.prodMk mdifferentiableAt_apply
  have hg := (contMDiffAt_dist_sq isOpen_univ (fun x _ ↦ hr x) (mem_univ (q i)) hq
    ).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply q hg hf w
  rw [mfderiv_prodMk mdifferentiableAt_apply mdifferentiableAt_apply, mfderiv_apply,
    mfderiv_apply] at hcomp
  exact hcomp.trans (mvfderiv_dist_sq_prod_apply isOpen_univ (fun x _ ↦ hr x) (mem_univ _) (hr _)
    hq _)

/-- **The arrival velocity of a short geodesic segment.** If the tangent balls of radius `r` at `x`
and at `y` are normal domains and `dist x y < r`, the radial geodesic
`s ↦ exp_x (s • log_x y)` arrives at `y` with velocity `-log_y x`:
`log_y x = -d(exp_x)_v v` for `v = log_x y`. -/
theorem riemannianLog_eq_neg_mfderiv_riemannianExp_riemannianLog {x y : M}
    (hx : IsNormalDomain I M x (Metric.ball 0 r)) (hy : IsNormalDomain I M y (Metric.ball 0 r))
    (hxy : dist x y < r) :
    riemannianLog I M y (Metric.ball 0 r) x =
      -mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x)
        (riemannianLog I M x (Metric.ball 0 r) y) (riemannianLog I M x (Metric.ball 0 r) y) := by
  have hmem : y ∈ riemannianExp I M x '' Metric.ball 0 r :=
    hx.mem_image_riemannianExp_ball subset_rfl hxy
  set v := riemannianLog I M x (Metric.ball 0 r) y
  have hv : v ∈ Metric.ball 0 r := riemannianLog_mem hmem
  have hexp : riemannianExp I M x v = y := riemannianExp_riemannianLog hmem
  have hy' : IsNormalDomain I M (riemannianExp I M x v) (Metric.ball 0 r) := hexp ▸ hy
  have hlog := hy'.riemannianLog_eq_neg_mfderiv_riemannianExp_radial (hx.subset_expDomain hv) (by
      rw [mem_ball_zero_iff, norm_neg, norm_mfderiv_riemannianExp_radial (hx.subset_expDomain hv)]
      exact mem_ball_zero_iff.1 hv)
  rw [hexp] at hlog
  exact hlog

end TauCeti.Manifold
