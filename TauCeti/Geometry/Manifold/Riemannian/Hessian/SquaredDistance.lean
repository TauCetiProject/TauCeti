/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Radial
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squared distance on a normal ball

Let `U` be a normal domain at `p` containing the open tangent ball of radius `r`. On the metric
ball of radius `r > 0` about `p`, the distance from `p` is the norm of the Riemannian logarithm.
The logarithm is smooth across `p`, as is the squared norm on the tangent space, so the squared
distance `q ↦ dist p q ^ 2` is smooth on that ball. Since the logarithm vanishes
at `p` with identity differential there, and every point is the centre of such a ball, the
Hessian of the squared distance from any point `p` at `p` is twice the Riemannian metric.

Being smooth across `p`, the Hessian of the squared distance is therefore `2 g` up to an error
`O(d(p, q))` near `p`, uniformly in the tangent vectors. This is first proved in normal
coordinates, where the defect is a `C¹` family of bilinear forms on the fixed space `T_p M`
vanishing at the origin, and then transported to the manifold along `d log_p`.

Hence for every `c < 2` the Hessian of the squared distance is at least `c g` on a small enough
normal ball. The second derivative bound along exponential rays gives the same estimate for nearby
centres with a common normal radius. A finite cover gives one positive radius for all centres in a
compact set. Taking traces, the Laplacian of the squared distance is bounded below by any number
less than `2 dim M` there, with one radius for all centres in a compact set.
The positivity of the Hessian is what makes the boundary of the small closed geodesic balls
`{d(p, ·)² ≤ R²}` strictly convex.

## Main results

* `TauCeti.Manifold.hessian_dist_sq_self`: the Hessian of the squared distance from any point at
  that point is `2 g_p`.
* `TauCeti.Manifold.laplaceBeltrami_dist_pow_four_self`: the fourth power of the distance from any
  point has Laplacian zero at that point.
* `TauCeti.Manifold.exists_abs_hessian_dist_sq_riemannianExp_sub_le`: pulled back along `exp_p`,
  the Hessian of `d²` is twice the exponential pullback metric up to `O(‖v‖)`.
* `TauCeti.Manifold.exists_abs_hessian_dist_sq_sub_le`: near `p`, `Hess d² = 2 g + O(d)`.
* `TauCeti.Manifold.exists_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq`: for `c < 2`, every
  point is the centre of a normal ball on which `Hess d² ≥ c g`.
* `TauCeti.Manifold.exists_isOpen_mem_mul_norm_sq_le_hessian_dist_sq`: a common normal radius and
  the bound `Hess d² ≥ c g` for all centres and evaluation points in a neighbourhood.
* `IsCompact.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq`: one normal radius
  works for every centre in a compact set, with `Hess d² ≥ c g` throughout each ball.
* `IsCompact.exists_pos_isNormalDomain_ball_le_laplaceBeltrami_dist_sq`: one normal radius works
  for every centre in a compact set, with `Δ d² ≥ c` throughout each ball, for `c < 2 dim M`.
* `TauCeti.Manifold.IsNormalDomain.laplaceBeltrami_comp_dist_sq`: on a normal ball,
  `Δ G(d²) = G'(d²) Δ d² + 4 d² G''(d²)`.
* `TauCeti.Manifold.IsNormalDomain.contMDiff_comp_dist_sq`: `G(d²)` is smooth on the whole manifold
  when `G` vanishes past a radius inside the normal ball.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Chs. 5–6 and 11.
* Related formalizations: <https://github.com/frenzymath/lean-eval-submissions> and
  <https://github.com/frenzymath/PoincareConjecture>.
-/

public section

open Bundle Filter Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {r : ℝ}

/-- The Hessian of the squared distance from `p` at `p` is twice the Riemannian inner product. -/
@[simp] theorem hessian_dist_sq_self (p : M) (v w : TangentSpace I p) :
    hessian I (fun q ↦ dist p q ^ 2) p v w = 2 * inner ℝ v w := by
  obtain ⟨r, hr, h⟩ := exists_isNormalDomain_ball (I := I) p
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2 (riemannianLog I M p (Metric.ball 0 r)) p :=
    (h.contMDiffOn_riemannianLog.contMDiffAt
      (h.isOpen_image.mem_nhds h.self_mem_image)).of_le (by simp)
  have heq := h.dist_sq_eventuallyEq_norm_riemannianLog_sq subset_rfl hr
  have hdist : ContMDiffAt I 𝓘(ℝ) 2 (fun q ↦ dist p q ^ 2) p :=
    (contMDiffAt_dist_sq_self p).of_le (by simp)
  have hnorm : ContMDiffAt I 𝓘(ℝ) 2
      (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2) p :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp p hlog
  have hcrit := mvfderiv_norm_sq_comp_eq_zero_of_eq_zero (hlog.mdifferentiableAt (by simp))
    h.riemannianLog_self
  rw [hessian_eq_criticalHessian hdist BoundarylessManifold.isInteriorPoint
      (mvfderiv_dist_sq_self p),
    criticalHessian_congr_of_eventuallyEq heq,
    ← hessian_eq_criticalHessian hnorm BoundarylessManifold.isInteriorPoint hcrit,
    hessian_norm_sq_comp_of_eq_zero hlog BoundarylessManifold.isInteriorPoint
      h.riemannianLog_self]
  simp only [h.mvfderiv_riemannianLog_self, ContinuousLinearMap.id_apply]

/-- The Laplacian of the fourth power of distance vanishes at the center. -/
@[simp] theorem laplaceBeltrami_dist_pow_four_self (p : M) :
    laplaceBeltrami I (fun q ↦ dist p q ^ 4) p = 0 := by
  let d (q : M) := dist p q ^ 2
  have hd : ContMDiffAt I 𝓘(ℝ) 2 d p := (contMDiffAt_dist_sq_self p).of_le (by simp)
  have heq : (fun q ↦ dist p q ^ 4) = d * d := by
    funext q
    simp only [Pi.mul_apply, d]
    ring
  rw [heq, laplaceBeltrami_mul_of_contMDiffAt I hd hd]
  simp only [d, dist_self, zero_pow two_ne_zero, mgradient_dist_sq_self,
    inner_zero_left, zero_mul, mul_zero, add_zero]

/-- The Hessian of the squared distance from `p`, paired with the images of two fixed vectors under
`d exp_p` at `v`, is a `C¹` function of `v` near the origin. -/
private theorem contMDiffAt_hessian_dist_sq_riemannianExp (p : M) (ξ ζ : TangentSpace I p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) 1 (fun v ↦
      hessian I (fun x ↦ dist p x ^ 2) (riemannianExp I M p v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ξ)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ζ)) 0 := by
  obtain ⟨r₀, hr₀, hn⟩ := exists_isNormalDomain_ball (I := I) p
  have hdom := (isOpen_expDomain (I := I) (M := M) p).mem_nhds (zero_mem_expDomain p)
  have hP (ξ : TangentSpace I p) := ((contMDiffOn_riemannianExp (I := I) (M := M)
    p).contMDiffOn_totalSpaceMk_mfderiv_apply (m := 1) (by simp) (isOpen_expDomain p)
      ξ).contMDiffAt hdom
  exact contMDiffAt_hessian_pair (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
    isOpen_ball ((hn.contMDiffOn_dist_sq subset_rfl).of_le (by simp))
    (by simpa using hr₀) (hP ξ) (hP ζ)

/-- **The Hessian of the squared distance in normal coordinates.** Pulled back along `exp_p`, the
Hessian of `q ↦ d(p, q)²` differs from twice the exponential pullback metric by `O(‖v‖)` near the
origin, uniformly in the tangent vectors. -/
theorem exists_abs_hessian_dist_sq_riemannianExp_sub_le (p : M) :
    ∃ r > 0, ∃ C ≥ 0, ∀ v ∈ ball (0 : TangentSpace I p) r, ∀ ξ ζ : TangentSpace I p,
      |hessian I (fun x ↦ dist p x ^ 2) (riemannianExp I M p v)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ξ)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ζ) -
          2 * ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ξ,
            mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ζ⟫_ℝ| ≤
        C * ‖v‖ * ‖ξ‖ * ‖ζ‖ := by
  -- Cache the norms on the dual and on bilinear forms of `T_p M`: nested synthesis of the norm on
  -- bilinear forms otherwise exceeds the default instance-search limits.
  let _ : NormedAddCommGroup (TangentSpace I p →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (TangentSpace I p →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) := inferInstance
  set f : M → ℝ := fun x ↦ dist p x ^ 2
  set L : (v : TangentSpace I p) → TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    fun v ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  -- The defect `S v (ξ, ζ) = Hess f (L v ξ, L v ζ) - 2 ⟪L v ξ, L v ζ⟫`, as a bilinear form on the
  -- fixed space `T_p M`: the Hessian pairing `H` minus twice the exponential pullback metric.
  let H : TangentSpace I p → TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := fun v ↦
    (innerSL ℝ).bilinearComp
      ((CovariantDerivative.leviCivitaConnection I M (mgradient I f)
        (riemannianExp I M p v)).comp (L v)) (L v)
  let S := fun v ↦ H v - (2 : ℝ) • riemannianExpPullbackMetric I M p v
  -- `H` unfolds to the Hessian pairing: the Hessian is the pairing of `∇ grad f` with the metric.
  have hH (v ξ ζ : TangentSpace I p) :
      H v ξ ζ = hessian I f (riemannianExp I M p v) (L v ξ) (L v ζ) := by
    simp only [H, I.hessian_eq_inner_leviCivitaConnection_mgradient,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply]
  have hP (v ξ ζ : TangentSpace I p) : riemannianExpPullbackMetric I M p v ξ ζ = ⟪L v ξ, L v ζ⟫_ℝ :=
    riemannianExpPullbackMetric_apply p v ξ ζ
  have hS (v ξ ζ : TangentSpace I p) : S v ξ ζ =
      hessian I f (riemannianExp I M p v) (L v ξ) (L v ζ) - 2 * ⟪L v ξ, L v ζ⟫_ℝ := by
    simp only [S, sub_apply, smul_apply, hH, hP, smul_eq_mul]
  -- `S` is differentiable at the origin, where it vanishes since `Hess f_p = 2 g_p`.
  have hSd : DifferentiableAt ℝ S 0 := by
    have hHd : ContDiffAt ℝ 1 H 0 := contMDiffAt_iff_contDiffAt.mp <|
      contMDiffAt_clm_apply.mpr fun ξ ↦ contMDiffAt_clm_apply.mpr fun ζ ↦ by
        rw [funext fun v ↦ hH v ξ ζ]; exact contMDiffAt_hessian_dist_sq_riemannianExp p ξ ζ
    exact (hHd.differentiableAt (by simp)).sub
      ((contDiffAt_riemannianExpPullbackMetric p).differentiableAt (by simp) |>.const_smul (2 : ℝ))
  have hS0 : S 0 = 0 := by
    ext ξ ζ
    have hL0 (ξ : TangentSpace I p) : L 0 ξ = ξ := mfderiv_riemannianExp_apply_zero p ξ
    simp only [S, sub_apply, smul_apply, hH, hL0, riemannianExpPullbackMetric_zero]
    rw [riemannianExp_zero, innerSL_apply_apply]
    simp [f]
  obtain ⟨C, hC0, hC⟩ := hSd.isBigO_sub.exists_nonneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hC.bound
  refine ⟨r, hr, C, hC0, fun v hv ξ ζ ↦ ?_⟩
  have hSv := hball v hv
  rw [hS0, sub_zero, sub_zero] at hSv
  -- Restate the goal through `L`, whose domain is typed as `T_p M`, to match `hS`.
  change |hessian I f (riemannianExp I M p v) (L v ξ) (L v ζ) - 2 * ⟪L v ξ, L v ζ⟫_ℝ| ≤ _
  rw [← hS, ← Real.norm_eq_abs]
  calc ‖S v ξ ζ‖ ≤ ‖S v‖ * ‖ξ‖ * ‖ζ‖ := (S v).le_opNorm₂ ξ ζ
    _ ≤ C * ‖v‖ * ‖ξ‖ * ‖ζ‖ := by gcongr

/-- **The Hessian of the squared distance near the centre.** Near `p`, the Hessian of
`q ↦ d(p, q)²` is twice the Riemannian metric up to an error `O(d(p, q))`, uniformly in the
tangent vectors. -/
theorem exists_abs_hessian_dist_sq_sub_le (p : M) :
    ∃ r > 0, ∃ C ≥ 0, ∀ q, dist p q < r → ∀ v w : TangentSpace I q,
      |hessian I (fun x ↦ dist p x ^ 2) q v w - 2 * ⟪v, w⟫_ℝ| ≤
        C * dist p q * ‖v‖ * ‖w‖ := by
  obtain ⟨r₀, hr₀, hn, -, hlog⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p one_lt_two
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := exists_abs_hessian_dist_sq_riemannianExp_sub_le (I := I) p
  have hU : ball (0 : TangentSpace I p) (min r₀ r₁) ⊆ ball 0 r₀ :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, 4 * C, by positivity, fun q hq v' w' ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := hn.mem_image_riemannianExp_ball hU hq
  rw [hn.dist_riemannianExp_eq_of_mem_ball hU hv]
  -- `v'` and `w'` are the images under `d exp_p` of `ℓ v'` and `ℓ w'`, where `ℓ = d log_p` at most
  -- doubles norms.
  set ℓ := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (ball 0 r₀))
    (riemannianExp I M p v)
  have hexpℓ (y : TangentSpace I (riemannianExp I M p v)) :
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (ℓ y) = y :=
    DFunLike.congr_fun (hn.mfderiv_riemannianExp_comp_mfderiv_riemannianLog (hU hv)) y
  have hℓ (y) : ‖ℓ y‖ ≤ 2 * ‖y‖ := (hlog _ (mem_image_of_mem _ (hU hv)) y).2
  have h := hC v (ball_subset_ball (min_le_right _ _) hv) (ℓ v') (ℓ w')
  rw [hexpℓ, hexpℓ] at h
  calc _ ≤ C * ‖v‖ * ‖ℓ v'‖ * ‖ℓ w'‖ := h
    _ ≤ C * ‖v‖ * (2 * ‖v'‖) * (2 * ‖w'‖) := by gcongr <;> exact hℓ _
    _ = _ := by ring

/-- For `c < 2`, in a sufficiently small neighborhood of each point, the Hessian of squared distance
from any center in the neighborhood is at least `c` times the metric throughout the neighborhood.
The same normal radius works for all these centers. -/
theorem exists_isOpen_mem_mul_norm_sq_le_hessian_dist_sq (p₀ : M) {c : ℝ} (hc : c < 2) :
    ∃ R > 0, ∃ W : Set M, IsOpen W ∧ p₀ ∈ W ∧
      (∀ p ∈ W, IsNormalDomain I M p (Metric.ball 0 R) ∧ W ⊆ Metric.ball p R) ∧
      ∀ p ∈ W, ∀ q ∈ W, ∀ v : TangentSpace I q,
        c * ‖v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) q v v := by
  obtain ⟨R, hR, W, hWo, hp₀W, hnorm, hderiv⟩ :=
    exists_isOpen_mem_le_iteratedDeriv_two_riemannianLog_sq (I := I) p₀ hc
  have hball (p : M) (hp : p ∈ W) : W ⊆ Metric.ball p R := by
    rw [← Metric.eball_ofReal, ← (hnorm p hp).1.image_riemannianExp_ball subset_rfl]
    exact (hnorm p hp).2
  refine ⟨R, hR, W, hWo, hp₀W, fun p hp ↦ ⟨(hnorm p hp).1, hball p hp⟩,
    fun p hp q hq v ↦ ?_⟩
  have hn := (hnorm p hp).1
  have hqR := hball p hp hq
  have hf := (hn.contMDiffOn_dist_sq subset_rfl).contMDiffAt (Metric.isOpen_ball.mem_nhds hqR)
  have hexp : ContinuousAt (fun t : ℝ ↦ riemannianExp I M q (t • v)) 0 :=
    (contMDiffAt_riemannianExp_smul_zero q v).continuousAt
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, riemannianExp I M q (t • v) ∈ Metric.ball p R :=
    hexp.eventually_mem (by simpa using Metric.isOpen_ball.mem_nhds hqR)
  have heq : (fun t : ℝ ↦ dist p (riemannianExp I M q (t • v)) ^ 2) =ᶠ[𝓝 0]
      fun t ↦ ‖riemannianLog I M p (Metric.ball 0 R) (riemannianExp I M q (t • v))‖ ^ 2 :=
    hmem.mono fun _ ht ↦ congrArg (· ^ (2 : ℕ))
      (hn.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl ht)
  have hh := deriv_deriv_comp_riemannianExp (hf.of_le (by simp)) v
  rw [← hh]
  have h := hderiv p hp q hq v
  rw [← heq.iteratedDeriv_eq 2] at h
  simpa only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_zero_apply]
    using h

/-- A compact set of centers admits one positive normal radius on whose balls the Hessian of
squared distance from each center is at least `c` times the metric, for `c < 2`. -/
theorem _root_.IsCompact.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq
    {K : Set M} (hK : IsCompact K) {c : ℝ} (hc : c < 2) :
    ∃ r > 0, ∀ p ∈ K, IsNormalDomain I M p (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball p r, ∀ v : TangentSpace I q,
        c * ‖v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) q v v := by
  choose R hR W hWo hpW hdom hhess using fun p : M ↦
    exists_isOpen_mem_mul_norm_sq_le_hessian_dist_sq (I := I) p hc
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover W fun p _ ↦ (hWo p).mem_nhds (hpW p)
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, fun p hp ↦ False.elim (by simpa using hKt hp)⟩
  have hcover : K ⊆ ⋃ a : {a // a ∈ t}, W a := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hKt hp)
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hpa⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (fun a : {a // a ∈ t} ↦ hWo a) hcover
  set r := min δ (t.inf' ht R)
  have hr : 0 < r := lt_min hδ ((Finset.lt_inf'_iff ht).2 fun p _ ↦ hR p)
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨a, ha⟩ := hball p hp
  have hpW : p ∈ W a := ha (Metric.mem_ball_self hδ)
  have hrR : r ≤ R a := (min_le_right _ _).trans (Finset.inf'_le R a.property)
  exact ⟨(hdom a p hpW).1.ball (Metric.ball_subset_ball hrR) hr,
    fun q hq v ↦ hhess a p hpW q (ha (Metric.ball_subset_ball (min_le_left _ _) hq)) v⟩

/-- **Small geodesic balls.** For `c < 2`, every point `p` is the centre of a normal ball of some
radius `r > 0` on which the Hessian of the squared distance from `p` is at least `c` times the
metric: `c ‖v‖² ≤ Hess d(p, ·)²(v, v)` for every tangent vector `v` at every point at distance less
than `r` from `p`. For `c > 0` this Hessian is positive definite on the metric ball of
radius `r`. -/
theorem exists_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (p : M) {c : ℝ} (hc : c < 2) :
    ∃ r > 0, IsNormalDomain I M p (Metric.ball 0 r) ∧ ∀ q, dist p q < r → ∀ v : TangentSpace I q,
      c * ‖v‖ ^ 2 ≤ hessian I (fun x ↦ dist p x ^ 2) q v v := by
  have hK : IsCompact ({p} : Set M) := isCompact_singleton
  obtain ⟨r, hr, h⟩ := hK.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (I := I) hc
  obtain ⟨hn, hess⟩ := h p (Set.mem_singleton p)
  exact ⟨r, hr, hn, fun q hq ↦ hess q (Metric.mem_ball'.2 hq)⟩

/-- A compact set of centers admits one positive normal radius on whose balls the Laplacian of
squared distance from each center is at least `c`, for every `c < 2 dim M`. In Euclidean space this
Laplacian is `2 dim M`. -/
theorem _root_.IsCompact.exists_pos_isNormalDomain_ball_le_laplaceBeltrami_dist_sq
    {K : Set M} (hK : IsCompact K) {c : ℝ} (hc : c < 2 * finrank ℝ E) :
    ∃ r > 0, ∀ p ∈ K, IsNormalDomain I M p (Metric.ball 0 r) ∧
      ∀ q ∈ Metric.ball p r, c ≤ laplaceBeltrami I (fun y ↦ dist p y ^ 2) q := by
  obtain ⟨b, hb, hcb⟩ : ∃ b < 2, c ≤ b * finrank ℝ E := by
    rcases (finrank ℝ E).eq_zero_or_pos with h | h
    · exact ⟨0, two_pos, by simpa [h] using hc.le⟩
    · have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 h
      exact ⟨c / finrank ℝ E, (div_lt_iff₀ hn).2 hc, (div_mul_cancel₀ c hn.ne').ge⟩
  obtain ⟨r, hr, h⟩ :=
    hK.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (I := I) hb
  refine ⟨r, hr, fun p hp ↦ ⟨(h p hp).1, fun q hq ↦ ?_⟩⟩
  have e := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hdim : finrank ℝ (TangentSpace I q) = finrank ℝ E := rfl
  rw [laplaceBeltrami_eq_sum_hessian I _ q e]
  calc c ≤ ∑ i, b * ‖e i‖ ^ 2 := by simpa [e.norm_eq_one, hdim, mul_comm] using hcb
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (h p hp).2 q hq (e i)

/-- The Laplacian of a function `G (d(p, ·)²)` of the squared distance from the centre of a normal
ball: `Δ G(d²) = G'(d²) Δ d² + 4 d² G''(d²)`. -/
theorem IsNormalDomain.laplaceBeltrami_comp_dist_sq {q : M} {G : ℝ → ℝ}
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) (hq : q ∈ Metric.ball p r)
    (hG : ContDiffAt ℝ 2 G (dist p q ^ 2)) :
    laplaceBeltrami I (fun y ↦ G (dist p y ^ 2)) q =
      deriv G (dist p q ^ 2) * laplaceBeltrami I (fun y ↦ dist p y ^ 2) q +
        4 * dist p q ^ 2 * deriv (deriv G) (dist p q ^ 2) := by
  have hd : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ dist p y ^ 2) q :=
    ((h.contMDiffOn_dist_sq hU).contMDiffAt (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hΔ := laplaceBeltrami_comp_of_contMDiffAt (f := fun y ↦ dist p y ^ 2) hG hd
  rw [Function.comp_def, h.norm_mgradient_dist_sq hU hq] at hΔ
  rw [hΔ]
  ring

/-- A function `G (d(p, ·)²)` of the squared distance from the centre of a normal ball of radius
`r` is `C^n` on the whole manifold when `G` is `C^n` on `[0, ∞)` and vanishes on `[δ², ∞)` for
some `0 ≤ δ < r`. -/
theorem IsNormalDomain.contMDiff_comp_dist_sq {n : ℕ∞} {G : ℝ → ℝ} {δ : ℝ}
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) (hδ : 0 ≤ δ) (hδr : δ < r)
    (hG : ∀ t, 0 ≤ t → ContDiffAt ℝ n G t) (hG0 : ∀ t, δ ^ 2 ≤ t → G t = 0) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ G (dist p y ^ 2)) := by
  intro y
  rcases lt_or_ge (dist p y) r with hy | hy
  · have hd := (h.contMDiffOn_dist_sq hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hy))
    exact ContMDiffAt.comp (f := fun y ↦ dist p y ^ 2) y
      (hG _ (by positivity)).contMDiffAt (hd.of_le (WithTop.coe_le_coe.2 le_top))
  · have hopen : IsOpen {y | δ < dist p y} :=
      isOpen_lt continuous_const (continuous_const.dist continuous_id)
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (hδr.trans_le hy)] with z (hz : δ < dist p z)
    exact hG0 _ (pow_le_pow_left₀ hδ hz.le 2)

end TauCeti.Manifold
