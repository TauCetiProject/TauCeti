/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Collision
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Fiber.Volume
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Radial.FixedPoint
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Bound

/-!
# Injectivity radius from volume and exponential distortion

A collision of short tangent vectors creates a short exponential return. A lower volume
bound forces the radial lift of this return to have a finite local period. The lift preserves
the exponential projection; it therefore transports geodesics of the pullback metric. The
finite orbit energy argument gives a fixed point, contradicting the return construction.

The pointwise estimate takes a bound on the size of the finite orbit. The uniform estimate
chooses an orbit bound from the ratio of the tangent ball volume bound to the common lower
volume bound, and uses it to choose one positive injectivity radius for the whole set.
Both estimates assume a curvature norm bound `K` on the intrinsic ball of radius `R`. On the
tangent ball of radius `R`, the exponential differential is injective and its pullback metric
satisfies an upper quadratic bound. The volume bound is on the intrinsic ball of radius `r`,
where `r < R` and `r ≤ π / (2 * √K)` when `K > 0`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TopologicalSpace
  TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold TauCeti Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {p : M} {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞
  (TangentSpace I p) (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x)}

local notation "J" => 𝓘(ℝ, TangentSpace I p)
local notation "X" => WithMetric G

/-- The intrinsic metric used to measure the displacement of lifts in the copied tangent space. -/
noncomputable local instance : MetricSpace X := TauCeti.MetricSpace.ofRiemannianMetric J X

private theorem norm_ofWithMetric_eq_dist {ρ : ℝ}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ))
    {x : X} (hx : x ∈ ball (toWithMetric G 0) ρ) :
    ‖x.ofWithMetric‖ = dist (toWithMetric G 0) x := by
  have hx' := mem_ball_zero_iff.mp ((mem_withMetric_ball_iff hG x).mp hx)
  simpa only [toWithMetric_ofWithMetric] using (dist_toWithMetric_zero hG _ hx').symm

private theorem isGeodesicCurveOn_comp_exp_lift_iterate
    {ρ σ r δ : ℝ} (hrρ : r + δ < ρ) (hδ : 0 < δ) (hr : 0 < r)
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball (0 : TangentSpace I p) ρ))
    {d : TangentSpace I p → TangentSpace I p} {D : X → X} {i : ℕ}
    (hiter : ∀ x : X, D^[i] x = toWithMetric G (d^[i] x.ofWithMetric))
    (hmem : ∀ ⦃x : X⦄, x ∈ closedBall (toWithMetric G 0) (r + δ) →
      x.ofWithMetric ∈ ball (0 : TangentSpace I p) σ)
    (hbound : ∀ x ∈ closedBall (toWithMetric G 0) r,
      dist (toWithMetric G 0) (D^[i] x) ≤ dist (toWithMetric G 0) x + δ)
    (hc : ContinuousOn (d^[i]) (ball 0 σ))
    (hproj : EqOn (riemannianExp I M p ∘ d^[i]) (riemannianExp I M p) (ball 0 σ))
    {s : Set ℝ} {γ : ℝ → X} (hg : IsGeodesicCurveOn J γ s)
    (hγ : MapsTo γ s (ball (toWithMetric G 0) (r / 2))) :
    IsGeodesicCurveOn J (D^[i] ∘ γ) s := by
  let o := toWithMetric G 0
  let proj : X → M := riemannianExp I M p ∘ ofWithMetric
  let U : Opens X := ⟨ball o (r / 2), isOpen_ball⟩
  let V : Opens X := ⟨ball o ρ, isOpen_ball⟩
  have hπV : IsLocalRiemannianIsometry J I (proj ∘ (Subtype.val : V → X)) :=
    isLocalRiemannianIsometry_exp_withMetric fun x hx ↦
      hG ((mem_withMetric_ball_iff hG x).mp hx)
  have hπU : IsLocalRiemannianIsometry J I (proj ∘ (Subtype.val : U → X)) :=
    isLocalRiemannianIsometry_exp_withMetric (fun x hx ↦ hG ((mem_withMetric_ball_iff hG x).mp
      (ball_subset_ball (by linarith : r / 2 ≤ ρ) hx)))
  have hU (x : X) (hx : x ∈ U) : x.ofWithMetric ∈ ball (0 : TangentSpace I p) σ :=
    hmem (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx)
  have hc' : ContinuousOn (D^[i]) U := by
    simp only [show D^[i] = toWithMetric G ∘ d^[i] ∘ ofWithMetric from funext hiter]
    exact continuous_toWithMetric.comp_continuousOn
      (hc.comp continuous_ofWithMetric.continuousOn hU)
  have hm : MapsTo (D^[i]) U V := by
    intro x hx
    exact mem_ball'.mpr ((hbound x (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hx)).trans_lt
      (by linarith [mem_ball'.mp hx]))
  have hp : EqOn (proj ∘ D^[i]) proj U := by
    intro x hx
    simpa only [proj, comp_apply, hiter, ofWithMetric_toWithMetric] using
      hproj (hU x hx)
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I p)
  exact IsLocalRiemannianIsometry.isGeodesicCurveOn_comp_of_mapsTo U
    (hπU.of_comp_eqOn hπV hc' hm hp) hg hγ

private theorem exists_fixedPoint_of_periodic_exp_lift {ρ σ r δ K : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrρ : r + δ < ρ) (hrσ : r + δ < σ)
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball (0 : TangentSpace I p) ρ))
    (hK : ∀ x ∈ ball (0 : TangentSpace I p) ρ, G.riemannCurvatureNorm x ≤ K)
    (hmodel : 0 < K → r ≤ Real.pi / (2 * Real.sqrt K))
    {k : ℕ} (hk : 0 < k) (d : TangentSpace I p → TangentSpace I p)
    (hper : EqOn (d^[k]) id (ball 0 σ))
    (hcontrol : ∀ i < k, ContinuousOn (d^[i]) (ball 0 σ) ∧
      EqOn (riemannianExp I M p ∘ d^[i]) (riemannianExp I M p) (ball 0 σ) ∧
      ∀ x ∈ ball 0 σ, ‖d^[i] x‖ ≤ ‖x‖ + δ)
    (henergy : (k : ℝ) * δ ^ 2 < (r / 8) ^ 2) :
    ∃ x ∈ ball (0 : TangentSpace I p) (r / 8), d x = x := by
  let o := toWithMetric G 0
  let D : X → X := toWithMetric G ∘ d ∘ ofWithMetric
  have hρ : 0 < ρ := by linarith
  have hr' : r < ρ := by linarith
  have hmem {x : X} (hx : x ∈ closedBall o (r + δ)) :
      x.ofWithMetric ∈ ball (0 : TangentSpace I p) σ := by
    rw [mem_ball_zero_iff, norm_ofWithMetric_eq_dist hG (closedBall_subset_ball hrρ hx)]
    exact (mem_closedBall'.mp hx).trans_lt hrσ
  have hsemiconj : Semiconj (toWithMetric G) d D := fun y ↦ by simp [D]
  have hiter (i : ℕ) (x : X) : D^[i] x = toWithMetric G (d^[i] x.ofWithMetric) := by
    simpa only [toWithMetric_ofWithMetric] using (hsemiconj.iterate_right i x.ofWithMetric).symm
  have hnormal := isNormalDomain_exp_withMetric_ball hρ hG
  have hK' (x : X) (hx : x ∈ ball o r) : (leviCivitaConnection J X).riemannCurvatureNorm x ≤ K := by
    rw [← toWithMetric_ofWithMetric G x, riemannCurvatureNorm_toWithMetric]
    exact hK x.ofWithMetric ((mem_withMetric_ball_iff hG x).mp (ball_subset_ball hr'.le hx))
  have hper' : EqOn (D^[k]) id (closedBall o r) := by
    intro x hx
    rw [hiter, hper (hmem (closedBall_subset_closedBall (by linarith) hx))]
    exact toWithMetric_ofWithMetric G x
  have hcont : ContinuousOn D (closedBall o (r + δ)) := by
    have hd : ContinuousOn d (ball 0 σ) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h | rfl
      · simpa only [iterate_one] using (hcontrol 1 h).1
      · rw [iterate_one] at hper
        exact continuousOn_id.congr hper
    exact continuous_toWithMetric.comp_continuousOn
      (hd.comp continuous_ofWithMetric.continuousOn (fun _ ↦ hmem))
  have hbound i (hi : i < k) x (hx : x ∈ closedBall o r) :
      dist o (D^[i] x) ≤ dist o x + δ := by
    have hxρ := closedBall_subset_ball hr' hx
    have hd := (hcontrol i hi).2.2 x.ofWithMetric
      (hmem (closedBall_subset_closedBall (by linarith) hx))
    rw [norm_ofWithMetric_eq_dist hG hxρ] at hd
    have hdρ : ‖d^[i] x.ofWithMetric‖ < ρ := hd.trans_lt (by linarith [mem_closedBall'.mp hx])
    rw [hiter, dist_toWithMetric_zero hG _ hdρ]
    exact hd
  have hgeo (i : ℕ) (hi : i < k) {a b : ℝ} {γ : ℝ → X}
      (hg : IsGeodesicCurveOn J γ (Icc a b)) (hγ : MapsTo γ (Icc a b) (ball o (r / 2))) :=
    isGeodesicCurveOn_comp_exp_lift_iterate hrρ hδ hr hG (hiter i)
      (fun _ hx ↦ hmem hx) (hbound i hi) (hcontrol i hi).1 (hcontrol i hi).2.1 hg hγ
  obtain ⟨x, hx, hfx⟩ := hnormal.exists_fixedPoint_of_period_of_dist_iterate_le hr
    (ball_subset_ball hr'.le) (hnormal.isCompact_closedBall (closedBall_subset_ball hr'))
    (fun q hq _ v hv ↦ (leviCivitaConnection J X).sectionalCurvature_le_of_riemannCurvatureNorm_le
      (isMetricCompatible_leviCivitaConnection J) (hK' q hq) v _ hv)
    hmodel hk D hper' hcont hbound henergy hgeo
  have hxr : x ∈ ball o ρ := ball_subset_ball (by linarith : r / 8 ≤ ρ) hx
  exact ⟨x.ofWithMetric,
    mem_ball_zero_iff.mpr ((norm_ofWithMetric_eq_dist hG hxr).trans_lt (mem_ball'.mp hx)),
    by simpa only [D, comp_apply, ofWithMetric_toWithMetric] using congrArg ofWithMetric hfx⟩

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem curvature_bound_of_agreement {p : M} {ρ R K : ℝ} (hρR : ρ < R)
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x)}
    (hGcurv : ∀ x ∈ ball 0 ρ, G.riemannCurvatureNorm x =
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p x))
    (hcurv : ∀ x ∈ eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K)
    (x : TangentSpace I p) (hx : x ∈ ball 0 ρ) : G.riemannCurvatureNorm x ≤ K := by
  rw [hGcurv x hx]
  apply hcurv _ (mem_eball'.mpr ?_)
  exact (edist_riemannianExp_le p x).trans_lt (by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x) |>.2
      ((mem_ball_zero_iff.mp hx).trans hρR))

private theorem injOn_closedBall_riemannianExp_of_riemannianVolume_eball_gt {p : M}
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {r R s b K : ℝ} {N : ℕ} (hr : 0 < r) (hsR : s < R)
    (hmargin : r + 2 * ((N : ℝ) * (2 * s)) < R)
    (henergy : (N : ℝ) * ((N : ℝ) * (2 * s)) ^ 2 < (r / 8) ^ 2)
    (hmodel : 0 < K → r ≤ Real.pi / (2 * Real.sqrt K))
    (hcurv : ∀ x ∈ eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K)
    (hinj : ∀ x ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x))
    (hC : ∀ x ∈ ball (0 : TangentSpace I p) R, ∀ v : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v‖ ≤ Real.sqrt b * ‖v‖)
    (hvol : ENNReal.ofReal (Real.sqrt b ^ Module.finrank ℝ E) *
        volume (ball (0 : TangentSpace I p) R) <
      ((N + 1 : ℕ) : ℝ≥0∞) * riemannianVolume I M (eball p (ENNReal.ofReal r))) :
    InjOn (riemannianExp I M p) (closedBall 0 s) := by
  let exp := riemannianExp I M p
  by_contra hfail
  obtain ⟨u, -, hu₀, hu, hup⟩ :=
    exists_mem_expDomain_and_ne_zero_and_norm_le_and_riemannianExp_eq_of_not_injOn_riemannianExp
      (fun _ hx ↦ hinj _ (closedBall_subset_ball hsR hx)) hfail
  let δ := (N : ℝ) * ‖u‖
  have hδle : δ ≤ (N : ℝ) * (2 * s) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδmargin : r + 2 * δ < R := by linarith
  obtain ⟨d, -, hfree, hcontrol, k, hk, hkN, hper⟩ :=
    exists_radial_lift_riemannianExp_period_of_riemannianVolume_eball_gt
      hup hu₀ (by linarith) hinj hC hvol
  have hN : 0 < N := hk.trans_le hkN
  have hδ : 0 < δ := mul_pos (Nat.cast_pos.mpr hN) (norm_pos_iff.mpr hu₀)
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hδmargin
  obtain ⟨G, hG, hGcurv⟩ :=
    exists_riemannianExpPullbackMetric_extension_of_injective_mfderiv p hρR hinj
  have hcontrol' (i : ℕ) (hi : i < k) :
      ContinuousOn (d^[i]) (ball 0 (R - δ)) ∧
      EqOn (exp ∘ d^[i]) exp (ball 0 (R - δ)) ∧
      ∀ x ∈ ball 0 (R - δ), ‖d^[i] x‖ ≤ ‖x‖ + δ := by
    have hiN := hi.le.trans hkN
    obtain ⟨hc, he, hn⟩ := hcontrol i hiN
    refine ⟨hc, he, fun x hx ↦ (hn x hx).trans ?_⟩
    rw [add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hiN) (norm_nonneg u)) _
  have henergy' : (k : ℝ) * δ ^ 2 < (r / 8) ^ 2 :=
    (mul_le_mul (Nat.cast_le.mpr hkN) ((sq_le_sq₀ hδ.le (hδ.le.trans hδle)).mpr hδle)
      (sq_nonneg _) (Nat.cast_nonneg _)).trans_lt henergy
  obtain ⟨x, hx, hfx⟩ :=
    exists_fixedPoint_of_periodic_exp_lift hr hδ (by linarith) (by linarith) hG
      (curvature_bound_of_agreement hρR hGcurv hcurv) hmodel hk d hper hcontrol' henergy'
  have huδ : ‖u‖ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ (N : ℝ) by exact_mod_cast hN) (norm_nonneg u)
  have hδr := displacement_lt_of_orbit_energy hk hr henergy'
  exact hfree x (ball_subset_ball (by linarith) hx) hfx

omit [I.Boundaryless] [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] in
private theorem norm_mfderiv_riemannianExp_le_of_pullback_bound {p : M} {b : ℝ}
    (x v : TangentSpace I p)
    (hbound : riemannianExpPullbackMetric I M p x v v ≤ b * ‖v‖ ^ 2) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v‖ ≤ Real.sqrt b * ‖v‖ := by
  have h : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v‖ ^ 2 ≤ b * ‖v‖ ^ 2 := by
    simpa only [riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq] using hbound
  exact (Real.le_sqrt_of_sq_le h).trans_eq (by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

/-- The injectivity radius at `p` is at least `s` under the curvature norm bound `K` on the
intrinsic ball of radius `R`, injectivity of the exponential differential and an upper quadratic
pullback bound on the tangent ball of radius `R`. Assume `r + 2 * (N * (2 * s)) < R`, and
`r ≤ π / (2 * √K)` when `K > 0`. The volume of the ball of
radius `r`, multiplied by `N + 1`, must exceed the tangent ball volume scaled by `√b` to the
power of the dimension. The orbit energy bound `N * (N * (2 * s))² < (r / 8)²` ensures
that a short periodic lift has a fixed point. -/
public theorem ofReal_le_injectivityRadiusAt_of_riemannianVolume_eball_gt {p : M}
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {r R s b K : ℝ} {N : ℕ} (hs : 0 < s)
    (hmargin : r + 2 * ((N : ℝ) * (2 * s)) < R)
    (henergy : (N : ℝ) * ((N : ℝ) * (2 * s)) ^ 2 < (r / 8) ^ 2)
    (hmodel : 0 < K → r ≤ Real.pi / (2 * Real.sqrt K))
    (hcurv : ∀ x ∈ eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K)
    (hinj : ∀ x ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x))
    (hbound : ∀ x ∈ ball (0 : TangentSpace I p) R, ∀ v : TangentSpace I p,
      riemannianExpPullbackMetric I M p x v v ≤ b * ‖v‖ ^ 2)
    (hvol : ENNReal.ofReal (Real.sqrt b ^ Module.finrank ℝ E) *
        volume (ball (0 : TangentSpace I p) R) <
      ((N + 1 : ℕ) : ℝ≥0∞) * riemannianVolume I M (eball p (ENNReal.ofReal r))) :
    ENNReal.ofReal s ≤ injectivityRadiusAt I M p := by
  have hr : 0 < r := by
    by_contra! h
    simp [ENNReal.ofReal_of_nonpos h] at hvol
  have hC x hx v := norm_mfderiv_riemannianExp_le_of_pullback_bound x v (hbound x hx v)
  have hsR : s < R := by
    by_cases hN : N = 0
    · subst N
      have hrR : r < R := by simpa using hmargin
      let y : Fin 1 → TangentSpace I p := fun _ ↦ 0
      have h := mul_riemannianVolume_eball_le_of_injective_riemannianExp_fiber
        (y := y) (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ riemannianExp_zero p)
        (fun _ ↦ by simpa [y] using hrR) hinj hC
      exact (hvol.not_ge h).elim
    · have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hle := le_mul_of_one_le_left (show 0 ≤ 2 * s by positivity) hN'
      linarith
  have hdom := ball_subset_expDomain_of_injective_mfderiv_riemannianExp hinj
  have hclosed := injOn_closedBall_riemannianExp_of_riemannianVolume_eball_gt
    hr hsR hmargin henergy hmodel hcurv hinj hC hvol
  apply IsNormalDomain.ofReal_le_injectivityRadiusAt (I := I) (p := p)
  have hsub : ball (0 : TangentSpace I p) s ⊆ ball 0 R := ball_subset_ball hsR.le
  refine ⟨isOpen_ball, mem_ball_self hs, (convex_ball 0 s).starConvex (mem_ball_self hs),
    hsub.trans hdom, hclosed.mono ball_subset_closedBall,
    fun v ↦ isLocalDiffeomorphOn_riemannianExp_ball hinj ⟨v, hsub v.property⟩⟩

private theorem exists_radius_for_period_bound {r R : ℝ} (hr : 0 < r) (hrR : r < R) (N : ℕ) :
    ∃ s : ℝ, 0 < s ∧ r + 2 * ((N : ℝ) * (2 * s)) < R ∧
      (N : ℝ) * ((N : ℝ) * (2 * s)) ^ 2 < (r / 8) ^ 2 := by
  let q := (N : ℝ) + 1
  let m := min r (R - r)
  let s := m / (32 * q ^ 2)
  let δ := (N : ℝ) * (2 * s)
  have hm : 0 < m := lt_min hr (sub_pos.mpr hrR)
  have hq : 1 ≤ q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hqN : (N : ℝ) ≤ q := le_add_of_nonneg_right zero_le_one
  have hs : 0 < s := by dsimp [s, q]; positivity
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hqδ : q * δ ≤ m / 16 := by
    calc
      q * δ ≤ q * (q * (2 * s)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hqN (by positivity)) (zero_le_one.trans hq)
      _ = m / 16 := by dsimp [s]; field_simp; ring
  have hδm : δ ≤ m / 16 := (le_mul_of_one_le_left hδ₀ hq).trans hqδ
  have hmle : m ≤ r := min_le_left _ _
  have hδ : δ ≤ r / 16 := by linarith
  have hNδ : (N : ℝ) * δ ≤ r / 16 := by
    have h := (mul_le_mul_of_nonneg_right hqN hδ₀).trans hqδ
    linarith [h, hmle]
  refine ⟨s, hs, ?_, ?_⟩
  · -- The margin uses twice the maximum orbit displacement.
    change r + 2 * δ < R
    linarith [show m ≤ R - r from min_le_right _ _]
  · -- Read the energy inequality using the local name for the orbit displacement.
    change (N : ℝ) * δ ^ 2 < (r / 8) ^ 2
    calc
      (N : ℝ) * δ ^ 2 = ((N : ℝ) * δ) * δ := by ring
      _ ≤ (r / 16) * (r / 16) := mul_le_mul hNδ hδ hδ₀ (by positivity)
      _ < (r / 8) ^ 2 := by nlinarith [sq_pos_of_pos hr]

/-- A common positive lower bound for volumes of balls of radius `r` gives a positive lower
bound for the injectivity radius on `S` under a common curvature norm bound on the intrinsic
balls of radius `R`, with injective exponential differentials and a common upper pullback bound
on the tangent balls of radius `R`. Assume `r < R` and `r ≤ π / (2 * √K)` when `K > 0`. -/
public theorem exists_pos_le_injectivityRadiusAt_of_riemannianVolume_eball_ge
    {S : Set M} {r R b K v : ℝ} (hr : 0 < r) (hrR : r < R) (hv : 0 < v)
    (hmodel : 0 < K → r ≤ Real.pi / (2 * Real.sqrt K))
    (hcurv : ∀ p ∈ S, ∀ x ∈ eball p (ENNReal.ofReal R),
      (leviCivitaConnection I M).riemannCurvatureNorm x ≤ K)
    (hinj : ∀ p ∈ S, ∀ x ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x))
    (hbound : ∀ p ∈ S, ∀ x ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      riemannianExpPullbackMetric I M p x w w ≤ b * ‖w‖ ^ 2)
    (hvol : ∀ p ∈ S, ENNReal.ofReal v ≤ riemannianVolume I M (eball p (ENNReal.ofReal r))) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ S, ENNReal.ofReal s ≤ injectivityRadiusAt I M p := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let C := ENNReal.ofReal (Real.sqrt b ^ Module.finrank ℝ E) * volume (ball (0 : F) R)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  obtain ⟨N, hN⟩ := exists_nat_gt (C.toReal / v)
  have hnum : C.toReal < ((N + 1 : ℕ) : ℝ) * v := by
    have hN' := (div_lt_iff₀ hv).mp hN
    push_cast
    linarith
  have hmul : C < ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal v := by
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hnum
  obtain ⟨s, hs, hmargin, henergy⟩ := exists_radius_for_period_bound hr hrR N
  refine ⟨s, hs, fun p hp ↦ ?_⟩
  let : MeasurableSpace (TangentSpace I p) := borel _
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  apply ofReal_le_injectivityRadiusAt_of_riemannianVolume_eball_gt hs hmargin
    henergy hmodel (hcurv p hp) (hinj p hp) (hbound p hp)
  rw [TauCeti.volume_ball_eq_of_finrank_eq
    ((TauCeti.finrank_tangentSpace (I := I) p).trans finrank_euclideanSpace_fin.symm)
    (0 : TangentSpace I p) (0 : F) R]
  exact hmul.trans_le (mul_le_mul_right (hvol p hp) _)

end TauCeti.Manifold
