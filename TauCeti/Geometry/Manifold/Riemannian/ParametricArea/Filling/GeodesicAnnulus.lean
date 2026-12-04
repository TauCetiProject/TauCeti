/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Annulus
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge.Derivative
import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz

/-!
# Geodesic annuli between sphere maps

Join nearby values of two sphere maps by the short normal geodesic. On the
annulus from radius `1 / 2` to radius `1`, the interpolation time is affine
in the radius. The two boundary traces preserve the original parameters.

For `C¹` boundary maps the collar is `C¹`, and the norm of its radial derivative is
twice the distance between the corresponding boundary values.
`ContinuousMap.exists_lipschitzOnWith_geodesicAnnulus` gives a Lipschitz bound in dimension
at least two. For collars in dimension `n + 1` with boundary gap at most `d` and Lipschitz
constant `L`, `ContinuousMap.parametricAreaOn_geodesicAnnulus_le` bounds the area by `2 * d * L ^ n`
times the annulus volume. `ContinuousMap.fillingArea_le_add_parametricAreaOn_geodesicAnnulus`
uses this collar to compare the filling areas.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 19.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace ContinuousMap

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Evaluation

variable [Nontrivial F]

variable (I) in
/-- At a nonzero point `x` of unit direction `p = x / ‖x‖`, interpolate from `u p` to `v p`
at time `2 * ‖x‖ - 1`, using the exponential at `u p` and its logarithm on the ball of radius
`r`. This gives the geodesic collar on `1/2 ≤ ‖x‖ ≤ 1`. Outside it the formula extends the map,
with the value at zero taken from `u` at a chosen unit direction. -/
def geodesicAnnulus (r : ℝ) (u v : C(sphere (0 : F) 1, M)) (x : F) : M :=
  open Classical in
  let e : sphere (0 : F) 1 := Classical.choice
    ((NormedSpace.sphere_nonempty (x := (0 : F))).mpr zero_le_one).coe_sort
  if x = 0 then u e else
    let p := sphereDirection e x
    riemannianExp I M (u p) ((2 * ‖x‖ - 1) • riemannianLog I M (u p) (ball 0 r) (v p))

/-- Evaluation at a nonzero point uses its normalized direction and its radius. -/
theorem geodesicAnnulus_apply_ne_zero (r : ℝ) (u v : C(sphere (0 : F) 1, M))
    (e : sphere (0 : F) 1) {x : F} (hx : x ≠ 0) :
    geodesicAnnulus I r u v x =
      riemannianExp I M (u (sphereDirection e x))
        ((2 * ‖x‖ - 1) •
          riemannianLog I M (u (sphereDirection e x)) (ball 0 r) (v (sphereDirection e x))) := by
  have hdir (e' : sphere (0 : F) 1) : sphereDirection e' x = sphereDirection e x :=
    Subtype.ext ((coe_sphereDirection_of_ne_zero e' hx).trans
      (coe_sphereDirection_of_ne_zero e hx).symm)
  simp only [geodesicAnnulus, ite_eq_right hx]
  exact congrArg (fun p : sphere (0 : F) 1 ↦ riemannianExp I M (u p)
    ((2 * ‖x‖ - 1) • riemannianLog I M (u p) (ball 0 r) (v p))) (hdir _)

variable [I.Boundaryless]

/-- The inner trace of the geodesic annulus is the first sphere map. -/
theorem geodesicAnnulus_half_smul (r : ℝ) (u v : C(sphere (0 : F) 1, M))
    (p : sphere (0 : F) 1) : geodesicAnnulus I r u v ((1 / 2 : ℝ) • (p : F)) = u p := by
  have hnorm : ‖(1 / 2 : ℝ) • (p : F)‖ = 1 / 2 := by
    exact norm_smul_of_mem_sphere (by norm_num) p
  have hnz : (1 / 2 : ℝ) • (p : F) ≠ 0 := smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere p)
  rw [geodesicAnnulus_apply_ne_zero _ _ _ p hnz, sphereDirection_smul_of_pos p (by norm_num)]
  have htime : 2 * ‖(1 / 2 : ℝ) • (p : F)‖ - 1 = 0 := by rw [hnorm]; norm_num
  rw [htime, zero_smul, riemannianExp_zero]

variable [IsRiemannianManifold I M]

/-- The outer trace of the geodesic annulus is the second sphere map when the values lie in
the prescribed normal balls. -/
theorem geodesicAnnulus_coe_sphere {r : ℝ} (u v : C(sphere (0 : F) 1, M))
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r) (p : sphere (0 : F) 1) :
    geodesicAnnulus I r u v p = v p := by
  have hp := mem_sphere_zero_iff_norm.mp p.property
  have hnz : (p : F) ≠ 0 := ne_zero_of_mem_unit_sphere p
  rw [geodesicAnnulus_apply_ne_zero _ _ _ p hnz, sphereDirection_coe, hp,
    show 2 * (1 : ℝ) - 1 = 1 by norm_num, one_smul]
  exact riemannianExp_riemannianLog
    ((hnormal (u p)).mem_image_riemannianExp_ball_of_edist_lt subset_rfl (hclose p))

end Evaluation

variable [I.Boundaryless] [IsRiemannianManifold I M]

section Radial

omit [InnerProductSpace ℝ F] in
private theorem norm_pos_of_norm_mem_Icc_half_one {x : F} (hx : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1) :
    0 < ‖x‖ :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1

omit [InnerProductSpace ℝ F] in
private theorem two_mul_norm_sub_one_mem_Icc {x : F} (hx : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1) :
    2 * ‖x‖ - 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] [Nontrivial F]

/-- The radial geodesic annulus is `C¹` at every point of the closed annulus when the inputs
are `C¹` and each pair of values lies in its normal ball. -/
theorem contMDiffAt_geodesicAnnulus
    {r : ℝ} {u v : C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {x : F} (hx : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, F) I 1 (geodesicAnnulus I r u v) x := by
  let U := puncturedSpace F
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (norm_pos_of_norm_mem_Icc_half_one hx)
  let xU : U := ⟨x, mem_puncturedSpace.mpr hx₀⟩
  let dir : C^1⟮𝓘(ℝ, F), U; 𝓡 n, sphere (0 : F) 1⟯ := normalizeSphereMap
  have hdir : ContMDiff 𝓘(ℝ, F) (𝓡 n) 1 dir := dir.contMDiff
  let time (z : U) : ℝ := 2 * ‖(z : F)‖ - 1
  have htime : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 1 time xU := by
    have hn : ContDiffAt ℝ 1 (fun z : F ↦ 2 * ‖z‖ - 1) x :=
      (contDiffAt_const.mul (contDiffAt_norm ℝ hx₀)).sub contDiffAt_const
    exact hn.contMDiffAt.comp xU contMDiff_subtypeVal.contMDiffAt
  have ht : time xU ∈ Icc (0 : ℝ) 1 := two_mul_norm_sub_one_mem_Icc hx
  have hd := hnormal (u (dir xU))
  have hp := hd.mem_image_riemannianExp_ball_of_edist_lt subset_rfl (hclose (dir xU))
  have hgeo := contMDiffAt_riemannianExp_smul_riemannianLog isOpen_univ
    (fun q _ ↦ hnormal q) (mem_univ (u (dir xU))) hp
    (hd.subset_expDomain (hd.smul_mem (riemannianLog_mem hp) ht.1 ht.2))
  apply (contMDiffAt_subtype_iff (x := xU)).1
  have hpair := (hu.comp hdir).contMDiffAt.prodMk ((hv.comp hdir).contMDiffAt (x := xU))
  exact ((hgeo.of_le (by simp)).comp xU (hpair.prodMk htime)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by
      have hz : z.val ≠ 0 := mem_puncturedSpace.mp z.property
      have heq : sphereDirection (dir z) (z : F) = dir z :=
        Subtype.ext ((coe_sphereDirection_of_ne_zero (dir z) hz).trans
          (coe_normalizeSphereMap_apply (m := 1) (n := n) z).symm)
      dsimp only [Function.comp_apply, time]
      rw [geodesicAnnulus_apply_ne_zero (I := I) r u v (dir z) hz, heq])

/-- The norm of the radial derivative is twice the distance between the boundary values
in that radial direction. -/
theorem norm_mfderiv_geodesicAnnulus_radial
    {r : ℝ} {u v : C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    (e : sphere (0 : F) 1) {x : F} (hx : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1) :
    ‖mfderiv 𝓘(ℝ, F) I (geodesicAnnulus I r u v) x (sphereDirection e x : F)‖ =
      2 * (edist (u (sphereDirection e x)) (v (sphereDirection e x))).toReal := by
  have hxpos := norm_pos_of_norm_mem_Icc_half_one hx
  let p := sphereDirection e x
  let h := geodesicAnnulus I r u v
  let γ (t : ℝ) := riemannianExp I M (u p) (t • riemannianLog I M (u p) (ball 0 r) (v p))
  let time (s : ℝ) := 2 * s - 1
  let ray (s : ℝ) : F := s • (p : F)
  have ht : time ‖x‖ ∈ Icc (0 : ℝ) 1 := two_mul_norm_sub_one_mem_Icc hx
  have hray : ray ‖x‖ = x := norm_smul_sphereDirection e x
  -- On the positive ray the unit direction is constant, and the geodesic time is affine.
  have hnear : h ∘ ray =ᶠ[𝓝 ‖x‖] γ ∘ time := by
    filter_upwards [Ioi_mem_nhds hxpos] with s hs
    have hs' : (ray s : F) ≠ 0 := smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere p)
    have hnorm : ‖ray s‖ = s := norm_smul_of_mem_sphere hs.le p
    have hdir : sphereDirection e (ray s) = p := sphereDirection_smul_of_pos e hs p
    dsimp only [Function.comp_apply, h, γ, time]
    rw [geodesicAnnulus_apply_ne_zero (I := I) r u v e hs', hnorm, hdir]
  -- Apply the chain rule along the ray and along the reparametrized short geodesic.
  have hmd : MDifferentiableAt 𝓘(ℝ, F) I h (ray ‖x‖) := by
    rw [hray]
    exact (contMDiffAt_geodesicAnnulus hu hv hnormal hclose hx).mdifferentiableAt one_ne_zero
  have hvel := hmd.curveVelocity_comp_mfderiv (g := ray) (by
    simpa only [ray, id_eq, one_smul] using (hasDerivAt_id ‖x‖).smul_const (p : F))
  have hball := (hnormal (u p)).mem_image_riemannianExp_ball_of_edist_lt subset_rfl (hclose p)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ (time ‖x‖) :=
    (hnormal (u p)).mdifferentiableAt_riemannianExp_smul_riemannianLog hball ht
  have htime : HasDerivAt time 2 ‖x‖ := by
    simpa only [time, id_eq, mul_one] using ((hasDerivAt_id ‖x‖).const_mul 2).sub_const 1
  have hnorm := hnear.norm_curveVelocity_eq (I := I)
  rw [curveVelocity_comp htime hγ, norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm
  -- The short geodesic has constant speed equal to the endpoint distance.
  have hdist := (hnormal (u p)).norm_curveVelocity_riemannianExp_smul_riemannianLog (hclose p) ht
  have hrad : ‖mfderiv 𝓘(ℝ, F) I h (ray ‖x‖) (p : F)‖ =
      2 * (edist (u p) (v p)).toReal := by
    rw [← hvel, hnorm]
    exact congrArg (2 * ·) hdist
  rwa [hray] at hrad

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable [FiniteDimensional ℝ F]

/-- A geodesic collar between nearby `C¹` sphere maps is Lipschitz on the closed annulus
`1/2 ≤ ‖x‖ ≤ 1` for the Riemannian distance when the ambient dimension is at least two. -/
theorem exists_lipschitzOnWith_geodesicAnnulus
    (hn : 1 ≤ n) {r : ℝ} {u v : C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r) :
    ∃ L : ℝ≥0, LipschitzOnWith L (geodesicAnnulus I r u v)
      (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) := by
  let A : Set F := closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}
  let g := geodesicAnnulus I r u v
  have hs : ContMDiffOnSubset I 1 (fun x : A ↦ g x) := by
    rw [contMDiffOnSubset_def]
    intro x
    have hx : ‖(x : F)‖ ∈ Icc (1 / 2 : ℝ) 1 := by
      exact ⟨x.property.2, mem_closedBall_zero_iff.mp x.property.1⟩
    have hg := contMDiffAt_geodesicAnnulus hu hv hnormal hclose hx
    obtain ⟨V, hV, hgV⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hg
    exact ⟨V, hV, g, hgV, fun _ _ ↦ rfl⟩
  have hdim : 1 < Module.rank ℝ F := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ F by
      rw [(Fact.out : Module.finrank ℝ F = n + 1)]
      omega)
  have hA : A = {x : F | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := closedBall_zero_inter_setOf_le_norm _ _
  obtain ⟨L, hL⟩ := hs.exists_lipschitzWith_of_isCompact_isPreconnected
    (by rw [hA]; simpa only [sub_zero] using isCompact_setOf_le_norm_sub_le (0 : F) (1 / 2) 1)
    (by rw [hA]; simpa only [sub_zero] using isPreconnected_setOf_le_norm_sub_le hdim 0 (1 / 2) 1)
  exact ⟨L, lipschitzOnWith_iff_restrict.mpr hL⟩

variable [MeasurableSpace F] [BorelSpace F]

variable [MeasurableSpace M] [BorelSpace M] in
/-- In dimension at least two, attaching the short geodesic annulus between nearby
`C¹` sphere maps bounds the increase in filling area by the area of that annulus. -/
theorem fillingArea_le_add_parametricAreaOn_geodesicAnnulus
    (hn : 1 ≤ n) {r : ℝ} {u v : C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r) :
    v.fillingArea I ≤ u.fillingArea I +
      parametricAreaOn I (geodesicAnnulus I r u v)
        (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_geodesicAnnulus hn hu hv hnormal hclose
  exact fillingArea_le_add_parametricAreaOn_annulus (by norm_num) (by norm_num) hL
    (geodesicAnnulus_half_smul r u v) (geodesicAnnulus_coe_sphere u v hnormal hclose)

/-- For a geodesic annulus in dimension `n + 1` with Lipschitz constant `L`, the area is
bounded by `2 * d * L ^ n` times the annulus volume if corresponding sphere values are at
distance at most `d`. -/
theorem parametricAreaOn_geodesicAnnulus_le
    {r : ℝ}
    {u v : C(sphere (0 : F) 1, M)} (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {d L : ℝ≥0} (hd : ∀ p, edist (u p) (v p) ≤ (d : ℝ≥0∞)) :
    LipschitzOnWith L (geodesicAnnulus I r u v)
      (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) →
    parametricAreaOn I (geodesicAnnulus I r u v) (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) ≤
      2 * (d : ℝ≥0∞) * (L : ℝ≥0∞) ^ n * volume (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) := by
  intro hL
  let b : OrthonormalBasis (Fin (n + 1)) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr Fact.out)
  let A : Set F := closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}
  let U : Set F := norm ⁻¹' Ioo (1 / 2 : ℝ) 1
  let g := geodesicAnnulus I r u v
  have hUA : U ⊆ A := fun _ hx ↦ ⟨mem_closedBall_zero_iff.mpr hx.2.le, hx.1.le⟩
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hae : A =ᵐ[volume] U := by
    have h := (volume : Measure F).addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt
      (0 : F) (1 / 2) 1
    simpa only [Filter.eventuallyEqSet_iff, A, U, closedBall_zero_inter_setOf_le_norm,
      mem_ofPred_eq, mem_preimage, mem_Ioo, sub_zero] using h
  have harea : parametricAreaOn I g A = parametricAreaOn I g U := by
    rw [parametricAreaOn_eq_lintegral b, parametricAreaOn_eq_lintegral b, setLIntegral_congr hae]
  have hbound : parametricAreaOn I g U ≤
      ((2 * d : ℝ≥0) : ℝ≥0∞) * (L : ℝ≥0∞) ^ n * volume U := by
    refine parametricAreaOn_le_mul_volume_of_directional_bound b g hU.measurableSet ?_
    intro x hx
    have hxa : ‖x‖ ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    let e : sphere (0 : F) 1 := Classical.choice
      ((NormedSpace.sphere_nonempty (x := (0 : F))).mpr zero_le_one).coe_sort
    refine ⟨sphereDirection e x, norm_eq_of_mem_sphere _, ?_, ?_⟩
    · dsimp only [g]
      rw [norm_mfderiv_geodesicAnnulus_radial hu hv hnormal hclose e hxa,
        NNReal.coe_mul, NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono ENNReal.coe_ne_top (hd (sphereDirection e x))) (by norm_num)
    · intro w hw
      have hn := hL.norm_mfderiv_apply_le (I := I) (Filter.mem_of_superset (hU.mem_nhds hx) hUA) w
      simpa only [g, hw, mul_one] using hn
  -- Use the local names for the map and closed annulus from the almost-everywhere area identity.
  change parametricAreaOn I g A ≤ _ * volume A
  rw [harea]
  simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat, measure_congr hae] using hbound

end Radial

end ContinuousMap
