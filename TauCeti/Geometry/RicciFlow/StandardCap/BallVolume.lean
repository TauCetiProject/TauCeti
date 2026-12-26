/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.BallVolume
public import TauCeti.Geometry.RicciFlow.StandardCap.CylindricalEnd
import TauCeti.Geometry.Manifold.Riemannian.Cone.RadiusDomain
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.Prod.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic
import TauCeti.Geometry.RicciFlow.StandardCap.Complete

/-!
# Intrinsic balls in the standard cap

The radial coordinate is 1-Lipschitz. An intrinsic ball within the radial margin
to the end cutoff has the volume of the corresponding round cylinder ball.
The compact core estimate and the product bound on the cylinder give a uniform
positive lower volume ratio for small balls. The same bound holds for balls
that lie within the open truncations of the cap.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 12.5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold MeasureTheory Metric Set TopologicalSpace TauCeti.WithMetric
open TauCeti.Manifold.Cone (radiusDomain riemannianVolume_radiusDomain_riemannianEDist_lt)
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.IsStandardCapProfile

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {R r : ℝ}

local notation "g" => hf.metric V

private theorem abs_sub_norm_lt_of_riemannianEDist_lt
    (x y : V) (hd : riemannianEDist 𝓘(ℝ, V) (toWithMetric g x) (toWithMetric g y) <
      ENNReal.ofReal r) : |‖x‖ - ‖y‖| < r := by
  have h := (hf.edist_norm_le_riemannianEDist x y).trans_lt hd
  rwa [edist_lt_ofReal, Real.dist_eq] at h

/-- An intrinsic ball at radial distance at least its radius from the end cutoff lies
entirely in the cap exterior. -/
private theorem mem_normExterior_of_riemannianEDist_lt {x y : V}
    (hx : R + r ≤ ‖x‖) (hd : riemannianEDist 𝓘(ℝ, V)
      (toWithMetric g x) (toWithMetric g y) < ENNReal.ofReal r) :
    y ∈ normExterior V R := by
  rw [mem_normExterior]
  have hy := (abs_lt.mp (hf.abs_sub_norm_lt_of_riemannianEDist_lt x y hd)).2
  linarith

section Cylinder

variable {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

local notation "cylinderModel" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "fullCylinder" => standardCapCylinderMetric (V := V) (n := n)
local notation "lineMetric" =>
  ContMDiffRiemannianMetric.ofLE (riemannianMetricVectorSpace ℝ) (m := ∞) le_top
local notation "axisMetric" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace lineMetric radiusDomain
local notation "roundMetric" =>
  sphereRoundMetricOfRadius (E := V) (n := n) (Real.sqrt 2) (Iff.mpr Real.sqrt_pos two_pos)

local notation "cylinder" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace
    (standardCapCylinderMetric (V := V) (n := n)) (radialCylinderEnd V R)
local notation "exterior" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace (hf.metric V) (normExterior V R)

/-- An intrinsic ball within the radial margin of the cylindrical end has the same
volume as the ball about the corresponding point of the isometric round cylinder end. -/
theorem riemannianVolume_riemannianEDist_lt_eq_cylindricalEnd (hfR : ∀ a > R, f a = Real.sqrt 2)
    (x : normExterior V R) (hx : R + r ≤ ‖(x : V)‖) :
    riemannianVolume 𝓘(ℝ, V) (WithMetric g)
        {y | riemannianEDist 𝓘(ℝ, V) y (toWithMetric g (x : V)) < ENNReal.ofReal r} =
      riemannianVolume (𝓘(ℝ).prod (𝓡 n)) (WithMetric cylinder)
        {y | riemannianEDist (𝓘(ℝ).prod (𝓡 n)) y
          ((hf.cylindricalEndIsometry (n := n) hfR).symm (toWithMetric exterior x)) <
            ENNReal.ofReal r} := by
  rw [← (hf.metric V).riemannianVolume_withMetric_riemannianEDist_lt_restrictOpenTangentSpace
    (normExterior V R) x (fun y hy ↦ hf.mem_normExterior_of_riemannianEDist_lt hx hy)]
  exact ((hf.cylindricalEndIsometry (n := n) hfR).symm.riemannianVolume_riemannianEDist_lt
    (toWithMetric exterior x) (ENNReal.ofReal r)).symm

private theorem riemannianVolume_cylindricalEnd_riemannianEDist_lt_eq
    (p : radialCylinderEnd V R) (hp : R + r ≤ (p.val.1 : ℝ)) :
    riemannianVolume cylinderModel (WithMetric cylinder)
        {q | riemannianEDist cylinderModel q (toWithMetric cylinder p) < ENNReal.ofReal r} =
      riemannianVolume cylinderModel (WithMetric fullCylinder)
        {q | riemannianEDist cylinderModel q (toWithMetric fullCylinder p.val) <
          ENNReal.ofReal r} :=
  let gC := fullCylinder
  gC.riemannianVolume_withMetric_riemannianEDist_lt_restrictOpenTangentSpace
    (radialCylinderEnd V R) p fun q hq ↦ by
      have h := (edist_fst_le_riemannianEDist_standardCapCylinderMetric
        (n := n) p.val q).trans_lt hq
      rw [edist_lt_ofReal, Real.dist_eq] at h
      exact (mem_radialCylinderEnd V q).mpr (by linarith [(abs_lt.mp h).2])

private theorem cylinder_ball_volume_lower_bound
    (p : radiusDomain × sphere (0 : V) 1) (hr : 0 < r) (ha : r / 2 ≤ (p.1 : ℝ))
    (C : ℝ≥0∞)
    (hS : C * ENNReal.ofReal (r / 2) ^ n ≤
      riemannianVolume (𝓡 n) (WithMetric roundMetric)
        {q | riemannianEDist (𝓡 n) q (toWithMetric roundMetric p.2) < ENNReal.ofReal (r / 2)}) :
    (C / 2 ^ n) * ENNReal.ofReal r ^ (n + 1) ≤
      riemannianVolume cylinderModel (WithMetric fullCylinder)
        {q | riemannianEDist cylinderModel q (toWithMetric fullCylinder p) < ENNReal.ofReal r} := by
  rw [standardCapCylinderMetric_def]
  let Φ := prodTangentSpaceIsometry axisMetric roundMetric
  let a := ENNReal.ofReal (r / 2)
  have hΦ := Φ.riemannianVolume_riemannianEDist_lt (toWithMetric _ p) (ENNReal.ofReal r)
  have hprod := le_riemannianVolume_riemannianEDist_lt_prod
    (I := 𝓘(ℝ)) (J := 𝓡 n) (toWithMetric axisMetric p.1, toWithMetric roundMetric p.2) a a
  have ha' : a + a = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [ha'] at hprod
  simp only [Φ, prodTangentSpaceIsometry_apply] at hΦ
  rw [hΦ, riemannianVolume_radiusDomain_riemannianEDist_lt _ ha] at hprod
  have htwo : 2 * (r / 2) = r := by ring
  rw [htwo] at hprod
  calc
    _ = ENNReal.ofReal r * (C * ENNReal.ofReal (r / 2) ^ n) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, pow_succ]
      simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
      ac_rfl
    _ ≤ ENNReal.ofReal r * riemannianVolume (𝓡 n) (WithMetric roundMetric)
        {q | riemannianEDist (𝓡 n) q (toWithMetric roundMetric p.2) < ENNReal.ofReal (r / 2)} :=
      mul_le_mul_right hS _
    _ ≤ _ := hprod

private def smallBallVolumeCoefficient (m : ℕ) : ℝ≥0∞ :=
  (↑(1 / 2 : NNReal) : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)

private theorem smallBallVolumeCoefficient_pos (m : ℕ) : 0 < smallBallVolumeCoefficient m := by
  have h := measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin m)) zero_lt_one
  dsimp only [smallBallVolumeCoefficient]
  positivity

private theorem round_ball_volume_lower_bound :
    ∃ C : ℝ≥0∞, 0 < C ∧ ∃ ρ > 0, ∀ (x : sphere (0 : V) 1) (s : ℝ), 0 < s → s ≤ ρ →
      C * ENNReal.ofReal s ^ n ≤ riemannianVolume (𝓡 n) (WithMetric roundMetric)
        {y | riemannianEDist (𝓡 n) y (toWithMetric roundMetric x) < ENNReal.ofReal s} := by
  let gS := roundMetric
  let m := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  obtain ⟨ρ, hρ, hball⟩ := gS.exists_pos_riemannianVolume_eball_lower_bound
    (c := 1 / 2) (by norm_num)
  refine ⟨smallBallVolumeCoefficient m, smallBallVolumeCoefficient_pos m, ρ, hρ,
    fun x s hs hsρ ↦ ?_⟩
  simpa only [smallBallVolumeCoefficient, m, gS, finrank_euclideanSpace_fin, Metric.eball,
    IsRiemannianManifold.out (I := 𝓡 n)] using hball (toWithMetric gS x) s hs hsρ

private theorem core_ball_volume_lower_bound (A : ℝ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ ∃ ρ > 0, ∀ (x : V) (s : ℝ), ‖x‖ ≤ A → 0 < s → s ≤ ρ →
      C * ENNReal.ofReal s ^ (n + 1) ≤
        riemannianVolume 𝓘(ℝ, V) (WithMetric g)
          {y | riemannianEDist 𝓘(ℝ, V) y (toWithMetric g x) < ENNReal.ofReal s} := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric 𝓘(ℝ, V) _
  let K := toWithMetric g '' closedBall (0 : V) A
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_toWithMetric
  let m := Module.finrank ℝ V
  obtain ⟨ρ, hρ, U, -, hKU, hball⟩ :=
    hK.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound
      (I := 𝓘(ℝ, V)) (c := 1 / 2) (by norm_num)
  refine ⟨smallBallVolumeCoefficient m, smallBallVolumeCoefficient_pos m, ρ, hρ,
    fun x s hx hs hsρ ↦ ?_⟩
  have hxU : toWithMetric g x ∈ U := hKU ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
  simpa only [smallBallVolumeCoefficient, m, Fact.out (p := Module.finrank ℝ V = n + 1),
    Metric.eball,
    IsRiemannianManifold.out (I := 𝓘(ℝ, V))] using hball (toWithMetric g x) hxU s hs hsρ

/-- On a complete standard cap, sufficiently small intrinsic balls have a positive uniform
lower Euclidean volume ratio. Both the radius threshold and the coefficient are common to
all centers, including those arbitrarily far out on the cylindrical end. -/
theorem exists_pos_le_riemannianVolume_riemannianEDist_lt :
    ∃ C : ℝ≥0∞, 0 < C ∧ ∃ ρ > 0, ∀ (x : V) (s : ℝ), 0 < s → s ≤ ρ →
      C * ENNReal.ofReal s ^ (n + 1) ≤
        riemannianVolume 𝓘(ℝ, V) (WithMetric g)
          {y | riemannianEDist 𝓘(ℝ, V) y (toWithMetric g x) < ENNReal.ofReal s} := by
  obtain ⟨R, hR⟩ := hf.exists_eq_sqrt_two
  have hcut (a : ℝ) (ha : R < a) := hR a ha.le
  have hR₀ := hf.nonneg_of_forall_gt_eq_sqrt_two hcut
  obtain ⟨C₀, hC₀, ρ₀, hρ₀, hcore⟩ :=
    hf.core_ball_volume_lower_bound (V := V) (n := n) (R + 1)
  obtain ⟨C₁, hC₁, ρ₁, hρ₁, hround⟩ := round_ball_volume_lower_bound (V := V) (n := n)
  let ρ := min 1 (min ρ₀ ρ₁)
  let C := min C₀ (C₁ / 2 ^ n)
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min hρ₀ hρ₁)
  have hC : 0 < C := lt_min hC₀ (ENNReal.div_pos hC₁.ne' (by finiteness))
  refine ⟨C, hC, ρ, hρ, fun x s hs hsρ ↦ ?_⟩
  have hs₁ : s ≤ 1 := hsρ.trans (min_le_left _ _)
  by_cases hx : ‖x‖ ≤ R + 1
  · exact (mul_le_mul_left (min_le_left _ _) _).trans
      (hcore x s hx hs (hsρ.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hxs : R + s < ‖x‖ := by linarith [lt_of_not_ge hx]
  let x' : normExterior V R :=
    ⟨x, (mem_normExterior V x).mpr (by linarith)⟩
  let gE := (hf.metric V).restrictOpenTangentSpace (normExterior V R)
  let gC := (standardCapCylinderMetric (V := V) (n := n)).restrictOpenTangentSpace
    (radialCylinderEnd V R)
  let q := (hf.cylindricalEndIsometry (n := n) hcut).symm (toWithMetric gE x')
  have hq : (q.ofWithMetric.val.1 : ℝ) = ‖x‖ :=
    hf.coe_cylindricalEndIsometry_symm_apply_fst hcut x'
  rw [hf.riemannianVolume_riemannianEDist_lt_eq_cylindricalEnd (n := n) hcut x' hxs.le]
  -- Use the same named cylindrical center and restriction in the two volume identities.
  change _ ≤ riemannianVolume cylinderModel (WithMetric gC)
    {y | riemannianEDist cylinderModel y q < ENNReal.ofReal s}
  have hball := riemannianVolume_cylindricalEnd_riemannianEDist_lt_eq
    (n := n) (r := s) q.ofWithMetric
    (by simpa only [hq] using hxs.le)
  rw [toWithMetric_ofWithMetric] at hball
  rw [hball]
  have hsρ₁ : s ≤ ρ₁ := hsρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact (mul_le_mul_left (min_le_right _ _) _).trans
    (cylinder_ball_volume_lower_bound (n := n) q.ofWithMetric.val hs (by linarith) C₁
      (hround q.ofWithMetric.val.2 (s / 2) (by positivity) (by linarith)))

end Cylinder

/-- An intrinsic ball within the radial margin of a truncation has the same volume
in the open truncation of the cap and in the whole cap. -/
theorem riemannianVolume_restrictOpenTangentSpace_riemannianEDist_lt_eq
    (x : (⟨ball (0 : V) R, isOpen_ball⟩ : Opens V))
    (hx : ‖(x : V)‖ + r ≤ R) :
    riemannianVolume 𝓘(ℝ, V)
        (WithMetric ((hf.metric V).restrictOpenTangentSpace ⟨ball (0 : V) R, isOpen_ball⟩))
        {y | riemannianEDist 𝓘(ℝ, V) y
          (toWithMetric ((hf.metric V).restrictOpenTangentSpace ⟨ball (0 : V) R, isOpen_ball⟩) x) <
            ENNReal.ofReal r} =
      riemannianVolume 𝓘(ℝ, V) (WithMetric g)
        {y | riemannianEDist 𝓘(ℝ, V) y (toWithMetric g (x : V)) < ENNReal.ofReal r} := by
  apply (hf.metric V).riemannianVolume_withMetric_riemannianEDist_lt_restrictOpenTangentSpace
  intro y hy
  have h := (abs_lt.mp (hf.abs_sub_norm_lt_of_riemannianEDist_lt (x : V) y hy)).1
  exact mem_ball_zero_iff.mpr (by linarith)

/-- Every sufficiently small ball within the radial margin of an open truncation satisfies a
lower volume bound with coefficient and radius threshold independent of the truncation radius. -/
theorem exists_pos_le_riemannianVolume_restrictOpenTangentSpace_riemannianEDist_lt
    {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)] :
    ∃ C : ℝ≥0∞, 0 < C ∧ ∃ ρ > 0, ∀ (A : ℝ)
        (x : (⟨ball (0 : V) A, isOpen_ball⟩ : Opens V)) (s : ℝ),
        0 < s → s ≤ ρ → ‖(x : V)‖ + s ≤ A →
      C * ENNReal.ofReal s ^ (n + 1) ≤ riemannianVolume 𝓘(ℝ, V)
        (WithMetric ((hf.metric V).restrictOpenTangentSpace ⟨ball (0 : V) A, isOpen_ball⟩))
        {y | riemannianEDist 𝓘(ℝ, V) y
          (toWithMetric ((hf.metric V).restrictOpenTangentSpace ⟨ball (0 : V) A, isOpen_ball⟩) x) <
            ENNReal.ofReal s} := by
  obtain ⟨C, hC, ρ, hρ, hball⟩ :=
    hf.exists_pos_le_riemannianVolume_riemannianEDist_lt (V := V) (n := n)
  refine ⟨C, hC, ρ, hρ, fun A x s hs hsρ hx ↦ ?_⟩
  rw [hf.riemannianVolume_restrictOpenTangentSpace_riemannianEDist_lt_eq x hx]
  exact hball (x : V) s hs hsρ

end TauCeti.IsStandardCapProfile
