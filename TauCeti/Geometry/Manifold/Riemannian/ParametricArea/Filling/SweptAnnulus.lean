/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Polar
public import TauCeti.Topology.Circle.Normalize
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Instances.Sphere.CircleDirection
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Energy
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Filling area along a moving loop

The integral of the product of time and angular speeds bounds the parametric area of
the swept annulus on `1 / 2 ≤ ‖z‖ ≤ 1`. If the motion is `C¹` on the closed time interval
times the circle, the map is Lipschitz on this closed annulus and has the original loops
as boundary traces. The same integral then bounds the change in filling area, using the
same metric at both times.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 19.23.
* [LeanEval smooth Poincaré submission, swept-area development](https://github.com/frenzymath/lean-eval-submissions/tree/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Deformation/SweptArea):
  `SmoothAnnulus`, `InteriorSweptAnnulus`, `InteriorSweptArea`, and `ClosedTimeFilling`.
-/

public noncomputable section

open Bundle Complex Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Real Topology

namespace TauCeti.Manifold

attribute [local instance] finrank_real_complex_fact'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private def sweptAnnulusTime (s t : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.lineMap (2 * s - t) t

private theorem sweptAnnulusTime_half (s t : ℝ) :
    sweptAnnulusTime s t (1 / 2) = s := by
  rw [sweptAnnulusTime, AffineMap.lineMap_apply_ring']
  ring

private theorem image_sweptAnnulusTime (s t : ℝ) :
    sweptAnnulusTime s t '' Icc (1 / 2) 1 = uIcc s t := by
  rw [← uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), AffineMap.image_uIcc,
    sweptAnnulusTime_half, sweptAnnulusTime, AffineMap.lineMap_apply_one]

/-- The planar annulus of a loop motion. Radius `1/2` is time `s`, radius `1` is time `t`,
and points on the same ray have the same circle parameter. -/
def sweptAnnulus (F : ℝ × Circle → M) (s t : ℝ) (z : ℂ) : M :=
  F (sweptAnnulusTime s t ‖z‖, circleDirection z)

/-- Evaluate the swept annulus using the norm and circle direction of the input. -/
theorem sweptAnnulus_def (F : ℝ × Circle → M) (s t : ℝ) (z : ℂ) :
    sweptAnnulus F s t z = F (AffineMap.lineMap (2 * s - t) t ‖z‖, circleDirection z) := (rfl)

theorem sweptAnnulus_half_smul (F : ℝ × Circle → M) (s t : ℝ) (z : Circle) :
    sweptAnnulus F s t ((1 / 2 : ℝ) • (z : ℂ)) = F (s, z) := by
  rw [sweptAnnulus, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    Circle.norm_coe, mul_one, sweptAnnulusTime_half, Complex.real_smul,
    circleDirection_ofReal_mul_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), circleDirection_coe]

@[simp] theorem sweptAnnulus_coe_circle (F : ℝ × Circle → M) (s t : ℝ) (z : Circle) :
    sweptAnnulus F s t z = F (t, z) := by
  rw [sweptAnnulus_def, Circle.norm_coe, AffineMap.lineMap_apply_one, circleDirection_coe]

private theorem sweptAnnulus_circleMap_of_pos (F : ℝ × Circle → M) (s t : ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    sweptAnnulus F s t (circleMap 0 r θ) = F (sweptAnnulusTime s t r, Circle.exp θ) := by
  rw [sweptAnnulus, norm_circleMap_zero, abs_of_pos hr, circleMap_zero, ← Circle.coe_exp,
    circleDirection_ofReal_mul_of_pos hr, circleDirection_coe]

section Smoothness

variable [TopologicalSpace M] [ChartedSpace H M]

/-- Away from the origin, smoothness of the motion at the corresponding time and direction
implies smoothness of the swept annulus at the given point. -/
theorem contMDiffAt_sweptAnnulus {k : ℕ∞ω} {F : ℝ × Circle → M} {s t : ℝ}
    {z : ℂ} (hz : z ≠ 0) (hF : ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) I k F
      (AffineMap.lineMap (2 * s - t) t ‖z‖, circleDirection z)) :
    ContMDiffAt 𝓘(ℝ, ℂ) I k (sweptAnnulus F s t) z := by
  have ht : ContDiffAt ℝ k (fun w : ℂ ↦ sweptAnnulusTime s t ‖w‖) z := by
    exact (AffineMap.contDiff_lineMap (2 * s - t) t).contDiffAt.comp z (contDiffAt_norm ℝ hz)
  exact hF.comp z (ht.contMDiffAt.prodMk (contMDiffAt_circleDirection hz))

end Smoothness

section Density

variable [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (TangentSpace I : M → Type _)]

/-- The product of time and angular speeds in the usual parametrization of a moving loop. -/
def loopMotionDensity (F : ℝ × Circle → M) (p : ℝ × ℝ) : ℝ :=
  ‖curveVelocity I (fun r ↦ F (r, Circle.exp p.2)) p.1‖ *
    ‖curveVelocity I (fun θ ↦ F (p.1, Circle.exp θ)) p.2‖

/-- The density at a time and angle is the product of the two curve speeds. -/
theorem loopMotionDensity_def (F : ℝ × Circle → M) (p : ℝ × ℝ) :
    loopMotionDensity (I := I) F p =
      ‖curveVelocity I (fun r ↦ F (r, Circle.exp p.2)) p.1‖ *
        ‖curveVelocity I (fun θ ↦ F (p.1, Circle.exp θ)) p.2‖ := (rfl)

/-- The integral of the speed product over the time interval and one angular period.
The same bound applies in either direction of the motion. -/
def loopMotionAreaBound (F : ℝ × Circle → M) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in uIcc s t ×ˢ Ioo (-π) π, ENNReal.ofReal (loopMotionDensity (I := I) F p)

/-- The area bound is the extended integral of the nonnegative speed product. -/
theorem loopMotionAreaBound_def (F : ℝ × Circle → M) (s t : ℝ) :
    loopMotionAreaBound (I := I) F s t =
      ∫⁻ p in uIcc s t ×ˢ Ioo (-π) π, ENNReal.ofReal (loopMotionDensity (I := I) F p) := (rfl)

theorem loopMotionAreaBound_comm (F : ℝ × Circle → M) (s t : ℝ) :
    loopMotionAreaBound (I := I) F t s = loopMotionAreaBound (I := I) F s t := by
  rw [loopMotionAreaBound, loopMotionAreaBound, uIcc_comm]

@[simp] theorem loopMotionAreaBound_self (F : ℝ × Circle → M) (s : ℝ) :
    loopMotionAreaBound (I := I) F s s = 0 := by
  refine setLIntegral_measure_zero _ _ ?_
  rw [uIcc_self, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private theorem norm_sweptAnnulus_radialVelocity {F : ℝ × Circle → M} {s t r θ : ℝ}
    (hr : 0 < r) :
    ‖curveVelocity I (fun u ↦ sweptAnnulus F s t (circleMap 0 u θ)) r‖ =
      |2 * (t - s)| * ‖curveVelocity I (fun u ↦ F (u, Circle.exp θ))
        (sweptAnnulusTime s t r)‖ := by
  have hEq : (fun u ↦ sweptAnnulus F s t (circleMap 0 u θ)) =ᶠ[𝓝 r]
      (fun u ↦ F (u, Circle.exp θ)) ∘ sweptAnnulusTime s t := by
    filter_upwards [Ioi_mem_nhds hr] with u hu using sweptAnnulus_circleMap_of_pos F s t hu θ
  have haff : ⇑(sweptAnnulusTime s t) = fun u ↦ (2 * s - t) + (2 * (t - s)) • u := by
    funext u
    rw [sweptAnnulusTime, AffineMap.lineMap_apply_ring', smul_eq_mul]
    ring
  rw [hEq.norm_curveVelocity_eq (I := I), haff]
  have h := TauCeti.mfderiv_comp_const_add_smul_apply (I := I)
    (fun u ↦ F (u, Circle.exp θ)) (2 * s - t) r (2 * (t - s)) (1 : ℝ)
  simpa only [Function.comp_def, curveVelocity_apply, norm_smul, Real.norm_eq_abs] using
    congrArg norm h

private theorem norm_sweptAnnulus_angularVelocity (F : ℝ × Circle → M) (s t : ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖curveVelocity I (fun v ↦ sweptAnnulus F s t (circleMap 0 r v)) θ‖ =
      ‖curveVelocity I (fun v ↦ F (sweptAnnulusTime s t r, Circle.exp v)) θ‖ := by
  exact Filter.EventuallyEq.norm_curveVelocity_eq (I := I)
    (Filter.Eventually.of_forall (fun v ↦ sweptAnnulus_circleMap_of_pos F s t hr v))

private theorem lintegral_sweptAnnulusTime {s t : ℝ} (hst : s ≠ t) (G : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in Icc (1 / 2) 1 ×ˢ Ioo (-π) π,
      ENNReal.ofReal |2 * (t - s)| * G (sweptAnnulusTime s t p.1, p.2)) =
    ∫⁻ p in uIcc s t ×ˢ Ioo (-π) π, G p := by
  let k : ℝ := 2 * (t - s)
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (k • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  let q : ℝ × ℝ → ℝ × ℝ := Prod.map (sweptAnnulusTime s t) id
  let R : Set (ℝ × ℝ) := Icc (1 / 2) 1 ×ˢ Ioo (-π) π
  have hne : 2 * s - t ≠ t := by
    intro heq
    exact hst (by linarith)
  have hq : Injective q := (AffineMap.lineMap_injective ℝ hne).prodMap injective_id
  have hD (p : ℝ × ℝ) : HasFDerivAt q D p := by
    have hslope : t - (2 * s - t) = k := by dsimp [k]; ring
    have ht : HasDerivAt (sweptAnnulusTime s t) k p.1 :=
      hslope ▸ AffineMap.hasDerivAt_lineMap
    have hlin : HasFDerivAt (sweptAnnulusTime s t) (k • ContinuousLinearMap.id ℝ ℝ) p.1 :=
      hasFDerivAt_iff_hasDerivAt.mpr (by simpa using ht)
    exact HasFDerivAt.prodMap p hlin (hasFDerivAt_id p.2)
  have hdet : D.det = k := by
    simp [D, ContinuousLinearMap.det, LinearMap.det_prodMap]
  have himage : q '' R = uIcc s t ×ˢ Ioo (-π) π := by
    dsimp only [q, R]
    rw [prodMap_image_prod, image_id, image_sweptAnnulusTime]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (s := R)
    (measurableSet_Icc.prod measurableSet_Ioo) (fun p _ ↦ (hD p).hasFDerivWithinAt) hq.injOn G
  rw [himage, hdet] at h
  simp only [Measure.volume_eq_prod]
  refine (setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) ?_).trans h.symm
  rintro ⟨r, θ⟩ _
  rfl

/-- The parametric area of the swept annulus on `1 / 2 ≤ ‖z‖ ≤ 1` is at most
`loopMotionAreaBound F s t`, the integral of the product of the time and angular speeds over
`uIcc s t ×ˢ Ioo (-π) π`. No differentiability of `F` is assumed. -/
theorem parametricAreaOn_sweptAnnulus_le (F : ℝ × Circle → M) (s t : ℝ) :
    parametricAreaOn I (sweptAnnulus F s t) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ≤
      loopMotionAreaBound (I := I) F s t := by
  let J : Set ℝ := Ioo (1 / 2) 1
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (loopMotionDensity (I := I) F p)
  have hJ : J ∩ Ioi 0 = J := inter_eq_left.2 fun _ hr ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1
  have harea : parametricAreaOn I (sweptAnnulus F s t) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} =
      parametricAreaOn I (sweptAnnulus F s t) (norm ⁻¹' J) := by
    -- Express the carrier as a preimage to pull back the interval identity under the norm.
    change parametricAreaOn I (sweptAnnulus F s t) (norm ⁻¹' Icc (1 / 2) 1) = _
    have hnorm := TauCeti.quasiMeasurePreserving_norm (μ := (volume : Measure ℂ))
    simp only [parametricAreaOn_eq_lintegral Complex.orthonormalBasisOneI, J,
      Measure.restrict_congr_set (hnorm.preimage_ae_eq (Ioo_ae_eq_Icc (a := (1 / 2 : ℝ))
        (b := 1))).symm]
  rw [harea]
  by_cases hst : s = t
  · subst t
    have h := parametricAreaOn_norm_preimage_le_polar (I := I) (sweptAnnulus F s s)
      (S := J) measurableSet_Ioo (fun _ ↦ 0) (fun r hr θ _ ↦ by
        rw [norm_sweptAnnulus_radialVelocity hr.2, sub_self, mul_zero, abs_zero, zero_mul,
          zero_mul, ENNReal.ofReal_zero])
    simpa only [lintegral_zero, loopMotionAreaBound_self] using h
  have hb' : parametricAreaOn I (sweptAnnulus F s t) (norm ⁻¹' J) ≤
      ∫⁻ p in (J ∩ Ioi 0) ×ˢ Ioo (-π) π, ENNReal.ofReal |2 * (t - s)| *
        G (sweptAnnulusTime s t p.1, p.2) := by
    apply parametricAreaOn_norm_preimage_le_polar _ measurableSet_Ioo
      (fun p ↦ ENNReal.ofReal |2 * (t - s)| * G (sweptAnnulusTime s t p.1, p.2))
    intro r hr θ _
    rw [norm_sweptAnnulus_radialVelocity hr.2,
      norm_sweptAnnulus_angularVelocity F s t hr.2, mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
    simp only [G, loopMotionDensity_def]
    exact le_rfl
  rw [hJ] at hb'
  exact hb'.trans ((lintegral_mono_set (prod_mono_left Ioo_subset_Icc_self)).trans_eq
    (lintegral_sweptAnnulusTime hst G))

end Density

section Integral

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

omit [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem contMDiffOn_loopMotionLift {F : ℝ × Circle → M} {U : Set ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (U ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun p : ℝ × ℝ ↦ F (p.1, Circle.exp p.2))
      (U ×ˢ univ) := by
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) 1
      (fun p : ℝ × ℝ ↦ (p.1, Circle.exp p.2)) :=
    contDiff_fst.contMDiff.prodMk (contMDiff_circleExp.comp contDiff_snd.contMDiff)
  exact hF.comp hp.contMDiffOn (fun _ h ↦ ⟨h.1, mem_univ _⟩)

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem loopMotionDensity_eq_norm_mfderiv_mul {F : ℝ × Circle → M} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ F (q.1, Circle.exp q.2)) p) :
    loopMotionDensity (I := I) F p =
      ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ F (q.1, Circle.exp q.2)) p (1, 0)‖ *
      ‖mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ ↦ F (q.1, Circle.exp q.2)) p (0, 1)‖ :=
  congrArg₂ (fun v w ↦ ‖v‖ * ‖w‖)
    (curveVelocity_eq_mfderiv_fst (f := fun u θ ↦ F (u, Circle.exp θ)) hf)
    (curveVelocity_eq_mfderiv_snd (f := fun u θ ↦ F (u, Circle.exp θ)) hf)

/-- With a continuous metric, the product of the two speeds is continuous wherever the
motion is `C¹` on an open time set. -/
theorem continuousOn_loopMotionDensity {F : ℝ × Circle → M} {U : Set ℝ}
    (hU : IsOpen U) (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (U ×ˢ univ)) :
    ContinuousOn (loopMotionDensity (I := I) F) (U ×ˢ univ) := by
  let f (p : ℝ × ℝ) : M := F (p.1, Circle.exp p.2)
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f (U ×ˢ univ) :=
    contMDiffOn_loopMotionLift hF
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  refine ((hf.continuousOn_norm_mfderiv le_rfl hO (1, 0)).mul
    (hf.continuousOn_norm_mfderiv le_rfl hO (0, 1))).congr ?_
  intro p hp'
  exact loopMotionDensity_eq_norm_mfderiv_mul
    ((hf.contMDiffAt (hO.mem_nhds hp')).mdifferentiableAt one_ne_zero)

/-- The integral of the product of time and angular speeds is finite for a motion that is
`C¹` on the closed time interval times the circle. -/
theorem loopMotionAreaBound_ne_top {F : ℝ × Circle → M} {s t : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (uIcc s t ×ˢ univ)) :
    loopMotionAreaBound (I := I) F s t ≠ ⊤ := by
  by_cases hst : s = t
  · subst t
    simp
  let f (p : ℝ × ℝ) : M := F (p.1, Circle.exp p.2)
  let S : Set (ℝ × ℝ) := uIcc s t ×ˢ univ
  let D : Set (ℝ × ℝ) := uIoo s t ×ˢ Ioo (-π) π
  let R : Set (ℝ × ℝ) := uIcc s t ×ˢ Icc (-π) π
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f S := contMDiffOn_loopMotionLift hF
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) S :=
    ((uniqueDiffOn_uIcc hst).prod uniqueDiffOn_univ).uniqueMDiffOn
  let L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f S
  let g (p : ℝ × ℝ) : ℝ := ‖L p (1, 0)‖ * ‖L p (0, 1)‖
  have hg : ContinuousOn g S := (hf.continuousOn_norm_mfderivWithin le_rfl hu (1, 0)).mul
    (hf.continuousOn_norm_mfderivWithin le_rfl hu (0, 1))
  have hDS : D ⊆ S := prod_mono uIoo_subset_uIcc_self (subset_univ _)
  have hDR : D ⊆ R := prod_mono uIoo_subset_uIcc_self Ioo_subset_Icc_self
  have hEq : EqOn (loopMotionDensity (I := I) F) g D := by
    intro p hp
    have hpS : S ∈ 𝓝 p := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show p ∈ uIoo s t ×ˢ (univ : Set ℝ) from ⟨hp.1, mem_univ _⟩))
      (prod_mono_left uIoo_subset_uIcc_self)
    have hd := (hf.contMDiffAt hpS).mdifferentiableAt one_ne_zero
    have hL : L p = mfderiv 𝓘(ℝ, ℝ × ℝ) I f p := mfderivWithin_eq_mfderiv (hu p (hDS hp)) hd
    -- Expose the derivative factors of the local density so the interior equality can rewrite them.
    change loopMotionDensity F p = ‖L p (1, 0)‖ * ‖L p (0, 1)‖
    rw [hL]
    exact loopMotionDensity_eq_norm_mfderiv_mul hd
  have hi := ((hg.mono (prod_mono_right (subset_univ _))).integrableOn_compact
    (μ := volume) hc).mono_set hDR
  have hAE : D =ᵐ[(volume : Measure (ℝ × ℝ))] uIcc s t ×ˢ Ioo (-π) π :=
    Measure.set_prod_ae_eq (by simpa only [uIoo, uIcc] using (Ioo_ae_eq_Icc (μ := volume)))
      (ae_eq_set.mpr (by simp))
  have hDm : MeasurableSet D := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  rw [loopMotionAreaBound_def, ← Measure.restrict_congr_set hAE,
    setLIntegral_congr_fun hDm (fun p hp ↦ congrArg ENNReal.ofReal (hEq hp))]
  exact hi.setLIntegral_lt_top.ne

end Integral

section Comparison

variable [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]

/-- For a motion that is `C¹` on the closed time interval times the circle, the swept annulus
is Lipschitz on the closed annulus `1 / 2 ≤ ‖z‖ ≤ 1` for the induced Riemannian distance. -/
theorem exists_lipschitzOnWith_sweptAnnulus {F : ℝ × Circle → M} {s t : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (uIcc s t ×ˢ univ)) :
    ∃ L, LipschitzOnWith L (sweptAnnulus F s t) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  let S : Set (ℝ × ℂ) := Icc (1 / 2) 1 ×ˢ univ
  let A : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  let g (p : ℝ × ℂ) : M := F (sweptAnnulusTime s t p.1, circleDirection p.2)
  let φ (z : ℂ) : ℝ × ℂ := (‖z‖, z)
  have hφ : LipschitzWith 1 φ := by
    simpa only [max_self] using! (lipschitzWith_one_norm (E := ℂ)).prodMk LipschitzWith.id
  have hφS : MapsTo φ A S := fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hloc : LocallyLipschitzOn A (sweptAnnulus F s t) := by
    intro z hz
    have hz₀ : z ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.1)
    have hg : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℂ) I 1 g S (φ z) := by
      have ht : ContDiffAt ℝ 1 (fun p : ℝ × ℂ ↦ sweptAnnulusTime s t p.1) (φ z) :=
        (AffineMap.contDiff_lineMap (2 * s - t) t).contDiffAt.comp _ contDiffAt_fst
      have hdir : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 1) 1
          (fun p : ℝ × ℂ ↦ circleDirection p.2) (φ z) :=
        (contMDiffAt_circleDirection hz₀).comp _ contDiffAt_snd.contMDiffAt
      have hm : MapsTo (fun p : ℝ × ℂ ↦ (sweptAnnulusTime s t p.1, circleDirection p.2))
          S (uIcc s t ×ˢ univ) := fun p hp ↦
        ⟨image_sweptAnnulusTime s t ▸ mem_image_of_mem _ hp.1, mem_univ _⟩
      exact (hF _ (hm (hφS hz))).comp (φ z)
        (ht.contMDiffAt.prodMk hdir).contMDiffWithinAt hm
    obtain ⟨L, U, hU, hL⟩ := hg.exists_lipschitzOnWith ((convex_Icc _ _).prod convex_univ)
    have hφL : LipschitzOnWith 1 φ (A ∩ φ ⁻¹' U) := hφ.lipschitzOnWith
    exact ⟨L * 1, A ∩ φ ⁻¹' U,
      Filter.inter_mem self_mem_nhdsWithin ((hφ.continuous.continuousWithinAt.tendsto_nhdsWithin
        hφS) hU), hL.comp hφL (fun _ h ↦ h.2)⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  simpa only [sub_zero] using
    (show ∃ L, LipschitzOnWith L (sweptAnnulus F s t) A from
      hloc.exists_lipschitzOnWith_of_compact_isPreconnected
        (by simpa only [sub_zero] using isCompact_setOf_le_norm_sub_le (0 : ℂ) (1 / 2) 1)
        (by simpa only [sub_zero] using isPreconnected_setOf_le_norm_sub_le hrank 0 (1 / 2) 1))

/-- For a motion that is `C¹` on the closed time interval times the circle, the terminal
filling area is at most the initial filling area plus the integral of the product of time
and angular speeds. Swapping the two times gives the reverse comparison with the same error. -/
theorem fillingArea_le_add_loopMotionAreaBound {F : ℝ × Circle → M} {s t : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (uIcc s t ×ˢ univ)) :
    fillingArea I (fun z : Circle ↦ F (t, z)) ≤
      fillingArea I (fun z : Circle ↦ F (s, z)) + loopMotionAreaBound (I := I) F s t := by
  exact (fillingArea_le_add_parametricAreaOn (by norm_num) (by norm_num)
    (exists_lipschitzOnWith_sweptAnnulus hF) (sweptAnnulus_half_smul F s t)
    (sweptAnnulus_coe_circle F s t)).trans
    (add_le_add_right (parametricAreaOn_sweptAnnulus_le F s t) _)

/-- For a motion that is `C¹` on the closed time interval times the circle, the integral of
the product of time and angular speeds bounds the absolute change in the real filling area.
Both areas are finite or both are infinite; in the latter case both `toReal` values are zero. -/
theorem abs_sub_toReal_fillingArea_le_loopMotionAreaBound {F : ℝ × Circle → M} {s t : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) I 1 F (uIcc s t ×ˢ univ)) :
    |(fillingArea I (fun z : Circle ↦ F (t, z))).toReal -
      (fillingArea I (fun z : Circle ↦ F (s, z))).toReal| ≤
      (loopMotionAreaBound (I := I) F s t).toReal := by
  have h₁ := fillingArea_le_add_loopMotionAreaBound hF
  have h₂ := fillingArea_le_add_loopMotionAreaBound (uIcc_comm s t ▸ hF)
  rw [loopMotionAreaBound_comm F s t] at h₂
  have hA := loopMotionAreaBound_ne_top hF (I := I)
  have hdist := (ENNReal.edist_le_iff_le_add_right _ _ _).2 ⟨h₁, h₂⟩
  rw [← Real.dist_eq, dist_edist]
  exact ENNReal.toReal_mono hA ((ENNReal.edist_toReal_le _ _).trans hdist)

end Comparison

end TauCeti.Manifold
