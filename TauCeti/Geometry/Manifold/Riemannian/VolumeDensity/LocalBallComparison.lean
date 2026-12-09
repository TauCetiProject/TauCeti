/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Distance.LocalCoverage
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Comparison

/-!
# Local comparison of Riemannian ball volumes

Two-sided bounds on the differential of an injective local diffeomorphism give
inclusions between the image of a smaller source ball, the target ball, and
the image of a larger source ball. The image-volume distortion bound then
compares the target ball volume with the volumes of the two source balls.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Corollary 44.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal

namespace IsLocalDiffeomorphOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]

/-- A local diffeomorphism that is injective on a compact closed ball of radius `C * r`
compares the volume of the target ball of radius `r` with the volumes of source balls of
radii `r / C` and `C * r`. The differential stretches lengths by factors between `1 / C`
and `C` on the larger open ball, giving a volume distortion factor of `C ^ dim M`. -/
theorem riemannianVolume_eball_bounds_of_norm_mfderiv {f : M → N} {p : M} {r : ℝ≥0∞}
    {C : ℝ≥0} (hf : IsLocalDiffeomorphOn I J 1 f (closedEBall p ((C : ℝ≥0∞) * r)))
    (hinj : InjOn f (closedEBall p ((C : ℝ≥0∞) * r)))
    (hcompact : IsCompact (closedEBall p ((C : ℝ≥0∞) * r)))
    (hC : 1 ≤ C)
    (hup : ∀ x ∈ eball p ((C : ℝ≥0∞) * r), ∀ v : TangentSpace I x,
      ‖mfderiv I J f x v‖ ≤ C * ‖v‖)
    (hlo : ∀ x ∈ eball p ((C : ℝ≥0∞) * r), ∀ v : TangentSpace I x,
      ‖v‖ ≤ C * ‖mfderiv I J f x v‖) :
    TauCeti.riemannianVolume J N (eball (f p) r) ≤
        (C : ℝ≥0∞) ^ Module.finrank ℝ E *
          TauCeti.riemannianVolume I M (eball p ((C : ℝ≥0∞) * r)) ∧
      TauCeti.riemannianVolume I M (eball p (r / C)) ≤
        (C : ℝ≥0∞) ^ Module.finrank ℝ E * TauCeti.riemannianVolume J N (eball (f p) r) := by
  have hdim := (hf ⟨p, mem_closedEBall_self⟩).finrank_eq one_ne_zero
  have hCpos : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hCpos
  have hr : r ≤ (C : ℝ≥0∞) * r := le_mul_of_one_le_left' (by exact_mod_cast hC)
  have hsmall : eball p (r / C) ⊆ eball p ((C : ℝ≥0∞) * r) :=
    eball_subset_eball (((ENNReal.div_le_iff' hC0 ENNReal.coe_ne_top).2 hr).trans hr)
  let U : Opens M := ⟨eball p ((C : ℝ≥0∞) * r), isOpen_eball⟩
  have hU : ContMDiffOn I J 1 f U := hf.contMDiffOn.mono eball_subset_closedEBall
  have hlargeVolume := TauCeti.riemannianVolume_image_bounds_of_norm_mfderiv U hU hdim
    measurableSet_eball subset_rfl (hinj.mono eball_subset_closedEBall) C.coe_nonneg hup hlo
  have hsmallVolume := TauCeti.riemannianVolume_image_bounds_of_norm_mfderiv U hU hdim
    measurableSet_eball hsmall (hinj.mono (hsmall.trans eball_subset_closedEBall)) C.coe_nonneg
    (fun x hx ↦ hup x (hsmall hx)) (fun x hx ↦ hlo x (hsmall hx))
  rw [ENNReal.ofReal_coe_nnreal] at hlargeVolume hsmallVolume
  have hcover := hf.eball_subset_image_eball_of_norm_le_mul_norm_mfderiv hinj hCpos hcompact
    (r := r) le_rfl hlo
  have himage := (hU.mono hsmall).image_eball_subset_of_norm_mfderiv_le hCpos
    (fun x hx ↦ hup x (hsmall hx))
  rw [mul_comm, ENNReal.div_mul_cancel hC0 ENNReal.coe_ne_top] at himage
  exact ⟨(measure_mono hcover).trans hlargeVolume.1,
    hsmallVolume.2.trans (mul_le_mul_right (measure_mono himage) _)⟩

end IsLocalDiffeomorphOn
