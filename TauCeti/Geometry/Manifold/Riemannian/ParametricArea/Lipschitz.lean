/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge.Derivative
import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Area of Lipschitz parametrizations

On a carrier whose boundary is Haar-null, the area equals the Hausdorff integral of
the multiplicity. This gives invariance under Lipschitz reparametrizations that are
bijective on their parameter sets. The area and energy of a Lipschitz map on a planar
carrier are at most the square of its Lipschitz constant times the carrier measure.

Nonzero dilation of the parameter domain preserves the area under the corresponding
change of variables (`parametricAreaOn_comp_smul`). For positive dilation of a
closed ball, the radius scales by the dilation factor (`parametricAreaOn_comp_smul_closedBall`).

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal Manifold NNReal Pointwise Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The parametric area counts the fibers with Hausdorff measure on the target. -/
theorem parametricAreaOn_eq_lintegral_encard {f : F → M} {s : Set F}
    (hs : s =ᵐ[volume] interior s) (hf : LocallyLipschitzOn s f) :
    parametricAreaOn I f s =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[Module.finrank ℝ F] := by
  rw [parametricAreaOn_eq_lintegral (stdOrthonormalBasis ℝ F)]
  simpa only [riemannianJacobian_eq_normDet] using
    (stdOrthonormalBasis ℝ F).lintegral_riemannianJacobian_eq_lintegral_encard_of_ae_eq_interior
      (I := I) hs hf

/-- A bijective locally Lipschitz change of parameters preserves the area of a locally
Lipschitz map when each parameter set agrees almost everywhere with its interior. -/
theorem parametricAreaOn_comp_eq_of_bijOn {f : F → M} {φ : F → F} {s t : Set F}
    (hs : s =ᵐ[volume] interior s) (ht : t =ᵐ[volume] interior t)
    (hf : LocallyLipschitzOn t f) (hφ : LocallyLipschitzOn s φ) (hbij : BijOn φ s t) :
    parametricAreaOn I (f ∘ φ) s = parametricAreaOn I f t := by
  rw [parametricAreaOn_eq_lintegral_encard hs (LocallyLipschitzOn.comp hf hφ hbij.mapsTo),
    parametricAreaOn_eq_lintegral_encard ht hf]
  apply lintegral_congr
  intro y
  have himage : φ '' (s ∩ (f ∘ φ) ⁻¹' {y}) = t ∩ f ⁻¹' {y} := by
    rw [Set.preimage_comp, Set.image_inter_preimage, hbij.image_eq]
  rw [← himage, (hbij.injOn.mono inter_subset_left).encard_image]

/-- Dilation by a nonzero scalar preserves the area of a reparametrized locally Lipschitz map
on a set that agrees with its interior almost everywhere. -/
theorem parametricAreaOn_comp_smul {a : ℝ} (ha : a ≠ 0) {s : Set F}
    (hs : s =ᵐ[volume] interior s) {f : F → M} (hf : LocallyLipschitzOn (a • s) f) :
    parametricAreaOn I (f ∘ (a • ·)) s = parametricAreaOn I f (a • s) := by
  have hae : a • s =ᵐ[volume] interior (a • s) := by
    rw [interior_smul₀ ha]
    simpa only [preimage_smul_inv₀ ha] using
      (Measure.quasiMeasurePreserving_smul (volume : Measure F) (inv_ne_zero ha)).preimage_ae_eq hs
  have hinj : Function.Injective (fun x : F ↦ a • x) := smul_right_injective F ha
  exact parametricAreaOn_comp_eq_of_bijOn hs hae hf
    (lipschitzWith_smul a).locallyLipschitz.locallyLipschitzOn hinj.injOn.bijOn_image

/-- A positive dilation of a ball preserves the area of a reparametrized Lipschitz map. -/
theorem parametricAreaOn_comp_smul_closedBall {a r : ℝ} (ha : 0 < a) {f : F → M}
    (hf : LocallyLipschitzOn (closedBall 0 (a * r)) f) :
    parametricAreaOn I (f ∘ (a • ·)) (closedBall 0 r) =
      parametricAreaOn I f (closedBall 0 (a * r)) := by
  have himage : a • closedBall (0 : F) r = closedBall 0 (a * r) := by
    rw [smul_closedBall' ha.ne', smul_zero, Real.norm_of_nonneg ha.le]
  rw [← himage] at hf ⊢
  exact parametricAreaOn_comp_smul ha.ne'
    (interior_ae_eq_of_null_frontier
      ((convex_closedBall (0 : F) r).addHaar_frontier volume)).symm hf

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- On an almost everywhere open planar carrier, the Dirichlet energy of a
Lipschitz map is bounded by the square of its Lipschitz constant times the domain measure. -/
theorem mapDirichletEnergyOn_le_sq_mul_volume
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : s =ᵐ[volume] interior s) (hf : LipschitzOnWith K f s) :
    mapDirichletEnergyOn I f s ≤ (K : ℝ≥0∞) ^ 2 * volume s := by
  rw [mapDirichletEnergyOn_eq_lintegral, setLIntegral_congr hs]
  calc
    _ ≤ ∫⁻ _ in interior s, (K : ℝ≥0∞) ^ 2 := by
      refine setLIntegral_mono' isOpen_interior.measurableSet ?_
      intro x hx
      have hcol (i : Fin 2) : ‖mfderiv 𝓘(ℝ, F) I f x (b i)‖ ≤ (K : ℝ) := by
        simpa only [b.orthonormal.1 i, mul_one] using hf.norm_mfderiv_apply_le (I := I)
          (mem_interior_iff_mem_nhds.mp hx) (b i)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
        mapDirichletEnergyDensity_eq_sum b, Fin.sum_univ_two]
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [sq_le_sq₀ (norm_nonneg _) K.coe_nonneg |>.mpr (hcol 0),
          sq_le_sq₀ (norm_nonneg _) K.coe_nonneg |>.mpr (hcol 1)])
    _ = (K : ℝ≥0∞) ^ 2 * volume (interior s) := by simp
    _ ≤ _ := by gcongr; exact interior_subset

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- The area of a Lipschitz map on an almost everywhere open planar parameter set satisfies
the Lipschitz area bound. -/
theorem parametricAreaOn_le_sq_mul_volume
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : s =ᵐ[volume] interior s) (hf : LipschitzOnWith K f s) :
    parametricAreaOn I f s ≤ (K : ℝ≥0∞) ^ 2 * volume s :=
  (parametricAreaOn_le_mapDirichletEnergyOn b f s).trans
    (mapDirichletEnergyOn_le_sq_mul_volume b hs hf)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- A Lipschitz map on an almost everywhere open planar carrier of finite measure
has finite parametric area. -/
theorem parametricAreaOn_lt_top
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : s =ᵐ[volume] interior s) (hvol : volume s < ⊤) (hf : LipschitzOnWith K f s) :
    parametricAreaOn I f s < ⊤ :=
  (parametricAreaOn_le_sq_mul_volume b hs hf).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hvol)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Riemannian Jacobian of a Lipschitz map on an almost everywhere open planar carrier
of finite measure is Bochner integrable there. -/
theorem integrableOn_riemannianJacobian
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : s =ᵐ[volume] interior s) (hvol : volume s < ⊤) (hf : LipschitzOnWith K f s) :
    IntegrableOn (riemannianJacobian (I := I) b.toBasis f) s := by
  have hm : AEMeasurable (riemannianJacobian (I := I) b.toBasis f) (volume.restrict s) := by
    rw [Measure.restrict_congr_set hs]
    exact b.toBasis.aemeasurable_riemannianJacobian isOpen_interior.measurableSet
      fun x hx ↦ (hf.continuousOn x (interior_subset hx)).continuousAt
        (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _
    (riemannianJacobian_nonneg b.toBasis f))).2 ?_⟩
  have hArea := parametricAreaOn_eq_lintegral (I := I) b f s
  simp only [riemannianJacobian_eq_normDet] at hArea ⊢
  rw [← hArea]
  exact parametricAreaOn_lt_top b hs hvol hf

omit [MeasurableSpace M] [BorelSpace M] in
/-- The real area of a Lipschitz map on an almost everywhere open planar carrier
of finite measure is the integral of its Riemannian Jacobian. -/
theorem parametricAreaOn_toReal_eq_integral
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hs : s =ᵐ[volume] interior s) (hvol : volume s < ⊤) (hf : LipschitzOnWith K f s) :
    (parametricAreaOn I f s).toReal = ∫ x in s, riemannianJacobian (I := I) b.toBasis f x := by
  have hIntegral := (integral_eq_lintegral_of_nonneg_ae (ae_of_all _
    (riemannianJacobian_nonneg (I := I) b.toBasis f))
    (integrableOn_riemannianJacobian (I := I) b hs hvol hf).1).symm
  rw [parametricAreaOn_eq_lintegral b]
  simpa only [riemannianJacobian_eq_normDet] using hIntegral

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
/-- Lipschitz maps on compact convex planar carriers have finite parametric area. -/
theorem parametricAreaOn_lt_top_of_isCompact_convex
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hcompact : IsCompact s) (hconvex : Convex ℝ s) (hf : LipschitzOnWith K f s) :
    parametricAreaOn I f s < ⊤ :=
  parametricAreaOn_lt_top b
    (interior_ae_eq_of_null_frontier (hconvex.addHaar_frontier volume)).symm
    hcompact.measure_lt_top hf

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Riemannian Jacobian of a Lipschitz map on a compact convex planar carrier
is Bochner integrable there. -/
theorem integrableOn_riemannianJacobian_of_isCompact_convex
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hcompact : IsCompact s) (hconvex : Convex ℝ s) (hf : LipschitzOnWith K f s) :
    IntegrableOn (riemannianJacobian (I := I) b.toBasis f) s :=
  integrableOn_riemannianJacobian b
    (interior_ae_eq_of_null_frontier (hconvex.addHaar_frontier volume)).symm
    hcompact.measure_lt_top hf

omit [MeasurableSpace M] [BorelSpace M] in
/-- The real area of a compact convex Lipschitz parametrization is the integral
of its Riemannian Jacobian. -/
theorem parametricAreaOn_toReal_eq_integral_of_isCompact_convex
    (b : OrthonormalBasis (Fin 2) ℝ F) {f : F → M} {s : Set F} {K : ℝ≥0}
    (hcompact : IsCompact s) (hconvex : Convex ℝ s) (hf : LipschitzOnWith K f s) :
    (parametricAreaOn I f s).toReal = ∫ x in s, riemannianJacobian (I := I) b.toBasis f x :=
  parametricAreaOn_toReal_eq_integral b
    (interior_ae_eq_of_null_frontier (hconvex.addHaar_frontier volume)).symm
    hcompact.measure_lt_top hf

end TauCeti

end
