/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge.Derivative
import TauCeti.Geometry.Manifold.Riemannian.Rademacher
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Area of Lipschitz parametrizations

On a carrier whose boundary is Haar-null, the area equals the Hausdorff integral of
the multiplicity. This gives invariance under Lipschitz reparametrizations that are
bijective on their parameter sets. The area and energy of a Lipschitz map on a planar
carrier are at most the square of its Lipschitz constant times the carrier measure.
For a locally Lipschitz parametrization on the open unit ball, an outer map differentiable
on its image with differential norm at most `C` gives a composite area on the closed ball
of at most `C ^ dim F` times the original area.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

section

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

end

section Postcomp

open _root_.Manifold Metric

variable {F E E' H H' M N : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (TangentSpace J : N → Type _)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- For `f` locally Lipschitz on the open unit ball and `g` differentiable on its image with
differential norm at most `C`, the area of `g ∘ f` on the closed unit ball is at most
`C ^ dim F` times the area of `f`. -/
theorem _root_.LocallyLipschitzOn.parametricAreaOn_postcomp_le_closedBall
    {f : F → M} (hf : LocallyLipschitzOn (ball 0 1) f) {g : M → N} {C : ℝ≥0}
    (hg : ∀ y ∈ f '' ball 0 1, MDifferentiableAt I J g y)
    (hC : ∀ y ∈ f '' ball 0 1, ‖mfderiv I J g y‖ ≤ (C : ℝ)) :
    parametricAreaOn J (g ∘ f) (closedBall 0 1) ≤
      (C : ℝ≥0∞) ^ Module.finrank ℝ F * parametricAreaOn I f (closedBall 0 1) := by
  have hdiff : ∀ᵐ x ∂(volume : Measure F).restrict (ball 0 1),
      MDifferentiableAt 𝓘(ℝ, F) I f x ∧ MDifferentiableAt I J g (f x) ∧
        ‖mfderiv I J g (f x)‖ ≤ (C : ℝ) := by
    filter_upwards [hf.ae_restrict_mdifferentiableAt (I := I) isOpen_ball (μ := volume),
      ae_restrict_mem isOpen_ball.measurableSet] with x hfx hx
    exact ⟨hfx, hg _ (mem_image_of_mem f hx), hC _ (mem_image_of_mem f hx)⟩
  rw [← (volume : Measure F).restrict_closedBall_eq_restrict_ball_of_ne_zero 0 one_ne_zero] at hdiff
  exact hdiff.parametricAreaOn_postcomp_le

end Postcomp

end TauCeti

end
