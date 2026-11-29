/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Morrey
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Embedding bordered Sobolev sections into the essentially bounded sections

On a bordered surface with a finite bundle atlas, Morrey's continuous representative of a section
in `W^{1,p}`, for `2 < p ≤ ∞`, defines a bounded linear inclusion into the native order-zero
`L^∞` section space. This inclusion retains the chart readings almost everywhere and agrees with
the canonical inclusion of `C¹` sections.

## Main declarations

* `TauCeti.BorderedSobolevSection.toBoundedL`: the bounded inclusion at order one.
* `TauCeti.BorderedSobolevSection.chartValueL_toBoundedL_ae`: it preserves every chart reading.
* `TauCeti.BorderedSobolevSection.higherToBoundedL`: the inclusion at any positive order.
-/

public noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti.BorderedSobolevSection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas ClosedUpperHalfPlane M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance : IsManifold closedUpperHalfPlaneModel (0 : ℕ) M := by
  rw [Nat.cast_zero]
  infer_instance

local instance : ContMDiffVectorBundle (0 : ℕ) F V closedUpperHalfPlaneModel := by
  rw [Nat.cast_zero]
  infer_instance

/-- The continuous representative regarded as a section of class `C⁰`. -/
private def toContMDiffSectionₗ (hp : 2 < p) :
    BorderedSobolevSection A p 1 →ₗ[ℝ] Cₛ^(0 : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯ where
  toFun w := ⟨toSection hp w, contMDiff_zero_iff.2 (continuous_toSection hp w)⟩
  map_add' w v := ContMDiffSection.ext fun x ↦ congrFun (toSection_add hp w v) x
  map_smul' c w := ContMDiffSection.ext fun x ↦ congrFun (toSection_smul hp c w) x

/-- The coefficients of the order-zero class are bounded by Morrey's chartwise estimate. -/
private theorem exists_norm_toBounded_le (hp : 2 < p) :
    ∃ C : ℝ, ∀ w : BorderedSobolevSection A p 1,
      ‖ofContMDiffSection A ⊤ 0 (toContMDiffSectionₗ hp w)‖ ≤ C * ‖w‖ := by
  choose C hC using fun i : Fin A.n ↦ exists_norm_halfCoord_toSection_le (A := A) hp i
  let coord (j : Fin (finrank ℝ F)) : F →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)
  refine ⟨∑ i, ∑ j, ‖coord j‖ * (C i : ℝ), fun w ↦
    (norm_ofContMDiffSection_le A ⊤ 0 (toContMDiffSectionₗ hp w)).trans ?_⟩
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hnonneg : 0 ≤ (‖coord j‖ * (C i : ℝ)) * ‖w‖ := by positivity
  rw [← toReal_eLpNorm, eLpNorm_exponent_top, ← ENNReal.toReal_ofReal hnonneg]
  · refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz
    rw [norm_iteratedFDeriv_zero, mul_assoc]
    exact ((coord j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC i w z (subset_closure hz)) (norm_nonneg _))
  · rw [iteratedFDeriv_zero_eq_comp]
    refine ((continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.continuous.comp_continuousOn
      ((coord j).continuous.comp_continuousOn ?_)).aestronglyMeasurable
        (A.halfImage i).isOpen.measurableSet
    exact (A.continuousOn_halfCoord_closure_halfImage (continuous_toSection hp w) i).mono
      subset_closure

/-- The bounded inclusion `W^{1,p}(V) → L^∞(V)` defined by Morrey's continuous representative. -/
def toBoundedL (hp : 2 < p) :
    BorderedSobolevSection A p 1 →L[ℝ] BorderedSobolevSection A ⊤ 0 :=
  ((ofContMDiffSection A ⊤ 0).comp (toContMDiffSectionₗ hp)).mkContinuousOfExistsBound
    (exists_norm_toBounded_le (A := A) hp)

/-- The `L^∞` chart data read the continuous representative almost everywhere. -/
theorem chartValueL_toBoundedL_ae_eq_halfCoord (hp : 2 < p)
    (w : BorderedSobolevSection A p 1) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume ⊤ 0 i (toBoundedL hp w)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSection hp w) :=
  chartValueL_ofContMDiffSection_ae A ⊤ 0 (toContMDiffSectionₗ hp w) i

/-- The inclusion preserves the chart data almost everywhere. -/
theorem chartValueL_toBoundedL_ae (hp : 2 < p)
    (w : BorderedSobolevSection A p 1) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume ⊤ 0 i (toBoundedL hp w)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        A.halfSectionChartData.chartValueL volume p 1 i w :=
  (chartValueL_toBoundedL_ae_eq_halfCoord hp w i).trans
    (chartValueL_ae_eq_halfCoord_toSection hp w i).symm

/-- Morrey's map to the native order-zero space is injective. -/
theorem toBoundedL_injective (hp : 2 < p) :
    Function.Injective (toBoundedL (A := A) hp) := by
  intro w v h
  apply SectionChartData.eq_of_chartValueL_ae_eq
  intro i
  exact (chartValueL_toBoundedL_ae hp w i).symm.trans (h ▸ chartValueL_toBoundedL_ae hp v i)

/-- On a `C¹` section the inclusion agrees with the canonical inclusion at order zero. -/
theorem toBoundedL_ofContMDiffSection [IsManifold closedUpperHalfPlaneModel (1 : ℕ) M]
    [ContMDiffVectorBundle (1 : ℕ) F V closedUpperHalfPlaneModel]
    (hp : 2 < p) (s : Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    toBoundedL hp (ofContMDiffSection A p 1 s) =
      ofContMDiffSection A ⊤ 0 (ContMDiffSection.ofLE (m := (0 : ℕ)) (n := (1 : ℕ))
        (by norm_num) s) := by
  change ofContMDiffSection A ⊤ 0 (toContMDiffSectionₗ hp (ofContMDiffSection A p 1 s)) = _
  congr 1
  refine ContMDiffSection.ext fun x ↦ ?_
  exact (congrFun (toSection_ofContMDiffSection (A := A) hp s) x).trans
    (congrFun (ContMDiffSection.coe_ofLE (m := (0 : ℕ)) (by norm_num) s) x).symm

/-- The bounded inclusion at every positive order, by forgetting all derivatives except the
first before taking the essentially bounded representative. -/
def higherToBoundedL (hp : 2 < p) (d : ℕ) :
    BorderedSobolevSection A p (1 + d) →L[ℝ] BorderedSobolevSection A ⊤ 0 :=
  (toBoundedL hp).comp (A.halfSectionChartData.lowerOrdersL volume p 1 d)

/-- The higher-order inclusion preserves the chart data almost everywhere. -/
theorem chartValueL_higherToBoundedL_ae (hp : 2 < p) (d : ℕ)
    (w : BorderedSobolevSection A p (1 + d)) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume ⊤ 0 i (higherToBoundedL hp d w)
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        A.halfSectionChartData.chartValueL volume p (1 + d) i w := by
  have h := chartValueL_toBoundedL_ae hp (A.halfSectionChartData.lowerOrdersL volume p 1 d w) i
  have he := A.halfSectionChartData.chartValueL_lowerOrdersL volume p 1 d w i
  exact h.trans (EventuallyEq.of_eq (congrArg
    (fun a : Lp F p (volume.restrict (A.halfSectionChartData.image i)) ↦ (a : ℂ → F)) he))

end TauCeti.BorderedSobolevSection
