/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Orientability of the factors of a product manifold

An orientation of a product restricts to an orientation of either factor when the other factor is
nonempty. Together with the product construction, this proves that a product is orientable exactly
when both factors are orientable, except that a product with an empty factor is always orientable.
The results allow manifolds with boundary and corners.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Exercise 5 (printed p. 257).
-/

public section

noncomputable section

open Set
open scoped Manifold

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [hI : IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [hI' : IsManifold I' 1 M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

namespace TauCeti.Manifold.OrientationLift

/-- Restrict an orientation lift of a product to the first factor along a nonempty slice. -/
def leftOfProd
    (o : OrientationLift (I.prod I') (M × M')
      (Fin (Module.finrank ℝ (E × E')))) (y : M') :
    OrientationLift I M (Fin (Module.finrank ℝ E)) := by
  let source (α : M) (x : (chartAt H α).source) :
      (x.val, y) ∈ (chartAt (ModelProd H H') (α, y)).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
      And.intro x.property (mem_chart_source H' y)
  refine {
    modelOrientation := (Module.finBasis ℝ E).orientation
    card_eq := Fintype.card_fin _
    sign := fun α x ↦ o.sign (α, y) ⟨(x.val, y), source α x⟩
    locallyConstant_sign := ?_
    compatible := ?_ }
  · intro α
    exact (o.locallyConstant_sign (α, y)).comp_continuous
      ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _)
  · intro α β x hα hβ
    have hpα : (x, y) ∈ (chartAt (ModelProd H H') (α, y)).source := by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro hα (mem_chart_source H' y)
    have hpβ : (x, y) ∈ (chartAt (ModelProd H H') (β, y)).source := by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro hβ (mem_chart_source H' y)
    have h := o.compatible (α, y) (β, y) (x, y) hpα hpβ
    rw [← tangentCoordChange_def,
      Manifold.tangentCoordChange_prod
        ⟨by simpa only [extChartAt_source] using hpα,
          by simpa only [extChartAt_source] using hpβ⟩,
      ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap] at h
    have hself : tangentCoordChange I' y y y = ContinuousLinearMap.id ℝ E' := by
      ext v
      exact tangentCoordChange_self (mem_extChartAt_source y)
    rw [hself, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one] at h
    exact h

/-- Restrict an orientation lift of a product to the second factor along a nonempty slice. -/
def rightOfProd
    (o : OrientationLift (I.prod I') (M × M')
      (Fin (Module.finrank ℝ (E × E')))) (x : M) :
    OrientationLift I' M' (Fin (Module.finrank ℝ E')) := by
  let source (α : M') (y : (chartAt H' α).source) :
      (x, y.val) ∈ (chartAt (ModelProd H H') (x, α)).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
      And.intro (mem_chart_source H x) y.property
  refine {
    modelOrientation := (Module.finBasis ℝ E').orientation
    card_eq := Fintype.card_fin _
    sign := fun α y ↦ o.sign (x, α) ⟨(x, y.val), source α y⟩
    locallyConstant_sign := ?_
    compatible := ?_ }
  · intro α
    exact (o.locallyConstant_sign (x, α)).comp_continuous
      ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)
  · intro α β y hα hβ
    have hpα : (x, y) ∈ (chartAt (ModelProd H H') (x, α)).source := by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro (mem_chart_source H x) hα
    have hpβ : (x, y) ∈ (chartAt (ModelProd H H') (x, β)).source := by
      simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
        And.intro (mem_chart_source H x) hβ
    have h := o.compatible (x, α) (x, β) (x, y) hpα hpβ
    rw [← tangentCoordChange_def,
      Manifold.tangentCoordChange_prod
        ⟨by simpa only [extChartAt_source] using hpα,
          by simpa only [extChartAt_source] using hpβ⟩,
      ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap] at h
    have hself : tangentCoordChange I x x x = ContinuousLinearMap.id ℝ E := by
      ext v
      exact tangentCoordChange_self (mem_extChartAt_source x)
    rw [hself, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul] at h
    exact h

end TauCeti.Manifold.OrientationLift

namespace TauCeti

omit hI in
/-- An empty manifold is orientable. -/
theorem orientable_of_isEmpty [IsEmpty M] : Orientable I M := by
  refine ⟨⟨Manifold.Orientation.mk ?_⟩⟩
  exact {
    modelOrientation := (Module.finBasis ℝ E).orientation
    card_eq := Fintype.card_fin _
    sign := isEmptyElim
    locallyConstant_sign := isEmptyElim
    compatible := isEmptyElim }

include hI hI' in
/-- If a product is orientable and its second factor is nonempty, then its first factor is
orientable. No orientation of the second factor is required. -/
theorem orientable_left_of_prod [Nonempty M']
    (h : Orientable (I.prod I') (M × M')) : Orientable I M := by
  obtain ⟨o⟩ := h.nonempty_orientation
  exact ⟨⟨Manifold.Orientation.mk ((Classical.choose o.exists_lift).leftOfProd
    (Classical.choice inferInstance))⟩⟩

include hI hI' in
/-- If a product is orientable and its first factor is nonempty, then its second factor is
orientable. No orientation of the first factor is required. -/
theorem orientable_right_of_prod [Nonempty M]
    (h : Orientable (I.prod I') (M × M')) : Orientable I' M' := by
  obtain ⟨o⟩ := h.nonempty_orientation
  exact ⟨⟨Manifold.Orientation.mk ((Classical.choose o.exists_lift).rightOfProd
    (Classical.choice inferInstance))⟩⟩

/-- A product manifold is orientable exactly when one factor is empty or both factors are
orientable. -/
theorem orientable_prod_iff :
    Orientable (I.prod I') (M × M') ↔
      IsEmpty M ∨ IsEmpty M' ∨ (Orientable I M ∧ Orientable I' M') := by
  constructor
  · intro h
    cases isEmpty_or_nonempty M with
    | inl hM => exact .inl hM
    | inr hM =>
      cases isEmpty_or_nonempty M' with
      | inl hM' => exact .inr (.inl hM')
      | inr hM' =>
        let _ := hM
        let _ := hM'
        exact .inr (.inr ⟨orientable_left_of_prod h, orientable_right_of_prod h⟩)
  · rintro (hM | hM' | ⟨hM, hM'⟩)
    · let _ := hM
      exact orientable_of_isEmpty
    · let _ := hM'
      exact orientable_of_isEmpty
    · let _ := hM
      let _ := hM'
      infer_instance

/-- For two nonempty manifolds, their product is orientable exactly when both factors are
orientable. -/
theorem orientable_prod_iff_of_nonempty [Nonempty M] [Nonempty M'] :
    Orientable (I.prod I') (M × M') ↔ Orientable I M ∧ Orientable I' M' := by
  constructor
  · exact fun h ↦ ⟨orientable_left_of_prod h, orientable_right_of_prod h⟩
  · rintro ⟨hM, hM'⟩
    let _ := hM
    let _ := hM'
    infer_instance

section ChartedSpaceProd

attribute [local instance low] chartedSpaceProd

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) 1 N] [TopologicalSpace N'] [ChartedSpace E' N']
  [IsManifold 𝓘(ℝ, E') 1 N']

/-- The precise product-orientability criterion in product charts with values in `E × E'`.
An empty factor makes the product orientable; otherwise both factors must be orientable. -/
theorem orientable_chartedSpaceProd_iff :
    Orientable 𝓘(ℝ, E × E') (N × N') ↔
      IsEmpty N ∨ IsEmpty N' ∨ (Orientable 𝓘(ℝ, E) N ∧ Orientable 𝓘(ℝ, E') N') := by
  constructor
  · intro h
    obtain ⟨o⟩ := h.nonempty_orientation
    have hp : Orientable (𝓘(ℝ, E).prod 𝓘(ℝ, E')) (N × N') :=
      ⟨⟨o.congrModel modelWithCornersSelf_prod⟩⟩
    exact orientable_prod_iff.mp hp
  · rintro (hN | hN' | ⟨hN, hN'⟩)
    · let _ := hN
      exact orientable_of_isEmpty
    · let _ := hN'
      exact orientable_of_isEmpty
    · let _ := hN
      let _ := hN'
      exact orientable_chartedSpaceProd

/-- For two nonempty manifolds, the product charts with values in `E × E'` are orientable
exactly when both factors are orientable. -/
theorem orientable_chartedSpaceProd_iff_of_nonempty [Nonempty N] [Nonempty N'] :
    Orientable 𝓘(ℝ, E × E') (N × N') ↔
      Orientable 𝓘(ℝ, E) N ∧ Orientable 𝓘(ℝ, E') N' := by
  constructor
  · intro h
    obtain ⟨o⟩ := h.nonempty_orientation
    have hp : Orientable (𝓘(ℝ, E).prod 𝓘(ℝ, E')) (N × N') :=
      ⟨⟨o.congrModel modelWithCornersSelf_prod⟩⟩
    exact orientable_prod_iff_of_nonempty.mp hp
  · rintro ⟨hN, hN'⟩
    let _ := hN
    let _ := hN'
    exact orientable_chartedSpaceProd

end ChartedSpaceProd

end TauCeti

