/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Constant fibre maps on Sobolev section chart data

This file constructs the action of constant continuous linear maps between model fibres on tuples
of chartwise scalar Sobolev functions (`TauCeti.SectionChartData.SobolevData`) and on Sobolev
sections (`TauCeti.SectionChartData.sobolevSections`).

Given chart data `C : TauCeti.SectionChartData E F S` and a fibrewise map `Ψ : S → S` of sections
read in every chart as a constant continuous linear map `L : F →L[ℝ] F` of the model fibre,
applying the matrix of `L` in the standard basis `Module.finBasis ℝ F` to the chartwise components
gives continuous linear maps `TauCeti.SectionChartData.constMapData` on `C.SobolevData μ p k` and
`TauCeti.SectionChartData.constMapL` on `C.sobolevSections μ p k` lifting `Ψ` on chart readings.

More generally, for a constant continuous linear map `L : G₁ →L[ℝ] G₂` between finite-dimensional
model fibres and open subsets `U' ≤ U` of `E`, `TauCeti.SectionChartData.fiberMap` applies the
matrix of `L` in the bases `Module.finBasis ℝ G₁` and `Module.finBasis ℝ G₂` to a tuple of scalar
Sobolev functions on `U` and restricts to `U'`, and `TauCeti.SectionChartData.fiberMapData` applies
it in every chart.

## Main definitions

* `TauCeti.SectionChartData.constMapData`, `TauCeti.SectionChartData.constMapL`: a fibrewise map of
  sections read in every chart as a constant linear map `L` of the model fibre, applied to Sobolev
  tuples and Sobolev sections by the matrix of `L`.
* `TauCeti.SectionChartData.fiberMap`, `TauCeti.SectionChartData.fiberMapData`: a constant linear
  map between model fibres acting on the components of a tuple of scalar Sobolev functions,
  followed by restriction to smaller open subsets.

## Main results

* `TauCeti.SectionChartData.chartValueL_constMapL_ae`,
  `TauCeti.SectionChartData.chartValueL_constMapL_ae_coord`: `constMapL` composes chart data with
  `L` and lifts the fibre map on section readings.
* `TauCeti.SectionChartData.lowerOrdersL_constMapL`: order inclusions commute with constant fibre
  maps.
* `TauCeti.SectionChartData.value_fiberMap_ae`,
  `TauCeti.SectionChartData.chartValueL_ae_of_eq_fiberMap`: components related by a constant fibre
  map `L` have values related by the matrix of `L` and chart data related by `L`.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section ConstMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S]
  (C : SectionChartData E F S) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
  [Fact (1 ≤ p)] (k : ℕ)

/-- Applies the constant matrix of a linear map `L` of the model fibre, in the basis
`Module.finBasis ℝ F`, to the components of a tuple in every chart. -/
def constMapData (L : F →L[ℝ] F) : C.SobolevData μ p k →L[ℝ] C.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    ∑ j', (finBasis ℝ F).repr (L (finBasis ℝ F j')) j •
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (finrank ℝ F) ↦ Wkp μ (C.image i) p k) j').comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i : Fin C.n ↦ ∀ _ : Fin (finrank ℝ F), Wkp μ (C.image i) p k) i))

/-- The components of `constMapData L w` in chart `i` are those of `w` combined by the matrix of
`L`. -/
@[simp]
theorem constMapData_apply (L : F →L[ℝ] F) (w : C.SobolevData μ p k) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    constMapData C μ p k L w i j = ∑ j', (finBasis ℝ F).repr (L (finBasis ℝ F j')) j • w i j' := by
  simp [constMapData]

/-- The chart data of `constMapData L w` are those of `w` composed with `L`. -/
theorem chartValueL_constMapData_ae (L : F →L[ℝ] F) (w : C.SobolevData μ p k)
    (i : Fin C.n) :
    C.chartValueL μ p k i (constMapData C μ p k L w) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ L (C.chartValueL μ p k i w y) := by
  have hval (j : Fin (finrank ℝ F)) :
      (Wkp.value k (constMapData C μ p k L w i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
        fun y ↦ ∑ j', (finBasis ℝ F).repr (L (finBasis ℝ F j')) j * Wkp.value k (w i j') y := by
    have hsmul (c : ℝ) (u : Wkp μ (C.image i) p k) :
        (Wkp.value k (c • u) : E → ℝ) =ᵐ[μ.restrict (C.image i)] c • (Wkp.value k u : E → ℝ) := by
      rw [Wkp.value_smul]
      exact Lp.coeFn_smul c (Wkp.value k u)
    rw [constMapData_apply]
    filter_upwards [Wkp.value_finsetSum_ae k Finset.univ
      (fun j' ↦ (finBasis ℝ F).repr (L (finBasis ℝ F j')) j • w i j'),
      ae_all_iff.2 fun j' ↦ hsmul ((finBasis ℝ F).repr (L (finBasis ℝ F j')) j) (w i j')]
      with y hy hs
    rw [hy]
    exact Finset.sum_congr rfl fun j' _ ↦ by rw [hs j', Pi.smul_apply, smul_eq_mul]
  filter_upwards [C.chartValueL_apply_ae μ p k i (constMapData C μ p k L w),
    C.chartValueL_apply_ae μ p k i w, ae_all_iff.2 hval] with y h₁ h₂ h₃
  rw [h₁, h₂, map_sum]
  simp_rw [h₃, map_smul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  conv_rhs => rw [← (finBasis ℝ F).sum_repr (L (finBasis ℝ F j')), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

variable {C μ p k} in
/-- If the chart data of `w` in chart `i` are the readings of a section `s`, and the reading of a
section `s'` in chart `i` is that of `s` followed by the linear map `L` of the model fibre, then the
chart data of `constMapData L w` in chart `i` are the readings of `s'`. -/
theorem chartValueL_constMapData_ae_coord {L : F →L[ℝ] F} {w : C.SobolevData μ p k}
    {i : Fin C.n} {s s' : S} (hs' : ∀ y ∈ C.image i, C.coord i s' y = L (C.coord i s y))
    (hw : C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s) :
    C.chartValueL μ p k i (constMapData C μ p k L w) =ᵐ[μ.restrict (C.image i)]
      C.coord i s' := by
  filter_upwards [chartValueL_constMapData_ae C μ p k L w i, hw,
    ae_restrict_mem (C.image i).isOpen.measurableSet] with y h hsy hy
  rw [h, hsy, hs' y hy]

variable {C} in
/-- A fibrewise map `Ψ` of sections whose chart readings are a constant linear map `L` of the model
fibre, applied to the Sobolev sections: the components in every chart are transformed by the
matrix of `L`. -/
def constMapL (L : F →L[ℝ] F) (Ψ : S → S)
    (hΨ : ∀ i s, ∀ y ∈ C.image i, C.coord i (Ψ s) y = L (C.coord i s y)) :
    C.sobolevSections μ p k →L[ℝ] C.sobolevSections μ p k :=
  ((constMapData C μ p k L).comp (C.sobolevSections μ p k).subtypeL).codRestrict _ fun w ↦ by
    obtain ⟨s, hs⟩ := (C.mem_sobolevSections_iff μ p k).1 w.property
    exact (C.mem_sobolevSections_iff μ p k).2
      ⟨Ψ s, fun i ↦ chartValueL_constMapData_ae_coord (hΨ i s) (hs i)⟩

variable {C} in
/-- The components of `constMapL μ p k L Ψ hΨ w` are those of `constMapData C μ p k L w`. -/
@[simp]
theorem coe_constMapL {L : F →L[ℝ] F} {Ψ : S → S}
    (hΨ : ∀ i s, ∀ y ∈ C.image i, C.coord i (Ψ s) y = L (C.coord i s y))
    (w : C.sobolevSections μ p k) :
    (constMapL μ p k L Ψ hΨ w : C.SobolevData μ p k) = constMapData C μ p k L w :=
  (rfl)

variable {C} in
/-- The chart data of `constMapL μ p k L Ψ hΨ w` are those of `w` composed with `L`. -/
theorem chartValueL_constMapL_ae {L : F →L[ℝ] F} {Ψ : S → S}
    (hΨ : ∀ i s, ∀ y ∈ C.image i, C.coord i (Ψ s) y = L (C.coord i s y))
    (w : C.sobolevSections μ p k) (i : Fin C.n) :
    C.chartValueL μ p k i (constMapL μ p k L Ψ hΨ w) =ᵐ[μ.restrict (C.image i)]
      fun y ↦ L (C.chartValueL μ p k i w y) :=
  chartValueL_constMapData_ae C μ p k L w i

variable {C μ p k} in
/-- **Lifting the fibre map.** If the chart data of `w` in chart `i` are the readings of a section
`s`, the chart data of `constMapL μ p k L Ψ hΨ w` are the readings of `Ψ s`. -/
theorem chartValueL_constMapL_ae_coord {L : F →L[ℝ] F} {Ψ : S → S}
    (hΨ : ∀ i s, ∀ y ∈ C.image i, C.coord i (Ψ s) y = L (C.coord i s y))
    {w : C.sobolevSections μ p k} {i : Fin C.n} {s : S}
    (hw : C.chartValueL μ p k i w =ᵐ[μ.restrict (C.image i)] C.coord i s) :
    C.chartValueL μ p k i (constMapL μ p k L Ψ hΨ w) =ᵐ[μ.restrict (C.image i)]
      C.coord i (Ψ s) :=
  chartValueL_constMapData_ae_coord (hΨ i s) hw

/-- Lowering the order commutes with a fibre map read by a constant matrix in every chart. -/
theorem lowerOrdersL_constMapL (d : ℕ) {L : F →L[ℝ] F} {Ψ : S → S}
    (hΨ : ∀ i s, ∀ y ∈ C.image i, C.coord i (Ψ s) y = L (C.coord i s y))
    (w : C.sobolevSections μ p (k + d)) :
    C.lowerOrdersL μ p k d (constMapL μ p (k + d) L Ψ hΨ w) =
      constMapL μ p k L Ψ hΨ (C.lowerOrdersL μ p k d w) := by
  apply eq_of_chartValueL_ae_eq
  intro i
  rw [chartValueL_lowerOrdersL]
  have h₁ := chartValueL_constMapL_ae μ p (k + d) hΨ w i
  have h₂ := chartValueL_constMapL_ae μ p k hΨ (C.lowerOrdersL μ p k d w) i
  rw [chartValueL_lowerOrdersL] at h₂
  exact h₁.trans h₂.symm

end ConstMap

section FiberMap

variable (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]

/-- The constant fibre map `L : G₁ →L[ℝ] G₂` on the components of a tuple of scalar Sobolev
functions, followed by restriction to an open subset. -/
def fiberMap (L : G₁ →L[ℝ] G₂) {U U' : Opens E} (hU : U' ≤ U) :
    (Fin (finrank ℝ G₁) → Wkp μ U p k) →L[ℝ] (Fin (finrank ℝ G₂) → Wkp μ U' p k) :=
  ContinuousLinearMap.pi fun c ↦ ∑ a, LinearMap.toMatrix (finBasis ℝ G₁) (finBasis ℝ G₂)
    L.toLinearMap c a • (Wkp.restrictL hU k).comp (ContinuousLinearMap.proj a)

/-- Component `c` of the image of `w` under the constant fibre map `L` is the combination of the
restricted components of `w` with the coefficients of row `c` of the matrix of `L` in the bases
`Module.finBasis ℝ G₁` and `Module.finBasis ℝ G₂`. -/
@[simp]
theorem fiberMap_apply (L : G₁ →L[ℝ] G₂) {U U' : Opens E} (hU : U' ≤ U)
    (w : Fin (finrank ℝ G₁) → Wkp μ U p k) (c : Fin (finrank ℝ G₂)) :
    fiberMap μ p k L hU w c = ∑ a, LinearMap.toMatrix (finBasis ℝ G₁) (finBasis ℝ G₂)
      L.toLinearMap c a • Wkp.restrictL hU k (w a) := by
  simp [fiberMap]

/-- The constant fibre map of the identity restricts every component. -/
@[simp]
theorem fiberMap_id {U U' : Opens E} (hU : U' ≤ U) :
    fiberMap μ p k (ContinuousLinearMap.id ℝ G₁) hU =
      ContinuousLinearMap.piMap fun _ ↦ Wkp.restrictL hU k := by
  ext1 w
  funext c
  simp [Matrix.one_apply]

/-- Almost everywhere on `U'`, the values of the components of the image of `w` under the constant
fibre map `L` are the matrix of `L` applied to the values of the components of `w`. -/
theorem value_fiberMap_ae (L : G₁ →L[ℝ] G₂) {U U' : Opens E} (hU : U' ≤ U)
    (w : Fin (finrank ℝ G₁) → Wkp μ U p k) :
    ∀ᵐ y ∂μ.restrict U', ∀ c, Wkp.value k (fiberMap μ p k L hU w c) y =
      (LinearMap.toMatrix (finBasis ℝ G₁) (finBasis ℝ G₂) L.toLinearMap).mulVec
        (fun a ↦ Wkp.value k (w a) y) c := by
  refine ae_all_iff.2 fun c ↦ ?_
  have hsmul (a : Fin (finrank ℝ G₁)) :=
    Lp.coeFn_smul (LinearMap.toMatrix (finBasis ℝ G₁) (finBasis ℝ G₂) L.toLinearMap c a)
      (Wkp.value k (Wkp.restrictL hU k (w a)))
  have hres (a : Fin (finrank ℝ G₁)) := Wkp.value_restrictL_ae hU k (w a)
  filter_upwards [Wkp.value_finsetSum_ae k Finset.univ fun a ↦
      LinearMap.toMatrix (finBasis ℝ G₁) (finBasis ℝ G₂) L.toLinearMap c a •
        Wkp.restrictL hU k (w a),
    ae_all_iff.2 hsmul, ae_all_iff.2 hres] with y hy hs hr
  rw [fiberMap_apply, hy, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Wkp.value_smul, hs a, Pi.smul_apply, hr a, smul_eq_mul]

/-- The constant fibre map `L` on the components of a tuple, in every chart. -/
def fiberMapData (L : G₁ →L[ℝ] G₂) {n : ℕ} {U U' : Fin n → Opens E}
    (hU : ∀ i, U' i ≤ U i) :
    (∀ (i : Fin n) (_ : Fin (finrank ℝ G₁)), Wkp μ (U i) p k) →L[ℝ]
      (∀ (i : Fin n) (_ : Fin (finrank ℝ G₂)), Wkp μ (U' i) p k) :=
  ContinuousLinearMap.piMap fun i ↦ fiberMap μ p k L (hU i)

/-- In chart `i`, the constant fibre map on tuples acts as `fiberMap` on the chart-`i` components.
-/
@[simp]
theorem fiberMapData_apply (L : G₁ →L[ℝ] G₂) {n : ℕ} {U U' : Fin n → Opens E}
    (hU : ∀ i, U' i ≤ U i) (w : ∀ (i : Fin n) (_ : Fin (finrank ℝ G₁)), Wkp μ (U i) p k)
    (i : Fin n) : fiberMapData μ p k L hU w i = fiberMap μ p k L (hU i) (w i) := by
  simp [fiberMapData]

variable {S₁ : Type*} [AddCommGroup S₁] [Module ℝ S₁] {S₂ : Type*} [AddCommGroup S₂]
  [Module ℝ S₂]

/-- If the chart-`i₂` components of `w₂` are obtained from the chart-`i₁` components of `w₁` by
the constant fibre map `L`, then the chart data of `w₂` are `L` applied to those of `w₁`. -/
theorem chartValueL_ae_of_eq_fiberMap {C₁ : SectionChartData E G₁ S₁}
    {C₂ : SectionChartData E G₂ S₂} (L : G₁ →L[ℝ] G₂) {i₁ : Fin C₁.n} {i₂ : Fin C₂.n}
    (hU : C₂.image i₂ ≤ C₁.image i₁) {w₁ : C₁.SobolevData μ p k} {w₂ : C₂.SobolevData μ p k}
    (hw : w₂ i₂ = fiberMap μ p k L hU (w₁ i₁)) :
    C₂.chartValueL μ p k i₂ w₂ =ᵐ[μ.restrict (C₂.image i₂)]
      fun y ↦ L (C₁.chartValueL μ p k i₁ w₁ y) := by
  filter_upwards [C₂.chartValueL_apply_ae μ p k i₂ w₂,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
      (C₁.chartValueL_apply_ae μ p k i₁ w₁),
    value_fiberMap_ae μ p k L hU (w₁ i₁)] with y h₂ h₁ hv
  rw [h₂, h₁, hw]
  simp_rw [hv]
  exact LinearMap.sum_toMatrix_mulVec_smul _ _ L.toLinearMap _

end FiberMap

end SectionChartData

end TauCeti
