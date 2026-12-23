/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralSubspace
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.ProjValMeasure

/-!
# Checks for the spectral types of multiplication operators

* Multiplication by `x` on `L²([0, 1])` has absolutely continuous type.
* Multiplication by `x` on `L²` of the Cantor measure has singular continuous type.
* On the direct sum of `ℓ²(ℝ)` and `L²(ℝ)`, realised as `L²` of a measure on `ℝ ⊕ ℝ`, multiplication
  by the real coordinate has every real number as an eigenvalue, and also an absolutely continuous
  part. So the projection onto its pure point subspace is not a spectral projection: a Borel set `B`
  with `P(B)` equal to it would contain every real number.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.Examples.MaximalMultiplication

/-- The diagonal measure of multiplication by `h` at the indicator of a set `s` is the image under
`h` of the restriction of the measure to `s`. -/
theorem spectralPVM_diag_indicatorConstLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : Measurable h)
    (hA : IsSelfAdjoint (Lp.maximalMultiplication (E := ℂ) 2 μ fun x ↦ (h x : ℂ))) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ((Lp.maximalMultiplication (E := ℂ) 2 μ fun x ↦ (h x : ℂ)).spectralPVM hA).diag
      (indicatorConstLp 2 hs hμs (1 : ℂ)) = (μ.restrict s).map h := by
  rw [Lp.spectralPVM_maximalMultiplication_diag hh, ← withDensity_indicator_one hs]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ))] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-! ### Operators of a single type -/

/-- Multiplication by `x` on `L²([0, 1])` has absolutely continuous type. -/
theorem acSubspace_multiplication_Icc
    (hA : IsSelfAdjoint (Lp.maximalMultiplication (E := ℂ) 2 (volume.restrict (Icc (0 : ℝ) 1))
      fun x ↦ (x : ℂ))) :
    ((Lp.maximalMultiplication (E := ℂ) 2 (volume.restrict (Icc (0 : ℝ) 1))
      fun x ↦ (x : ℂ)).spectralPVM hA).acSubspace volume = ⊤ :=
  Lp.acSubspace_spectralPVM_maximalMultiplication_eq_top (h := id) measurable_id hA
    (by simpa using Measure.restrict_le_self.absolutelyContinuous)

/-- Multiplication by `x` on `L²` of the Cantor measure has singular continuous type. -/
theorem scSubspace_multiplication_cantor
    (hA : IsSelfAdjoint (Lp.maximalMultiplication (E := ℂ) 2 cantorStieltjesFunction.measure
      fun x ↦ (x : ℂ))) :
    ((Lp.maximalMultiplication (E := ℂ) 2 cantorStieltjesFunction.measure
      fun x ↦ (x : ℂ)).spectralPVM hA).scSubspace volume = ⊤ := by
  have : NullSingletonClass (cantorStieltjesFunction.measure.map id) := by
    rw [Measure.map_id]
    infer_instance
  exact Lp.scSubspace_spectralPVM_maximalMultiplication_eq_top (h := id) measurable_id hA
    (by simpa using mutuallySingular_cantorStieltjesFunction_measure_volume)

/-! ### A pure point projection that is not a spectral projection -/

/-- The measure on `ℝ ⊕ ℝ` that is the counting measure on the first copy of `ℝ` and Lebesgue
measure on the second. Its `L²` space is the direct sum of `ℓ²(ℝ)` and `L²(ℝ)`. -/
def countAddVolume : Measure (ℝ ⊕ ℝ) :=
  Measure.count.map Sum.inl + volume.map Sum.inr

/-- Both copies of `ℝ` map to `ℝ` by the identity. -/
def coordinate : ℝ ⊕ ℝ → ℝ := Sum.elim id id

/-- The coordinate is measurable. -/
theorem measurable_coordinate : Measurable coordinate :=
  measurable_id.sumElim measurable_id

private theorem countAddVolume_apply {s : Set (ℝ ⊕ ℝ)} (hs : MeasurableSet s) :
    countAddVolume s = Measure.count (Sum.inl ⁻¹' s) + volume (Sum.inr ⁻¹' s) := by
  rw [countAddVolume, add_apply, Measure.map_apply measurable_inl hs,
    Measure.map_apply measurable_inr hs]

private theorem measurableSet_singleton_inl (t : ℝ) : MeasurableSet {(Sum.inl t : ℝ ⊕ ℝ)} := by
  simpa using (measurableSet_singleton t).inl_image (β := ℝ)

private theorem countAddVolume_singleton (t : ℝ) : countAddVolume {Sum.inl t} = 1 := by
  rw [countAddVolume_apply (measurableSet_singleton_inl t),
    show (Sum.inl ⁻¹' {Sum.inl t} : Set ℝ) = {t} by ext; simp,
    show (Sum.inr ⁻¹' {Sum.inl t} : Set ℝ) = ∅ by ext; simp]
  simp

/-- The measurable set of the points of the second copy of `ℝ` with coordinate in `[0, 1]`. -/
private theorem measurableSet_inr_Icc : MeasurableSet (Sum.inr '' Icc 0 1 : Set (ℝ ⊕ ℝ)) :=
  measurableSet_Icc.inr_image

private theorem countAddVolume_inr_inter (s : Set ℝ) (hs : MeasurableSet s) :
    countAddVolume (coordinate ⁻¹' s ∩ Sum.inr '' Icc 0 1) = volume (s ∩ Icc 0 1) := by
  rw [countAddVolume_apply ((measurable_coordinate hs).inter measurableSet_inr_Icc),
    show (Sum.inl ⁻¹' (coordinate ⁻¹' s ∩ Sum.inr '' Icc 0 1) : Set ℝ) = ∅ by ext; simp,
    show (Sum.inr ⁻¹' (coordinate ⁻¹' s ∩ Sum.inr '' Icc 0 1) : Set ℝ) = s ∩ Icc 0 1 by
      ext
      simp [coordinate]]
  simp

private theorem countAddVolume_inr_Icc : countAddVolume (Sum.inr '' Icc 0 1) = 1 := by
  simpa using countAddVolume_inr_inter univ .univ

variable (hA : IsSelfAdjoint (Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
  fun x ↦ (coordinate x : ℂ)))

/-- Every real number is an atom of the spectral measure of multiplication by the coordinate. -/
theorem spectralPVM_singleton_ne_zero (t : ℝ) :
    ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA).proj {t} (measurableSet_singleton t) ≠ 0 := by
  intro h
  have hfin : countAddVolume {Sum.inl t} ≠ ∞ := by simp [countAddVolume_singleton]
  have h₀ := (ProjValMeasure.diag_apply_eq_zero_iff _ (measurableSet_singleton t)
    (indicatorConstLp 2 (measurableSet_singleton_inl t) hfin (1 : ℂ))).2 (by rw [h]; rfl)
  rw [spectralPVM_diag_indicatorConstLp measurable_coordinate,
    Measure.map_apply measurable_coordinate (measurableSet_singleton t),
    Measure.restrict_apply (measurable_coordinate (measurableSet_singleton t)),
    inter_eq_right.2 (by simp [coordinate]), countAddVolume_singleton] at h₀
  exact one_ne_zero h₀

/-- Not every vector is of pure point type for multiplication by the coordinate. -/
theorem ppSubspace_ne_top :
    ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA).ppSubspace ≠ ⊤ := by
  intro h
  have hfin : countAddVolume (Sum.inr '' Icc 0 1) ≠ ∞ := by simp [countAddVolume_inr_Icc]
  let u := indicatorConstLp 2 measurableSet_inr_Icc hfin (1 : ℂ)
  have hdiag : ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA).diag u = volume.restrict (Icc 0 1) := by
    rw [spectralPVM_diag_indicatorConstLp measurable_coordinate]
    ext s hs
    rw [Measure.map_apply measurable_coordinate hs,
      Measure.restrict_apply (measurable_coordinate hs), countAddVolume_inr_inter s hs,
      Measure.restrict_apply hs]
  have hac := ProjValMeasure.isOrtho_ppSubspace_acSubspace
    ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA) volume
  rw [h, Submodule.isOrtho_top_left] at hac
  have hu : u ∈ ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA).acSubspace volume := by
    rw [ProjValMeasure.mem_acSubspace_iff, hdiag]
    exact Measure.restrict_le_self.absolutelyContinuous
  rw [hac, Submodule.mem_bot] at hu
  rw [hu, ProjValMeasure.diag_zero] at hdiag
  simpa using congrArg (· univ) hdiag

/-- The projection onto the pure point subspace of multiplication by the coordinate is not a
spectral projection of the operator. -/
theorem range_spectralPVM_proj_ne_ppSubspace {B : Set ℝ} (hB : MeasurableSet B) :
    (((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
      fun x ↦ (coordinate x : ℂ)).spectralPVM hA).proj B hB).range ≠
      ((Lp.maximalMultiplication (E := ℂ) 2 countAddVolume
        fun x ↦ (coordinate x : ℂ)).spectralPVM hA).ppSubspace := by
  intro h
  obtain rfl : B = univ := eq_univ_of_forall fun t ↦
    ProjValMeasure.mem_of_range_proj_eq_ppSubspace _ h (spectralPVM_singleton_ne_zero hA t)
  refine ppSubspace_ne_top hA (h ▸ ?_)
  rw [ProjValMeasure.proj_univ]
  exact LinearMap.range_id

end TauCeti.Examples.MaximalMultiplication
