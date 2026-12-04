/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Mass
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Normalization and degenerate cases for simplex volume

Injective simplices have one preimage at each point of their image. In particular,
a zero-simplex has normalized volume one. Constant simplices of positive degree
have volume zero because singletons are null for positive-dimensional Hausdorff measure.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set
open scoped Simplicial ENNReal

universe u

namespace TauCeti.TopCat

open _root_.TopCat TauCeti.Convexity.StdSimplex

variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ}

/-- For an injective simplex, volume with multiplicity is the measure of its image. -/
theorem lipschitzSimplexVolume_eq_measure_range_of_injective (σ : LipschitzSingularSimplex Y n)
    (hσ : Function.Injective ((of Y).toSSetObjEquiv _ σ.val)) :
    lipschitzSimplexVolume σ = μHE[n] (range ((of Y).toSSetObjEquiv _ σ.val)) := by
  classical
  let f := (of Y).toSSetObjEquiv _ σ.val
  have he (y : Y) : ((f ⁻¹' {y}).encard : ℝ≥0∞) = (range f).indicator 1 y := by
    by_cases hy : y ∈ range f
    · obtain ⟨x, rfl⟩ := hy
      have hpre : f ⁻¹' {f x} = {x} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff]
        exact hσ.eq_iff
      rw [hpre, encard_singleton, ENat.toENNReal_one, indicator_of_mem (mem_range_self _)]
      rfl
    · have hpre : f ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ hy ⟨x, hx⟩
      rw [hpre, encard_empty, ENat.toENNReal_zero, indicator_of_notMem hy]
  rw [lipschitzSimplexVolume_def]
  -- Use the local name for the simplex map in the multiplicity formula.
  change (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n]) = μHE[n] (range f)
  simp_rw [he]
  exact lintegral_indicator_one (isCompact_range f.continuous).measurableSet

/-- Every zero-simplex has volume one under normalized Hausdorff measure. -/
@[simp]
theorem lipschitzSimplexVolume_zero_dim (σ : LipschitzSingularSimplex Y 0) :
    lipschitzSimplexVolume σ = 1 := by
  let f := (of Y).toSSetObjEquiv _ σ.val
  have hf : Function.Injective f := fun _ _ _ ↦ Subsingleton.elim _ _
  rw [lipschitzSimplexVolume_eq_measure_range_of_injective σ hf]
  have he : range f = {f default} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [Subsingleton.elim x default]
      exact mem_singleton _
    · rintro rfl
      exact mem_range_self _
  rw [he, TauCeti.euclideanHausdorffMeasure_zero_apply, encard_singleton, ENat.toENNReal_one]

/-- A simplex that is constant has volume zero in every positive degree. -/
theorem lipschitzSimplexVolume_eq_zero_of_constant (σ : LipschitzSingularSimplex Y n)
    (hn : 0 < n) (y₀ : Y) (hσ : ∀ x, (of Y).toSSetObjEquiv _ σ.val x = y₀) :
    lipschitzSimplexVolume σ = 0 := by
  let f := (of Y).toSSetObjEquiv _ σ.val
  have hnull : μHE[n] ({y₀} : Set Y) = 0 := by
    let : NullSingletonClass (μH[(n : ℝ)] : Measure Y) :=
      Measure.nullSingletonClass_hausdorff Y (Nat.cast_pos.2 hn)
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]
  rw [lipschitzSimplexVolume_def]
  calc
    _ = ∫⁻ _ : Y, 0 ∂μHE[n] := by
      apply lintegral_congr_ae
      have haway : ∀ᵐ y ∂μHE[n], y ∉ ({y₀} : Set Y) := compl_mem_ae_iff.2 hnull
      filter_upwards [haway] with y hy
      have he : f ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ by
        have hxy : f x = y := hx
        exact hy (mem_singleton_iff.2 (hxy.symm.trans (hσ x)))
      -- Read the preimage using the local name for the simplex map.
      change ((f ⁻¹' {y}).encard : ℝ≥0∞) = 0
      rw [he, encard_empty, ENat.toENNReal_zero]
    _ = _ := lintegral_zero

/-- Degree-zero mass sums the absolute values of the integer coefficients. -/
theorem lipschitzSingularChainMass_zero_dim (c : (lipschitzSingularChainComplex Y).X 0) :
    lipschitzSingularChainMass c =
      (lipschitzSingularChainCoefficients c).sum fun _ a ↦ (a.natAbs : ℝ≥0∞) := by
  rw [lipschitzSingularChainMass_def]
  simp only [lipschitzSimplexVolume_zero_dim, mul_one]

/-- At any target point a constant one-simplex represents a nonzero integral cycle
of mass zero. -/
theorem exists_ne_zero_lipschitzSingularChainMass_zero_cycle (y : Y) :
    ∃ c : (lipschitzSingularChainComplex Y).X 1, c ≠ 0 ∧
      (lipschitzSingularChainComplex Y).d 1 0 c = 0 ∧ lipschitzSingularChainMass c = 0 := by
  let X := of Y
  let f : C(StdSimplex ℝ (Fin 2), Y) := ContinuousMap.const _ y
  let σ₀ := (X.toSSetObjEquiv (.op ⦋1⦌)).symm f
  let σ : LipschitzSingularSimplex Y 1 := ⟨σ₀, by
    rw [mem_lipschitzSingularSubcomplex_iff, Equiv.apply_symm_apply]
    exact lipschitzWeights_iff.2 ⟨0, lipschitzWithWeights_iff.2 fun _ _ ↦ by simp [f]⟩⟩
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let c : (lipschitzSingularChainComplex Y).X 1 :=
    L.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up (1 : ℤ))
  have hc : lipschitzSingularChainCoefficients c = Finsupp.single σ 1 :=
    lipschitzSingularChainCoefficients_ι σ 1
  have hv : lipschitzSimplexVolume σ = 0 := by
    refine lipschitzSimplexVolume_eq_zero_of_constant σ (by decide) y fun x ↦ ?_
    -- The underlying singular simplex is the image of the constant continuous map.
    change X.toSSetObjEquiv _ σ₀ x = y
    rw [Equiv.apply_symm_apply]
    rfl
  have hface (i : Fin 2) : ((L.δ i σ).val) =
      (X.toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ y) :=
    by
      -- The Lipschitz subcomplex inherits its face maps from the singular simplicial set.
      change (toSSet.obj X).δ i σ₀ =
        (X.toSSetObjEquiv (.op ⦋0⦌)).symm (ContinuousMap.const _ y)
      exact TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq (X := X) (n := 0) f i
        (ContinuousMap.const _ y) (fun _ ↦ rfl)
  have hd : L.δ (0 : Fin 2) σ = L.δ (1 : Fin 2) σ :=
    Subtype.ext ((hface 0).trans (hface 1).symm)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at hc
    exact one_ne_zero (Finsupp.single_eq_zero.1 hc.symm)
  · have h : L.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ ≫
        (L.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 1 0 = 0 := by
      rw [SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two, hd]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
        add_neg_cancel]
    have he := congrArg (fun k ↦ k (ULift.up (1 : ℤ))) h
    rw [ConcreteCategory.comp_apply] at he
    exact he
  · rw [lipschitzSingularChainMass_def, hc, Finsupp.sum_single_index (by simp), hv, mul_zero]

/-- A point chain has mass one. -/
@[simp] theorem lipschitzSingularChainMass_lipschitzPointChain (y : Y) :
    lipschitzSingularChainMass (lipschitzPointChain y) = 1 := by
  rw [lipschitzPointChain_def, lipschitzSingularChainMass_ι, lipschitzSimplexVolume_zero_dim]
  norm_num

/-- Every nonzero Lipschitz zero-chain has mass at least one. -/
theorem one_le_lipschitzSingularChainMass_zero_dim_of_ne_zero
    {c : (lipschitzSingularChainComplex Y).X 0} (hc : c ≠ 0) :
    1 ≤ lipschitzSingularChainMass c := by
  classical
  let a := lipschitzSingularChainCoefficients c
  have ha : a ≠ 0 := fun h ↦ hc (lipschitzSingularChainCoefficients.injective
    (h.trans (map_zero lipschitzSingularChainCoefficients).symm))
  obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hpos : 0 < (a σ).natAbs := Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hσ)
  rw [lipschitzSingularChainMass_zero_dim]
  -- A positive natural coefficient contributes at least one to the extended-real mass.
  have hterm : (1 : ℝ≥0∞) ≤ ((a σ).natAbs : ℝ≥0∞) := by exact_mod_cast hpos
  exact hterm.trans
    (Finset.single_le_sum (f := fun i ↦ ((a i).natAbs : ℝ≥0∞)) (fun _ _ ↦ zero_le) hσ)

end TauCeti.TopCat
