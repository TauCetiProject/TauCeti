/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Orbit
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Right invariance of the convolutions over the floors

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`,
with floor measures `θ_l` and Heisenberg measures `η_l`. Let
`G_l = TauCeti.floorFixingSubgroup ϱ T l` be the fixer of the basis vectors of floor below `l` and
`Q_l` the group `TauCeti.partialUnitriangularSubgroup ϱ T l`. The convolution
`(η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η_l ∗ θ_l)` of the factors of the floors from `l` on is invariant under
right translation by `G_l` (`TauCeti.PlaceData.partialGroupMeasure_mconv_dirac`). For `l = 0` this
is the right invariance of the measure of the group.

A function on `G_b`, `b ≤ ϱ`, that is left invariant under `Q_{b+1} ∩ G_b` is a function of the
vector `σ⁻¹ f_b`, with `f_b` the frame vector of floor `b`. Its integral against `θ_b` is therefore
an integral over a quadric of floor `b`, whose measure `G_b` preserves.

## Main results

* `TauCeti.exists_measurable_comp_frameOrbitPoint`: a measurable function on `G`, left invariant
  under `Q_{b+1} ∩ G_b`, is on `G_b` a measurable function of `σ⁻¹ f_b`.
* `TauCeti.HyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem`: `G_b` preserves the quadric
  measures of floor `b`.
* `TauCeti.PlaceData.lintegral_mul_right_floorMeasure`: the integral against `θ_l` of a function
  that is left invariant under `Q_{l+1} ∩ G_l` is invariant under right translation by `G_l`.
* `TauCeti.PlaceData.partialGroupMeasure_mconv_dirac`: the convolution of the factors of the floors
  from `l` on is invariant under right translation by `G_l`.
* `TauCeti.PlaceData.isMulRightInvariant_groupMeasure`: the measure of the group is right invariant.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.exists_factor_orbitPoint`, and `grh/src/New/Spanning/Frames/Levels.lean`, declarations
`New.Floors.PlaceData.measurePreserving_mulVec_orbitPoint`,
`New.Floors.PlaceData.lintegral_floorMeasure_mul_right`,
`New.Floors.PlaceData.partialGroupMeasure_mconv_dirac` and
`New.Floors.PlaceData.isMulRightInvariant_groupMeasure`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal MeasureTheory

namespace TauCeti

/-! ### Functions of the orbit point -/

section Orbit

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {b : Fin (ϱ + 1)}

/-- If `σ, τ ∈ G_b` have the same orbit point `σ⁻¹ f_b = τ⁻¹ f_b`, then `σ τ⁻¹` lies in
`Q_{b+1}`. -/
theorem mul_inv_mem_of_frameOrbitPoint_eq {σ τ : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T b) (hτ : τ ∈ floorFixingSubgroup ϱ T b)
    (h : frameOrbitPoint b σ = frameOrbitPoint b τ) :
    σ * τ⁻¹ ∈ partialUnitriangularSubgroup ϱ T (b + 1) := by
  have hmem := mul_mem hσ (inv_mem hτ)
  have hfix := mulVec_single_one_eq_single_one_iff.1 <| show
      (((σ * τ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (besselFrame b) 1 =
          Pi.single (besselFrame b) 1 by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ← frameOrbitPoint_def, ← h,
      frameOrbitPoint_def, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]
  induction b using Fin.lastCases with
  | last =>
    rw [besselFrame_last] at hfix
    exact floorFixingSubgroup_le_partialUnitriangularSubgroup _
      (mem_floorFixingSubgroup_succ_of_apply_z hmem hfix)
  | cast a =>
    rw [besselFrame_castSucc] at hfix
    exact mem_partialUnitriangularSubgroup_succ_of_mem_floorFixingSubgroup hmem hfix

/-- A measurable function on the unitary group that is left invariant under `Q_{b+1} ∩ G_b` is, on
`G_b`, a measurable function of the orbit point `σ⁻¹ f_b`. -/
theorem exists_measurable_comp_frameOrbitPoint [TopologicalSpace R] [IsTopologicalRing R]
    [ContinuousStar R] [MeasurableSpace R] [PolishSpace R] [BorelSpace R] {Z : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {f : unitaryGroupOf (splitGram ϱ T) → Z} (hf : Measurable f)
    (h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (b + 1), t ∈ floorFixingSubgroup ϱ T b →
      ∀ g, f (t * g) = f g) :
    ∃ f₀ : (BesselIndex ϱ κ → R) → Z, Measurable f₀ ∧
      ∀ σ ∈ floorFixingSubgroup ϱ T b, f σ = f₀ (frameOrbitPoint b σ) := by
  have : PolishSpace (unitaryGroupOf (splitGram ϱ T)) :=
    (isClosed_unitaryGroupOf (splitGram ϱ T)).polishSpace
  have : StandardBorelSpace (floorFixingSubgroup ϱ T b) :=
    (isClosed_floorFixingSubgroup T b).measurableSet.standardBorel
  let π (σ : floorFixingSubgroup ϱ T b) : BesselIndex ϱ κ → R := frameOrbitPoint b σ.val
  have hπ : Measurable π := (measurable_frameOrbitPoint b).comp measurable_subtypeVal
  have h_factors : Function.FactorsThrough (fun σ : floorFixingSubgroup ϱ T b ↦ f σ.val) π :=
    fun σ τ h ↦ by
      simpa using h_inv _ (mul_inv_mem_of_frameOrbitPoint_eq σ.property τ.property h)
        (mul_mem σ.property (inv_mem τ.property)) τ.val
  obtain ⟨f₁, hf₁⟩ := (Function.factorsThrough_iff _).1 h_factors
  have h_meas : Measurable (f₁ ∘ π) := hf₁ ▸ hf.comp measurable_subtypeVal
  -- the range of `π` carries the quotient measurable structure, as the source is standard Borel
  rw [hπ.measurable_comp_iff_restrict] at h_meas
  obtain ⟨f₀, hf₀, hf₀₁⟩ := Measurable.exists_eq_measurable_comp h_meas
  exact ⟨f₀, hf₀, fun σ hσ ↦ (congrFun hf₁ ⟨σ, hσ⟩).trans
    (congrFun hf₀₁ ⟨frameOrbitPoint b σ, ⟨σ, hσ⟩, rfl⟩)⟩

end Orbit

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {P : HermitianPlace A} {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The fixer `G_b` of the basis vectors of floor below `b ≤ ϱ` preserves the quadric measures of
floor `b`, when `det T` is a unit of modulus `1`. -/
theorem HyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem (F : HyperbolicBasis T ι m) {b : ℕ}
    (hb : b ≤ ϱ) {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T b)
    (β : skewAdjoint A) :
    (F.floorQuadricMeasure P ϱ b β).map ((s : GL (BesselIndex ϱ κ) A).val *ᵥ ·) =
      F.floorQuadricMeasure P ϱ b β := by
  let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A := (s : GL (BesselIndex ϱ κ) A)
  let B := M.toBlock (b ≤ splitFloor ·) (b ≤ splitFloor ·)
  have hTu : IsUnit T := (isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit)
  -- the columns of `M` outside the block are those of `1`
  have hdet : M.det = B.det :=
    M.det_eq_det_submatrix_of_col_eq_one (Function.Embedding.subtype (b ≤ splitFloor ·))
      fun k hk i ↦ (mem_floorFixingSubgroup ϱ T).1 hs i k <|
        (splitFloor_lt_iff_besselFloor_lt hb k).1 <| not_le.1 fun h ↦ hk ⟨⟨k, h⟩, rfl⟩
  have hB : B.det ∈ unitary A :=
    hdet ▸ det_mem_unitary_of_mem_unitaryGroupOf (isUnit_splitGram ϱ hTu) s.property
  exact F.map_mulVec_floorQuadricMeasure P hb hu h_mod (Units.inv_mul _)
    ((Matrix.mul_assoc _ _ _).trans (unitaryGroupOf.conjTranspose_mul_mul_cancel s))
    (P.map_mulVec_floorVolume (u := Unitary.toUnits ⟨B.det, hB⟩)
      (fun i j ↦ apply_eq_zero_of_mem_floorFixingSubgroup_of_not_le hs) rfl
      (distribHaarChar_eq_one_of_mem_unitary hB)) β

namespace PlaceData

variable {hT : T.IsHermitian} (F : PlaceData P ϱ hT ι m) {l : ℕ}

/-- If `f` is left invariant under `Q_{l+1} ∩ G_l`, its integral against the measure `θ_l` of floor
`l` does not change under right translation by an element of `G_l`. -/
theorem lintegral_mul_right_floorMeasure {f : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞}
    (hf : Measurable f)
    (h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (l + 1), t ∈ floorFixingSubgroup ϱ T l →
      ∀ g, f (t * g) = f g)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l) :
    ∫⁻ x, f (x * s) ∂F.floorMeasure l = ∫⁻ x, f x ∂F.floorMeasure l := by
  rcases lt_trichotomy l (ϱ + 1) with hl | rfl | hl
  · -- on `G_l`, `f` is a function `f₀` of the orbit point, on which `s` acts by `s⁻¹`
    obtain ⟨b, rfl⟩ : ∃ b : Fin (ϱ + 1), (b : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    obtain ⟨f₀, hf₀, h_eq⟩ := exists_measurable_comp_frameOrbitPoint hf h_inv
    obtain ⟨u, hu, h_mod⟩ := F.exists_det_eq
    let M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A :=
      ((s⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A)
    have hM : Measurable (M *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
    have h_point (x : unitaryGroupOf (splitGram ϱ T)) :
        frameOrbitPoint b (x * s) = M *ᵥ frameOrbitPoint b x := by
      rw [frameOrbitPoint_def, frameOrbitPoint_def, _root_.mul_inv_rev, Subgroup.coe_mul,
        Units.val_mul, mulVec_mulVec]
    calc ∫⁻ x, f (x * s) ∂F.floorMeasure b
        = ∫⁻ x, f₀ (M *ᵥ frameOrbitPoint b x) ∂F.floorMeasure b :=
          lintegral_congr_ae <| (F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun x hx ↦ by
            dsimp only
            rw [h_eq _ (mul_mem hx hs), h_point]
      _ = ∫⁻ v, f₀ v ∂((F.floorMeasure b).map (frameOrbitPoint b)).map (M *ᵥ ·) := by
          rw [lintegral_map hf₀ hM]
          exact (lintegral_map (hf₀.comp hM) (measurable_frameOrbitPoint b)).symm
      _ = ∫⁻ x, f₀ (frameOrbitPoint b x) ∂F.floorMeasure b := by
          rw [F.map_frameOrbitPoint_floorMeasure,
            F.toHyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem b.is_le hu h_mod (inv_mem hs),
            ← F.map_frameOrbitPoint_floorMeasure, lintegral_map hf₀ (measurable_frameOrbitPoint b)]
      _ = ∫⁻ x, f x ∂F.floorMeasure b :=
          lintegral_congr_ae <| (F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun x hx ↦
            (h_eq x hx).symm
  · -- the last floor carries the right invariant measure of `H`
    rw [floorMeasure_succ_top, ← lintegral_map hf (measurable_mul_const s),
      F.map_mul_right_measureH s hs]
  · -- the group of a higher floor is trivial
    have h1 : s = 1 := Subgroup.mem_bot.1 (floorFixingSubgroup_eq_bot (T := T) hl ▸ hs)
    simp [h1]

/-- If `μ` is invariant under right translation by `G_{l+1}`, then `μ ∗ η_l` is invariant under
right translation by `Q_{l+1} ∩ G_l`, which is the product of `G_{l+1}` and the Heisenberg group of
floor `l`. -/
private theorem mconv_floorHeisenbergMeasureAt_mconv_dirac (hT : T.IsHermitian) (hTu : IsUnit T)
    {μ : Measure (unitaryGroupOf (splitGram ϱ T))} [SFinite μ]
    (hμ : ∀ γ ∈ floorFixingSubgroup ϱ T (l + 1), μ ∗ₘ .dirac γ = μ)
    {t : unitaryGroupOf (splitGram ϱ T)} (htQ : t ∈ partialUnitriangularSubgroup ϱ T (l + 1))
    (htG : t ∈ floorFixingSubgroup ϱ T l) :
    (μ ∗ₘ P.floorHeisenbergMeasureAt ϱ hT l) ∗ₘ .dirac t =
      μ ∗ₘ P.floorHeisenbergMeasureAt ϱ hT l := by
  let η := P.floorHeisenbergMeasureAt ϱ hT l
  obtain ⟨γ, hγ, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT htQ htG
  calc (μ ∗ₘ η) ∗ₘ .dirac (γ * ν) = μ ∗ₘ (η ∗ₘ .dirac γ) ∗ₘ .dirac ν := by
        simp only [← Measure.dirac_mconv_dirac, Measure.mconv_assoc]
    _ = (μ ∗ₘ .dirac γ) ∗ₘ (η ∗ₘ .dirac ν) := by
        rw [← P.dirac_mconv_floorHeisenbergMeasureAt_comm hT hTu l hγ]
        simp only [η, Measure.mconv_assoc]
    _ = μ ∗ₘ η := by rw [hμ γ hγ, P.floorHeisenbergMeasureAt_mconv_dirac hT l hν]

/-- **The convolution of the factors of the floors from `l` on is invariant under right translation
by `G_l`.** If the `i` floors from `l` on include all floors up to `ϱ + 1`, the convolution
`(η_{l+i-1} ∗ θ_{l+i-1}) ∗ ⋯ ∗ (η_l ∗ θ_l)` is invariant under right translation by the fixer `G_l`
of the basis vectors of floor below `l`. -/
theorem partialGroupMeasure_mconv_dirac {i : ℕ} (h : ϱ + 2 ≤ l + i)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l) :
    F.partialGroupMeasure l i ∗ₘ .dirac s = F.partialGroupMeasure l i := by
  induction i generalizing l s with
  | zero =>
    have h1 : s = 1 := Subgroup.mem_bot.1 (floorFixingSubgroup_eq_bot (T := T) h ▸ hs)
    rw [h1, Measure.mconv_dirac_one]
  | succ i ih =>
    obtain ⟨u, hu, -⟩ := F.exists_det_eq
    have hTu : IsUnit T := (isUnit_iff_isUnit_det T).2 (hu ▸ u.isUnit)
    let ρ := F.partialGroupMeasure (l + 1) i ∗ₘ P.floorHeisenbergMeasureAt ϱ hT l
    have h_split : F.partialGroupMeasure l (i + 1) = ρ ∗ₘ F.floorMeasure l := by
      simp only [ρ, partialGroupMeasure_def, descConv_succ, Measure.mconv_assoc]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    -- the average of `f` over `ρ` is left invariant under `Q_{l+1} ∩ G_l`
    let avg (y : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ := ∫⁻ x, f (x * y) ∂ρ
    have h_avg : Measurable avg := (hf.comp measurable_mul).lintegral_prod_left'
    have h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (l + 1), t ∈ floorFixingSubgroup ϱ T l →
        ∀ g, avg (t * g) = avg g := fun t htQ htG g ↦ by
      have h1 := Measure.lintegral_mconv_dirac (μ := ρ) (hf.comp (measurable_mul_const g)) t
      rw [mconv_floorHeisenbergMeasureAt_mconv_dirac hT hTu (fun γ hγ ↦ ih (by omega) hγ)
        htQ htG] at h1
      simpa only [avg, ← mul_assoc, Function.comp_apply] using h1.symm
    calc ∫⁻ x, f x ∂(F.partialGroupMeasure l (i + 1) ∗ₘ .dirac s)
        = ∫⁻ y, avg (y * s) ∂F.floorMeasure l := by
          rw [Measure.lintegral_mconv_dirac hf, h_split]
          refine (Measure.lintegral_mconv_symm
            (hf.comp (measurable_mul_const s)).aemeasurable).trans ?_
          simp only [avg, mul_assoc, Function.comp_apply]
      _ = ∫⁻ y, avg y ∂F.floorMeasure l := F.lintegral_mul_right_floorMeasure h_avg h_inv hs
      _ = ∫⁻ x, f x ∂F.partialGroupMeasure l (i + 1) := by
          rw [h_split, Measure.lintegral_mconv_symm hf.aemeasurable]

/-- The measure of the group is right invariant. -/
instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [← Measure.mconv_dirac, groupMeasure_eq_partialGroupMeasure]
    exact F.partialGroupMeasure_mconv_dirac (by omega) (by simp)

end PlaceData

end TauCeti
