/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Orbit
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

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
* `TauCeti.PlaceData.lintegral_mul_right_floorMeasure`: the integral against `θ_l` of a function
  that is left invariant under `Q_{l+1} ∩ G_l` is invariant under right translation by `G_l`.
* `TauCeti.PlaceData.lintegral_mul_right_floorMeasure_of_mem_partialUnitriangularSubgroup`: for a
  subgroup `S ⊇ G_l`, the integral against `θ_l` of a function that is left invariant under
  `Q_{l+1} ∩ S` is invariant under right translation by `Q_l ∩ S`.
* `TauCeti.PlaceData.measurePreserving_mulVec_frameOrbitPoint`: for `t ∈ G_b`, the map
  `σ ↦ t σ⁻¹ f_b` carries `θ_b` to the quadric measure of floor `b`.
* `TauCeti.PlaceData.partialGroupMeasure_mconv_dirac`: the convolution of the factors of the floors
  from `l` on is invariant under right translation by `G_l`.
* `TauCeti.PlaceData.isMulRightInvariant_groupMeasure`: the measure of the group is right invariant.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration
`New.Floors.exists_factor_orbitPoint`, and `grh/src/New/Spanning/Frames/Levels.lean`, declarations
`New.Floors.PlaceData.measurePreserving_mulVec_orbitPoint`,
`New.Floors.PlaceData.lintegral_floorMeasure_mul_right` (both the restricted form and the form
for a subgroup `S`),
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

/-- A measurable function on the unitary group that is left invariant under `Q_{b+1} ∩ G_b` is, on
`G_b`, a measurable function of the orbit point `σ⁻¹ f_b`. -/
theorem exists_measurable_comp_frameOrbitPoint [TopologicalSpace R] [IsTopologicalRing R]
    [ContinuousStar R] [MeasurableSpace R] [PolishSpace R] [BorelSpace R] {Z : Type*}
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {f : unitaryGroupOf (splitGram ϱ T) → Z} (hf : Measurable f)
    (h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (b + 1), t ∈ floorFixingSubgroup ϱ T b →
      ∀ g ∈ floorFixingSubgroup ϱ T b, f (t * g) = f g) :
    ∃ f₀ : (BesselIndex ϱ κ → R) → Z, Measurable f₀ ∧
      ∀ σ ∈ floorFixingSubgroup ϱ T b, f σ = f₀ (frameOrbitPoint b σ) := by
  have : StandardBorelSpace (floorFixingSubgroup ϱ T b) :=
    (isClosed_floorFixingSubgroup T b).measurableSet.standardBorel
  let π (σ : floorFixingSubgroup ϱ T b) : BesselIndex ϱ κ → R := frameOrbitPoint b σ.val
  have hπ : Measurable π := (measurable_frameOrbitPoint b).comp measurable_subtypeVal
  have h_factors : Function.FactorsThrough (fun σ : floorFixingSubgroup ϱ T b ↦ f σ.val) π :=
    fun σ τ h ↦ by
      simpa using h_inv _
        (mul_inv_mem_partialUnitriangularSubgroup_succ_of_frameOrbitPoint_eq σ.property τ.property
          h)
        (mul_mem σ.property (inv_mem τ.property)) τ.val τ.property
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

namespace PlaceData

variable {hT : T.IsHermitian} (F : PlaceData P ϱ hT ι m) {l : ℕ}

/-- If `f` is left invariant under `Q_{l+1} ∩ G_l`, its integral against the measure `θ_l` of floor
`l` does not change under right translation by an element of `G_l`. -/
theorem lintegral_mul_right_floorMeasure {f : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞}
    (hf : Measurable f)
    (h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (l + 1), t ∈ floorFixingSubgroup ϱ T l →
      ∀ g ∈ floorFixingSubgroup ϱ T l, f (t * g) = f g)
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
    calc ∫⁻ x, f (x * s) ∂F.floorMeasure b
        = ∫⁻ x, f₀ (M *ᵥ frameOrbitPoint b x) ∂F.floorMeasure b :=
          lintegral_congr_ae <| (F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun x hx ↦ by
            dsimp only
            rw [h_eq _ (mul_mem hx hs), frameOrbitPoint_mul]
      _ = ∫⁻ v, f₀ v ∂((F.floorMeasure b).map (frameOrbitPoint b)).map (M *ᵥ ·) := by
          rw [lintegral_map hf₀ hM]
          exact (lintegral_map (hf₀.comp hM) (measurable_frameOrbitPoint b)).symm
      _ = ∫⁻ x, f₀ (frameOrbitPoint b x) ∂F.floorMeasure b := by
          rw [F.map_frameOrbitPoint_floorMeasure,
            F.toHyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem_floorFixingSubgroup P
              b.is_le hu h_mod
              (inv_mem hs),
            ← F.map_frameOrbitPoint_floorMeasure,
            lintegral_map hf₀ (measurable_frameOrbitPoint b)]
      _ = ∫⁻ x, f x ∂F.floorMeasure b :=
          lintegral_congr_ae <| (F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun x hx ↦
            (h_eq x hx).symm
  · -- the last floor carries the right invariant measure of `H`
    rw [floorMeasure_succ_top, ← lintegral_map hf (measurable_mul_const s),
      F.map_mul_right_measureH s hs]
  · -- the group of a higher floor is trivial
    have h1 : s = 1 := Subgroup.mem_bot.1 (floorFixingSubgroup_eq_bot (T := T) hl ▸ hs)
    simp [h1]

/-- **Translating the orbit point.** For `t ∈ G_b`, the map `σ ↦ t σ⁻¹ f_b` carries the measure
`θ_b` of floor `b` to the quadric measure of floor `b`, the one of the quadric
`h(y, y) = h(f_b, f_b)` in `V_b`. -/
theorem measurePreserving_mulVec_frameOrbitPoint (b : Fin (ϱ + 1))
    {t : unitaryGroupOf (splitGram ϱ T)} (ht : t ∈ floorFixingSubgroup ϱ T b) :
    MeasurePreserving (fun σ ↦ (t : GL (BesselIndex ϱ κ) A).val *ᵥ frameOrbitPoint b σ)
      (F.floorMeasure b) (F.floorQuadricMeasure P ϱ b (P.frameSkew hT b)) := by
  obtain ⟨u, hu, h_mod⟩ := F.exists_det_eq
  have hM : MeasurePreserving ((t : GL (BesselIndex ϱ κ) A).val *ᵥ ·)
      (F.floorQuadricMeasure P ϱ b (P.frameSkew hT b))
      (F.floorQuadricMeasure P ϱ b (P.frameSkew hT b)) :=
    ⟨(continuous_const.matrix_mulVec continuous_id).measurable,
      F.toHyperbolicBasis.map_mulVec_floorQuadricMeasure_of_mem_floorFixingSubgroup P b.is_le hu
        h_mod ht _⟩
  exact hM.comp ⟨measurable_frameOrbitPoint b, F.map_frameOrbitPoint_floorMeasure b⟩

/-- Let `S` be a subgroup containing `G_l`. If `f` is left invariant under `Q_{l+1} ∩ S`, its
integral against the measure `θ_l` of floor `l` does not change under right translation by an
element of `Q_l ∩ S`. -/
theorem lintegral_mul_right_floorMeasure_of_mem_partialUnitriangularSubgroup
    {S : Subgroup (unitaryGroupOf (splitGram ϱ T))} (hS : floorFixingSubgroup ϱ T l ≤ S)
    {f : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞} (hf : Measurable f)
    (h_inv : ∀ t ∈ partialUnitriangularSubgroup ϱ T (l + 1), t ∈ S → ∀ g, f (t * g) = f g)
    {s : unitaryGroupOf (splitGram ϱ T)} (hsQ : s ∈ partialUnitriangularSubgroup ϱ T l)
    (hsS : s ∈ S) :
    ∫⁻ x, f (x * s) ∂F.floorMeasure l = ∫⁻ x, f x ∂F.floorMeasure l := by
  obtain ⟨γ, hγ, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hsQ
  have hνS : ν ∈ S := (Subgroup.mul_mem_cancel_left _ (hS hγ)).1 hsS
  -- the factor `ν` drops out: `x γ ν = ((x γ) ν (x γ)⁻¹) x γ`, and `f` is invariant under the
  -- conjugate, which lies in `𝒩_{<l} ⊆ Q_{l+1}` and in `S`
  have h_drop : ∀ᵐ x ∂F.floorMeasure l, f (x * (γ * ν)) = f (x * γ) :=
    (F.ae_floorMeasure_mem_floorFixingSubgroup l).mono fun x hx ↦ by
      have hxγ := mul_mem hx hγ
      have h_conj := conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hxγ hν
      calc f (x * (γ * ν)) = f (x * γ * ν * (x * γ)⁻¹ * (x * γ)) := by group
        _ = f (x * γ) := h_inv _ (unipotentBelow_le_partialUnitriangularSubgroup _ _ h_conj)
            (mul_mem (mul_mem (hS hxγ) hνS) (inv_mem (hS hxγ))) _
  rw [lintegral_congr_ae h_drop]
  exact F.lintegral_mul_right_floorMeasure hf (fun t htQ htG g _ ↦ h_inv t htQ (hS htG) g) hγ

/-- If `μ` is invariant under right translation by `G_{l+1}`, then `μ ∗ η_l` is invariant under
right translation by `Q_{l+1} ∩ G_l`, which is the product of `G_{l+1}` and the Heisenberg group of
floor `l`. -/
private theorem mconv_floorHeisenbergMeasureAt_mconv_dirac (hT : T.IsHermitian) (hTu : IsUnit T)
    {μ : Measure (unitaryGroupOf (splitGram ϱ T))}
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
      rw [mconv_floorHeisenbergMeasureAt_mconv_dirac hT F.isUnit (fun γ hγ ↦ ih (by omega) hγ)
        htQ htG] at h1
      simpa only [avg, ← mul_assoc, Function.comp_apply] using h1.symm
    calc ∫⁻ x, f x ∂(F.partialGroupMeasure l (i + 1) ∗ₘ .dirac s)
        = ∫⁻ y, avg (y * s) ∂F.floorMeasure l := by
          rw [Measure.lintegral_mconv_dirac hf, h_split]
          refine (Measure.lintegral_mconv_symm
            (hf.comp (measurable_mul_const s)).aemeasurable).trans ?_
          simp only [avg, mul_assoc, Function.comp_apply]
      _ = ∫⁻ y, avg y ∂F.floorMeasure l :=
          F.lintegral_mul_right_floorMeasure h_avg (fun t htQ htG g _ ↦ h_inv t htQ htG g) hs
      _ = ∫⁻ x, f x ∂F.partialGroupMeasure l (i + 1) := by
          rw [h_split, Measure.lintegral_mconv_symm hf.aemeasurable]

/-- The measure of the group is right invariant. -/
instance isMulRightInvariant_groupMeasure : F.groupMeasure.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [← Measure.mconv_dirac, groupMeasure_eq_partialGroupMeasure]
    exact F.partialGroupMeasure_mconv_dirac (by omega) (by simp)

end PlaceData

end TauCeti
