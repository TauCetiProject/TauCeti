/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.DepthWeight
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge.Volume
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Invariance
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Orbit
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# Masses on the floors for a gauge

Let `F` be a place datum with a gauge `Γ` of loss `Λ`. The mass of a function on floor `b`
(`TauCeti.PlaceData.FloorMassLe`) is an integral over the group `H_b` of the elements that fix the
basis vectors of floor below `b`. If the function is bounded by a function of the frame vector
`σ⁻¹ f_b`, the mass is at most an integral over the vectors of size `7` of a quadric. This bounds
the mass of `1`, and the mass of the power `depth_a^s` of the depth, `s = volumeExponent ϱ ι m`.

## Main results

* `TauCeti.PlaceData.Gauge.floorMassLe_of_frameOrbitPoint`: masses from the frame vectors.
* `TauCeti.PlaceData.Gauge.floorMassLe_one_of_le`, `TauCeti.PlaceData.Gauge.floorMassLe_one`: the
  mass of `1`.
* `TauCeti.PlaceData.Gauge.floorMassLe_depth_pow`: **deep vectors are rare**, the mass of
  `depth_a^s` on floor `a` is at most `Λ^{10⁴ (ϱ + 1)}`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), files
`src/New/Spanning/Frames/QuadricPlancherel.lean` (`New.Floors.Gauge.floorMassLe_of_chart`,
`New.Floors.Gauge.floorMassLe_one_of_le`, `New.Floors.Gauge.floorMassLe_one`) and
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.Gauge.floorMassLe_depth_pow`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {j : ℕ}
  {b : Fin (ϱ + 1)}

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

namespace Gauge

/-- **Masses on a floor from the orbit of a frame vector.** Let `f` be measurable and depend only on
the coset `Q_{b+1} g`. Suppose that for every `g` in the box there is a measurable `Ψ` with
`f (σ g) ≤ Ψ (σ⁻¹ f_b)` for all `σ ∈ H_b`, whose integral over the vectors of size `7` of the
quadric of `f_b` is at most `C`. Then the mass of `f` on floor `b` is at most `C`. -/
theorem floorMassLe_of_frameOrbitPoint {f : unitaryGroupOf (splitGram ϱ T) → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : Measurable f)
    (hf_inv : ∀ ξ ∈ partialUnitriangularSubgroup ϱ T (b + 1), ∀ g, f (ξ * g) = f g)
    (h_chart : ∀ g ∈ F.box, ∃ Ψ : (BesselIndex ϱ κ → A) → ℝ≥0∞, Measurable Ψ ∧
      ∫⁻ v in Γ.vecsOfSize 7, Ψ v ∂F.floorQuadricMeasure P ϱ b (P.frameSkew hT b) ≤ C ∧
      ∀ σ ∈ floorFixingSubgroup ϱ T b, f (σ * g) ≤ Ψ (frameOrbitPoint b σ)) :
    F.FloorMassLe b f C := by
  refine floorMassLe_iff.2 fun g ↦ ?_
  have h_near_meas : MeasurableSet {z | IsFloorNear F.box (b + 1) z} :=
    (isClosed_setOf_isFloorNear F.isCompact_box _).measurableSet
  let Φ := {z | IsFloorNear F.box (b + 1) z}.indicator f
  have hΦ : Measurable Φ := hf.indicator h_near_meas
  refine (lintegral_indicator (measurable_mul_const g h_near_meas) _).ge.trans ?_
  have h_ind (σ : unitaryGroupOf (splitGram ϱ T)) :
      ((· * g) ⁻¹' {z | IsFloorNear F.box (b + 1) z}).indicator (fun σ ↦ f (σ * g)) σ =
        Φ (σ * g) :=
    Set.indicator_comp_right (· * g)
  refine (lintegral_congr h_ind).trans_le ?_
  by_cases h : IsFloorNear F.box b g
  swap
  · have h_zero : ∀ᵐ σ ∂F.floorMeasure b, Φ (σ * g) = 0 :=
      (F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun σ hσ ↦
        Set.indicator_of_notMem (fun h' : IsFloorNear F.box (b + 1) (σ * g) ↦
          h (h'.of_floorFixingSubgroup_mul hσ (Nat.le_succ _))) _
    simp [lintegral_congr_ae h_zero]
  obtain ⟨ξ, hξ, h_box⟩ := isFloorNear_iff.1 h
  obtain ⟨γ, hγ, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hξ
  obtain ⟨Ψ, hΨ_meas, hΨ_int, hΨ_le⟩ := h_chart _ h_box
  have hΦ_inv : ∀ ξ ∈ partialUnitriangularSubgroup ϱ T (b + 1), ∀ z, Φ (ξ * z) = Φ z := by
    intro ξ hξ z
    have h_iff : ξ * z ∈ {z | IsFloorNear F.box (b + 1) z} ↔
        z ∈ {z | IsFloorNear F.box (b + 1) z} :=
      isFloorNear_mul_iff hξ
    dsimp only [Φ]
    by_cases hz : z ∈ {z | IsFloorNear F.box (b + 1) z}
    · rw [Set.indicator_of_mem (h_iff.2 hz), Set.indicator_of_mem hz, hf_inv ξ hξ]
    · rw [Set.indicator_of_notMem (mt h_iff.1 hz), Set.indicator_of_notMem hz]
  calc ∫⁻ σ, Φ (σ * g) ∂F.floorMeasure b
    _ = ∫⁻ σ, Φ (σ * (ν * g)) ∂F.floorMeasure b := by
      -- `H_b` normalises `𝒩_{<b}`, which lies in `Q_{b+1}`
      refine lintegral_congr_ae ((F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun σ hσ ↦ ?_)
      have := hΦ_inv _ (unipotentBelow_le_partialUnitriangularSubgroup _ _
        (conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ hν)) (σ * g)
      simpa [mul_assoc] using this.symm
    _ = ∫⁻ σ, Φ (σ * γ * (ν * g)) ∂F.floorMeasure b :=
      (F.lintegral_mul_right_floorMeasure (f := fun σ ↦ Φ (σ * (ν * g)))
        (hΦ.comp (measurable_mul_const _)) (fun t ht _ σ _ ↦ by
          simpa only [mul_assoc] using hΦ_inv t ht (σ * (ν * g))) hγ).symm
    _ ≤ ∫⁻ σ, (Γ.vecsOfSize 7).indicator Ψ (frameOrbitPoint b σ) ∂F.floorMeasure b := by
      refine lintegral_mono_ae ((F.ae_floorMeasure_mem_floorFixingSubgroup b).mono fun σ hσ ↦ ?_)
      rw [mul_assoc, ← mul_assoc γ]
      refine Set.indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
      rw [Set.indicator_of_mem (Γ.frameOrbitPoint_mem_vecsOfSize hσ
        (Γ.mem_matsOfSize_of_mem_box h_box) h_near)]
      exact hΨ_le σ hσ
    _ = ∫⁻ v, (Γ.vecsOfSize 7).indicator Ψ v
        ∂F.floorQuadricMeasure P ϱ b (P.frameSkew hT b) := by
      rw [← F.map_frameOrbitPoint_floorMeasure b, lintegral_map
        (hΨ_meas.indicator (Γ.measurableSet_vecsOfSize 7)) (measurable_frameOrbitPoint b)]
    _ ≤ C := (lintegral_indicator_le Ψ _).trans hΨ_int

/-- If the measures of the quadrics of the standard form on the coordinates of floor `b` give mass
at most `M` to the vectors of size `11`, then the mass of `1` on floor `b` is at most `M`. -/
theorem floorMassLe_one_of_le {M : ℝ≥0∞}
    (h_mass : ∀ β : skewAdjoint A,
      P.quadricMeasure (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)) β
        (Γ.vecsOfSize 11) ≤ M) :
    F.FloorMassLe b 1 M := by
  refine Γ.floorMassLe_of_frameOrbitPoint measurable_one (by simp) fun _ _ ↦
    ⟨1, measurable_one, ?_, by simp⟩
  rw [F.floorQuadricMeasure_def]
  refine (Γ.setLIntegral_map_floorBasis_le (j := 7) 1).trans ?_
  simpa using h_mass _

/-- The mass of `1` on floor `b` is at most a power of the loss times the volume of the vectors of
size `11` with one coordinate for each free vector. -/
theorem floorMassLe_one : F.FloorMassLe b 1
    ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * 13) *
      volume (Γ.ofSize 11) ^ Fintype.card (FreeIndex ι m)) := by
  refine Γ.floorMassLe_of_frameOrbitPoint measurable_one (by simp) fun _ _ ↦
    ⟨1, measurable_one, ?_, by simp⟩
  refine ((Γ.isSolvedOnFloor_floorQuadricMeasure b _).setLIntegral_le (φ := 1)
    measurable_one).trans_eq ?_
  have := P.sigmaFinite_volume
  simp [GramSize.vecsOfSize_eq_pi, Measure.restrict_apply, volume_pi_pi]

/-- **Deep vectors are rare.** For a position `x`, the mass on floor `a` of the power `s` of the
depth of `e_a` at `g` and `g x` is at most `Λ^{10⁴ (ϱ + 1)}`, for `s = volumeExponent ϱ ι m`. -/
theorem floorMassLe_depth_pow {x : unitaryGroupOf (splitGram ϱ T)} (hx : x ∈ F.positions)
    (a : Fin ϱ) :
    F.FloorMassLe a (fun g ↦ F.depth a g x ^ volumeExponent ϱ ι m)
      ((Γ.loss : ℝ≥0∞) ^ (10 ^ 4 * (ϱ + 1))) := by
  refine Γ.floorMassLe_of_frameOrbitPoint (b := a.castSucc) (by fun_prop)
    (fun ξ hξ g ↦ by rw [F.depth_mul_left (Nat.lt_succ_self _) hξ]) fun g hg ↦ ?_
  obtain ⟨φ, hφ⟩ := Γ.exists_isCommonBound g hg x hx 0
  have h_meas := hφ.measurable
  have h_mul : Measurable fun v : BesselIndex ϱ κ → A ↦ (F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ v :=
    (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)).measurable
  refine ⟨fun v ↦ φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ v) ^ volumeExponent ϱ ι m,
    (h_meas.comp h_mul).pow_const _, ?_, fun σ hσ ↦ ?_⟩
  · refine ((Γ.isSolvedOnFloor_floorQuadricMeasure _ _).setLIntegral_le
      (φ := fun w ↦ φ w ^ volumeExponent ϱ ι m) (h_meas.pow_const _)).trans ?_
    grw [hφ.lintegral_le (7 + 4), ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast Γ.one_le_loss) (by omega)
  · dsimp only
    gcongr
    rw [frameOrbitPoint_def, besselFrame_castSucc]
    refine hφ.depth_le (fun _ hw ↦ (F.mem_commonVectors.1 hw).2) fun w _ c hc ↦ ?_
    rw [mulVec_apply_eStar_of_mem_floorFixingSubgroup hσ hc, F.freeVectors_mulVec_inr_inr]

end Gauge

end PlaceData

end TauCeti
