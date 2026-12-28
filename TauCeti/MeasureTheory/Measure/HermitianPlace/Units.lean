/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Units
import TauCeti.MeasureTheory.Group.Units

/-!
# The measures `|c|^n dc` at a hermitian place

For a hermitian place `P` with volume `dc` on `A`, scaling `n` coordinates by a unit `c` multiplies
the volume of `A^n` by `|c|^n`. So the density `|c|^n` of the measure `|c|^n dc` on the units of
`A` cancels the substitution `v ↦ c v` in an inner integral over `A^n`.

## Main results

* `TauCeti.HermitianPlace.lintegral_unitsModulusMeasure_smul`: scaling `n` coordinates by `c`
  cancels the density `|c|^n`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Levels.lean`, a step of the declaration
`New.Floors.PlaceData.measurePreserving_orbitPoint`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)
  [ContinuousStar A] [PolishSpace A] [BorelSpace A]

include P in
/-- Scaling the `n` coordinates of `v` by a unit `c` cancels the density `|c|^n` of the measure
`|c|^n dc`. -/
theorem lintegral_unitsModulusMeasure_smul {n : Type*} [Fintype n]
    {Φ : A → (n → A) → ℝ≥0∞} (hΦ : Measurable fun p : A × (n → A) ↦ Φ p.1 p.2) :
    ∫⁻ c : Aˣ, (∫⁻ v, Φ c ((c : A) • v))
        ∂(volume : Measure A).unitsModulusMeasure (Fintype.card n) =
      ∫⁻ c, ∫⁻ v, Φ c v := by
  classical
  have := P.isAddHaarMeasure_volume
  have h_scale (c : Aˣ) : (distribHaarChar A c : ℝ≥0∞) ^ Fintype.card n *
      ∫⁻ v, Φ c ((c : A) • v) = ∫⁻ v, Φ c v := by
    have h := P.map_mulVec_volume ((c : A) • (1 : Matrix n n A)) (c ^ Fintype.card n) (by simp)
    have h0 : distribHaarChar A c ^ Fintype.card n ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
    have hm : Measurable fun v : n → A ↦ Φ c v := hΦ.comp measurable_prodMk_left
    have h1 : ∫⁻ v, Φ c ((c : A) • v) = ∫⁻ v, Φ c v ∂(volume : Measure (n → A)).map
        ((c : A) • (1 : Matrix n n A)).mulVec := by
      refine .trans ?_ (lintegral_map hm
        (continuous_const.matrix_mulVec continuous_id).measurable).symm
      simp [smul_mulVec]
    rw [h1, h, lintegral_smul_measure, map_pow, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
      ENNReal.coe_inv h0, ENNReal.coe_pow, ENNReal.mul_inv_cancel (by simpa using h0) (by simp),
      one_mul]
  have hm : Measurable fun c : Aˣ ↦ ∫⁻ v, Φ c ((c : A) • v) :=
    (hΦ.comp (by fun_prop : Measurable fun p : Aˣ × (n → A) ↦
      ((p.1 : A), (p.1 : A) • p.2))).lintegral_prod_right'
  rw [Measure.unitsModulusMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  simp only [Pi.mul_apply, h_scale]
  rw [← Units.measurableEmbedding_val.lintegral_map (fun c : A ↦ ∫⁻ v, Φ c v),
    Units.map_val_comap_val_of_ae_isUnit P.ae_isUnit]

end TauCeti.HermitianPlace
