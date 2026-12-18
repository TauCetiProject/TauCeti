/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# Haar measure under iterates of a continuous group automorphism

The Haar factor gives the measures of images and preimages under each iterate.
The set can be arbitrary because the measure is regular.
If iterates converge to a common point in another space, a map that intertwines
the two actions sends neighborhoods of that point to sets of positive measure
whenever its range has positive measure.
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The `n`th power of the Haar factor times the measure of the preimage under the
`n`th iterate equals the measure of the original set. -/
theorem mulEquivHaarChar_pow_mul_preimage_iterate (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) (X : Set G) (n : ℕ) :
    (mulEquivHaarChar D : ℝ≥0∞) ^ n * m (D^[n] ⁻¹' X) = m X := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := mulEquivHaarChar_smul_preimage m (X := D^[n] ⁻¹' X) D
    rw [ENNReal.smul_def, smul_eq_mul] at hs
    rw [Function.iterate_succ, Set.preimage_comp, pow_succ, mul_assoc, hs, ih]

/-- The image under the `n`th iterate has measure equal to the original
measure times the `n`th power of the Haar factor. -/
theorem measure_image_iterate_mulEquiv (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] (D : G ≃ₜ* G) (X : Set G) (n : ℕ) :
    m (D^[n] '' X) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m X := by
  simpa only [Set.preimage_image_eq _ (D.injective.iterate n)] using
    (mulEquivHaarChar_pow_mul_preimage_iterate m D (D^[n] '' X) n).symm

/-- Suppose the range of a map has positive Haar measure. If the map intertwines a
function whose iterates converge to a point with a group automorphism, the image
of each neighborhood of that point has positive Haar measure. -/
theorem measure_image_pos_of_semiconj_tendsto (m : Measure G) [m.IsHaarMeasure]
    [m.Regular] {X : Type*} [TopologicalSpace X] {F : X → X} {φ : X → G}
    {D : G ≃ₜ* G} {x₀ : X} (he : Function.Semiconj φ F D)
    (hF : ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 x₀))
    (ho : 0 < m (range φ)) {A : Set X} (ha : A ∈ 𝓝 x₀) : 0 < m (φ '' A) := by
  have hi : range φ ⊆ ⋃ n : ℕ, D^[n] ⁻¹' (φ '' A) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := ((hF x).eventually (eventually_mem_set.mpr ha)).exists
    exact mem_iUnion.mpr ⟨n, F^[n] x, hn, he.iterate_right n x⟩
  by_contra! hz
  refine ho.ne' (measure_mono_null hi (measure_iUnion_null ?_))
  intro n
  have hs := mulEquivHaarChar_pow_mul_preimage_iterate m D (φ '' A) n
  have hp : (mulEquivHaarChar D : ℝ≥0∞) ≠ 0 := by exact_mod_cast (mulEquivHaarChar_pos D).ne'
  exact (mul_eq_zero.mp (hs.trans (nonpos_iff_eq_zero.mp hz))).resolve_left (pow_ne_zero n hp)

end MeasureTheory
