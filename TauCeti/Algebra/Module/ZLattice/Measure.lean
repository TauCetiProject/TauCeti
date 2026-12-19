/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The counting measure of a lattice

For a `ℤ`-submodule `L` of an additive group `V`, `ZLattice.latticeMeasure L = ∑_{ℓ ∈ L} δ_ℓ` is
the measure on `V` that counts the points of `L`. Integrals against it are lattice sums, and when
`V` is a finite-dimensional real normed space and `L` is discrete, of any rank, it has temperate
growth, since `∑_{ℓ ∈ L} (1 + ‖ℓ‖) ^ (-n)` converges for `n > rank L`.

## Main definitions

* `ZLattice.latticeMeasure L`: the measure `∑_{ℓ ∈ L} δ_ℓ`, which counts the points of `L`.

## Main results

* `ZLattice.latticeMeasure_apply`: the measure of a measurable set `s` is the number of points of
  `L` in `s`.
* `ZLattice.latticeMeasure_eq_map_count`: it is the image of the counting measure on `L`.
* `ZLattice.integral_latticeMeasure`, `ZLattice.lintegral_latticeMeasure`: integrals against the
  counting measure are the lattice sums `∑' ℓ : L, f ℓ`.
* `ZLattice.hasTemperateGrowth_latticeMeasure`: the counting measure of a discrete subgroup of a
  finite-dimensional space has temperate growth.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace ZLattice

section Def

variable {V : Type*} [AddCommGroup V] [MeasurableSpace V]

/-- The **counting measure of a lattice** `L`, `∑_{ℓ ∈ L} δ_ℓ`, as a measure on the ambient space.
It is defined for every `ℤ`-submodule `L`. -/
def latticeMeasure (L : Submodule ℤ V) : Measure V :=
  Measure.sum fun ℓ : L ↦ Measure.dirac (ℓ : V)

theorem latticeMeasure_def (L : Submodule ℤ V) :
    latticeMeasure L = Measure.sum fun ℓ : L ↦ Measure.dirac (ℓ : V) := (rfl)

/-- The counting measure of `L` is the image of the counting measure on `L` under the inclusion
of `L` in `V`. -/
theorem latticeMeasure_eq_map_count (L : Submodule ℤ V) :
    latticeMeasure L = (Measure.count : Measure L).map (↑) := by
  rw [latticeMeasure_def, Measure.count, Measure.map_sum measurable_subtypeVal.aemeasurable]
  simp only [Measure.map_dirac' measurable_subtypeVal]

/-- The counting measure of `L` gives a measurable set `s` the number of points of `L` in `s`,
which is `∞` when there are infinitely many. -/
@[simp]
theorem latticeMeasure_apply (L : Submodule ℤ V) {s : Set V} (hs : MeasurableSet s) :
    latticeMeasure L s = ((L : Set V) ∩ s).encard := by
  rw [latticeMeasure_eq_map_count, Measure.map_apply measurable_subtypeVal hs,
    Measure.count_apply (measurable_subtypeVal hs), ← Subtype.val_injective.encard_image,
    Set.image_preimage_eq_range_inter, Subtype.range_coe]

/-- The Lebesgue integral against the counting measure of `L` is the lattice sum
`∑' ℓ : L, f ℓ`. -/
@[simp]
theorem lintegral_latticeMeasure [MeasurableSingletonClass V] (L : Submodule ℤ V) (f : V → ℝ≥0∞) :
    ∫⁻ x, f x ∂latticeMeasure L = ∑' ℓ : L, f ℓ := by
  simp only [latticeMeasure_def, lintegral_sum_measure, lintegral_dirac]

/-- The integral of a function integrable for the counting measure of `L` is the lattice sum
`∑' ℓ : L, f ℓ`. No measurability of points is needed: an almost everywhere property of a Dirac
measure holds at its atom. -/
theorem integral_latticeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : Submodule ℤ V} {f : V → E} (hf : Integrable f (latticeMeasure L)) :
    ∫ x, f x ∂latticeMeasure L = ∑' ℓ : L, f ℓ := by
  rw [latticeMeasure_def] at hf ⊢
  rw [integral_sum_measure hf]
  refine tsum_congr fun ℓ ↦ ?_
  -- `f` agrees with a strongly measurable function at the atom `ℓ`
  have hfm := hf.aestronglyMeasurable.mono_measure (Measure.le_sum _ ℓ)
  rw [integral_congr_ae hfm.ae_eq_mk, integral_dirac' _ _ hfm.stronglyMeasurable_mk]
  exact (Filter.mem_pure.1 (Measure.pure_le_ae_dirac (ℓ : V) hfm.ae_eq_mk)).symm

end Def

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **The counting measure of a discrete subgroup `L` of a finite-dimensional real normed space has
temperate growth**: `∑_{ℓ ∈ L} (1 + ‖ℓ‖) ^ (-n)` converges for `n > rank L`. -/
instance hasTemperateGrowth_latticeMeasure (L : Submodule ℤ V) [DiscreteTopology L] :
    (latticeMeasure L).HasTemperateGrowth := by
  refine ⟨finrank ℤ L + 1, ?_⟩
  have h := summable_one_add_norm_rpow L (-((finrank ℤ L + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have hm : StronglyMeasurable fun x : V ↦ (1 + ‖x‖) ^ (-((finrank ℤ L + 1 : ℕ) : ℝ)) := by
    have : Measurable fun x : V ↦ (1 + ‖x‖) ^ (-((finrank ℤ L + 1 : ℕ) : ℝ)) := by fun_prop
    exact this.stronglyMeasurable
  have hint := hm.integrable_sum_dirac (x := fun ℓ : L ↦ (ℓ : V)) (c := fun _ ↦ 1) (by simp)
    (by simpa using h.norm)
  simpa only [latticeMeasure_def, one_smul] using hint

end Normed

end ZLattice
