/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Shifted
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration
import TauCeti.Probability.Martingale.Convergence.Relative
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Lebesgue differentiation along shifted dyadic grids

The averages of a locally integrable Banach-valued function over the cubes of a fixed shifted
dyadic grid that shrink to a point converge to the function almost everywhere
(`MeasureTheory.LocallyIntegrable.ae_tendsto_setAverage_shiftedDyadicCube`). This holds for every
measure on `ℝⁿ` that is finite on compact sets.

The cube averages are relative conditional expectations for the shifted dyadic filtration
(`TauCeti.isRelativeCondExp_shiftedDyadicFiltration`), whose levels generate the Borel σ-algebra
(`TauCeti.iSup_shiftedDyadicFiltration`), so the statement is Lévy's upward theorem for relative
conditional expectations (`TauCeti.SigmaIntegrable.tendsto_ae_of_isRelativeCondExp`). It is the
Banach-valued counterpart, for shifted grids and general measures, of the differentiation theorem
along the standard dyadic grid `TauCeti.ae_tendsto_setLAverage_dyadicCube`, and the `ℝⁿ`
counterpart of `TauCeti.unitInterval.tendsto_ae_condExp_dyadicFiltration`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Sections 3.2 and 3.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

variable {ι E : Type*} [Finite ι] {μ : Measure (ι → ℝ)} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Lebesgue differentiation along a shifted dyadic grid.** For a measure finite on compact sets,
the averages of a locally integrable Banach-valued function over the cubes of side `2⁻ⁿ` of a
shifted dyadic grid containing the point converge to the function almost everywhere as
`n → ∞`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.ae_tendsto_setAverage_shiftedDyadicCube
    (a : ι → Fin 3) {f : (ι → ℝ) → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℤ =>
      ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) atTop (𝓝 (f x)) := by
  -- Sample the filtration at natural times; the natural numbers are cofinal in `ℤ`.
  set ℱ := (shiftedDyadicFiltration a).comp (τ := ((↑) : ℕ → ℤ)) Nat.mono_cast
  have hgen : ⨆ N, ℱ N = (inferInstance : MeasurableSpace (ι → ℝ)) := by
    simp only [ℱ, Filtration.comp_apply]
    rw [Monotone.iSup_comp_eq (fun _ _ h => (shiftedDyadicFiltration a).mono h)
      fun n => ⟨n.toNat, Int.self_le_toNat n⟩, iSup_shiftedDyadicFiltration]
  -- `f` is integrable on the cubes of side one, the fibres of the level at time `0`.
  have hu : SigmaIntegrable (ℱ 0) f μ := by
    simp only [ℱ, Filtration.comp_apply, Nat.cast_zero, shiftedDyadicFiltration_eq_comap, neg_zero]
    exact sigmaIntegrable_comap_iff.2 fun m => by
      simpa using hf.integrableOn_shiftedDyadicCube a 0 m
  have hlim : IsRelativeCondExp (iSup_le ℱ.le) μ f f :=
    (hu.mono_measurableSpace (le_iSup ℱ 0)).isRelativeCondExp_self
      (by rw [hgen]; exact hf.aestronglyMeasurable)
  have havg (N : ℕ) : IsRelativeCondExp (ℱ.le N) μ f fun x =>
      ⨍ y in shiftedDyadicCube a (-N) (shiftedDyadicIndex a (-N) x), f y ∂μ := by
    -- The level `ℱ N` is the level at time `N`, on which the inclusion proof in the statement
    -- depends, so transport the statement together with that proof.
    obtain ⟨_, h⟩ : ∃ hm : ℱ N ≤ _, IsRelativeCondExp hm μ f fun x =>
        ⨍ y in shiftedDyadicCube a (-N) (shiftedDyadicIndex a (-N) x), f y ∂μ :=
      (Filtration.comp_apply (shiftedDyadicFiltration a) (τ := ((↑) : ℕ → ℤ)) _ N).symm ▸
        ⟨_, isRelativeCondExp_shiftedDyadicFiltration a hf N⟩
    exact h
  filter_upwards [hu.tendsto_ae_of_isRelativeCondExp (fun N _ => havg N) hlim] with x hx
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  exact hx

end TauCeti
