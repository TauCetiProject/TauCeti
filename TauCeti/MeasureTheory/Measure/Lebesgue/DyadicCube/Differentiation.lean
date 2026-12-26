/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Filtration
public import TauCeti.Probability.Martingale.OnCover
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import TauCeti.Probability.Martingale.Convergence.PurelyInfinite
import TauCeti.Probability.Martingale.Convergence.Relative

/-!
# Convergence of averages along shifted dyadic grids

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

The averages form a martingale on a cover for the shifted dyadic filtration
(`MeasureTheory.LocallyIntegrable.martingaleOnCover_shiftedDyadicFiltration`); for dyadic grids of
the line this is `TauCeti.martingaleOnCover_dyadicGridAvg`. For `f ∈ Lᵖ` they also converge in `Lᵖ`:

* `MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub`: over small cubes to `f`,
  for a measure finite on compact sets, `1 ≤ p < ∞` and Banach-valued `f`;
* `MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero`: over large cubes
  to `0`, in positive dimension, for an additive Haar measure and `1 < p < ∞`.

Over large cubes the averages of `f ∈ Lᵖ`, `1 ≤ p < ∞`, also tend to `0` almost everywhere
(`MeasureTheory.MemLp.ae_tendsto_setAverage_shiftedDyadicCube_atBot_zero`), since in positive
dimension every event measurable at all times has measure `0` or `∞` for an additive Haar measure.
For the same reason the `Lᵖ` statement fails at `p = 1`. The averages of a nonnegative locally
integrable function keep its `L¹` norm at every time
(`TauCeti.eLpNorm_setAverage_shiftedDyadicCube_of_nonneg`); for the indicator of the unit cube
`[0, 1)ⁿ` and Lebesgue measure they are the averages over the growing cubes `[0, 2ᵏ)ⁿ` of the
unshifted grid, which keep `L¹` norm one. In general, if `∫ f ≠ 0` the averages over large cubes
have no `L¹` limit (`TauCeti.not_tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub_atBot`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Sections 3.2 and 3.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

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
    simp only [ℱ, Filtration.comp_apply, Nat.cast_zero]
    exact hf.sigmaIntegrable_shiftedDyadicFiltration a 0
  have hlim : IsRelativeCondExp (iSup_le ℱ.le) μ f f :=
    (hu.mono_measurableSpace (le_iSup ℱ 0)).isRelativeCondExp_self
      (by rw [hgen]; exact hf.aestronglyMeasurable)
  have havg (N : ℕ) : IsRelativeCondExp (ℱ.le N) μ f fun x =>
      ⨍ y in shiftedDyadicCube a (-N) (shiftedDyadicIndex a (-N) x), f y ∂μ := by
    -- `ℱ N` is the level of the shifted dyadic filtration at time `N` (`Filtration.comp_apply`),
    -- which is not definitional outside Mathlib since `Filtration.comp` is not exposed.
    convert isRelativeCondExp_shiftedDyadicFiltration a hf N using 1
    exact Filtration.comp_apply ..
  filter_upwards [hu.tendsto_ae_of_isRelativeCondExp (fun N _ => havg N) hlim] with x hx
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  exact hx

omit [CompleteSpace E] in
/-- **Cube averages form a martingale.** For a measure finite on compact sets, the averages of a
locally integrable function `f` with values in a normed space over the cubes of side `2⁻ⁿ` of a
shifted dyadic grid form a martingale on a cover for the shifted dyadic filtration. -/
theorem _root_.MeasureTheory.LocallyIntegrable.martingaleOnCover_shiftedDyadicFiltration
    {f : (ι → ℝ) → E} (hf : LocallyIntegrable f μ) (a : ι → Fin 3) :
    MartingaleOnCover
      (fun n x => ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ)
      (shiftedDyadicFiltration a) μ := by
  by_cases hE : CompleteSpace E
  · exact StronglyAdapted.martingaleOnCover_of_isRelativeCondExp
      (fun n => stronglyMeasurable_comp_shiftedDyadicIndex a n
        fun m => ⨍ y in shiftedDyadicCube a (-n) m, f y ∂μ)
      (hf.sigmaIntegrable_shiftedDyadicFiltration a)
      (isRelativeCondExp_shiftedDyadicFiltration a hf)
  · -- Averages in an incomplete space are `0` by definition.
    convert martingaleOnCover_zero E (shiftedDyadicFiltration a) μ using 1
    ext n x
    simp [setAverage_eq, integral_of_not_completeSpace hE]

/-- **Dyadic averages over small cubes converge in `Lᵖ`.** For a measure finite on compact sets,
`1 ≤ p < ∞` and a Banach-valued `f ∈ Lᵖ`, the averages of `f` over the cubes of side `2⁻ⁿ` of a
shifted dyadic grid converge to `f` in `Lᵖ` as `n → ∞`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub {p : ℝ≥0∞}
    {f : (ι → ℝ) → E} (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (a : ι → Fin 3) :
    Tendsto (fun n : ℤ => eLpNorm ((fun x => ⨍ y in shiftedDyadicCube a (-n)
      (shiftedDyadicIndex a (-n) x), f y ∂μ) - f) p μ) atTop (𝓝 0) := by
  have hf' := hf.locallyIntegrable hp
  refine hf.tendsto_eLpNorm_of_isRelativeCondExp_int (k := 0) hp hp_top
    (fun n _ => isRelativeCondExp_shiftedDyadicFiltration a hf' n)
    (((hf'.sigmaIntegrable_shiftedDyadicFiltration a 0).mono_measurableSpace
      (le_iSup (shiftedDyadicFiltration a) 0)).isRelativeCondExp_self ?_)
  rw [iSup_shiftedDyadicFiltration]
  exact hf.aestronglyMeasurable

omit [IsFiniteMeasureOnCompacts μ] [CompleteSpace E] in
/-- **Dyadic averages over large cubes tend to zero in `Lᵖ`.** In positive dimension, for an
additive Haar measure, `1 < p < ∞` and `f ∈ Lᵖ` with values in a normed space, the averages of `f`
over the cubes of side `2⁻ⁿ` of a shifted dyadic grid tend to `0` in `Lᵖ` as `n → -∞`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero
    [Nonempty ι] [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {f : (ι → ℝ) → E} (hf : MemLp f p μ)
    (hp : 1 < p) (hp_top : p ≠ ∞) (a : ι → Fin 3) :
    Tendsto (fun n : ℤ => eLpNorm (fun x => ⨍ y in shiftedDyadicCube a (-n)
      (shiftedDyadicIndex a (-n) x), f y ∂μ) p μ) atBot (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  · -- Averages in an incomplete space are `0` by definition.
    simp [setAverage_eq, integral_of_not_completeSpace hE]
  have hf' := hf.locallyIntegrable hp.le
  have h := (hf'.martingaleOnCover_shiftedDyadicFiltration a).tendsto_eLpNorm_restrict_atBot_zero
    (S := Set.univ) (fun s hs => ?_) hp hp_top
    ((isRelativeCondExp_shiftedDyadicFiltration a hf' 0).memLp hp.le hf)
  · simpa only [Measure.restrict_univ] using h
  · rw [Measure.restrict_univ]
    exact hs.measure_eq_zero_or_top_of_iInf_shiftedDyadicFiltration

omit [IsFiniteMeasureOnCompacts μ] [CompleteSpace E] in
/-- **Dyadic averages over large cubes tend to zero almost everywhere.** In positive dimension,
for an additive Haar measure, `1 ≤ p < ∞` and `f ∈ Lᵖ` with values in a normed space, the
averages of `f` over the cubes of side `2⁻ⁿ` of a shifted dyadic grid containing the point tend to
`0` almost everywhere as `n → -∞`. For `p = 1` the convergence need not hold in `L¹`
(`TauCeti.not_tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub_atBot`). -/
theorem _root_.MeasureTheory.MemLp.ae_tendsto_setAverage_shiftedDyadicCube_atBot_zero
    [Nonempty ι] [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {f : (ι → ℝ) → E} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (a : ι → Fin 3) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℤ =>
      ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) atBot (𝓝 0) := by
  by_cases hE : CompleteSpace E
  swap
  · -- Averages in an incomplete space are `0` by definition.
    simp [setAverage_eq, integral_of_not_completeSpace hE]
  have hf' := hf.locallyIntegrable hp
  have h := (hf'.martingaleOnCover_shiftedDyadicFiltration a).ae_restrict_tendsto_atBot_zero
    (S := Set.univ) (fun s hs => ?_) hp hp_top
    ((isRelativeCondExp_shiftedDyadicFiltration a hf' 0).memLp hp hf)
  · simpa only [Measure.restrict_univ] using h
  · rw [Measure.restrict_univ]
    exact hs.measure_eq_zero_or_top_of_iInf_shiftedDyadicFiltration

omit [IsFiniteMeasureOnCompacts μ] [CompleteSpace E] in
/-- **No `L¹` limit for dyadic averages over large cubes.** In positive dimension, for an additive
Haar measure and `f` with `∫ f ≠ 0` (so `f` is integrable), the averages of `f` over the cubes of
side `2⁻ⁿ` of a shifted dyadic grid have no limit in `L¹` as `n → -∞`, although they tend to `0`
almost everywhere (`MeasureTheory.MemLp.ae_tendsto_setAverage_shiftedDyadicCube_atBot_zero`). So
the exponent condition `1 < p` of
`MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero` cannot be
dropped. -/
theorem not_tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub_atBot [Nonempty ι]
    [μ.IsAddHaarMeasure] {f : (ι → ℝ) → E} (hf : ∫ x, f x ∂μ ≠ 0) (a : ι → Fin 3)
    (g : (ι → ℝ) → E) :
    ¬Tendsto (fun n : ℤ => eLpNorm ((fun x => ⨍ y in shiftedDyadicCube a (-n)
      (shiftedDyadicIndex a (-n) x), f y ∂μ) - g) 1 μ) atBot (𝓝 0) := by
  have hE : CompleteSpace E := by
    by_contra hE
    exact hf (integral_of_not_completeSpace hE)
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero hf
  refine (hfi.locallyIntegrable.martingaleOnCover_shiftedDyadicFiltration a)
    |>.not_tendsto_eLpNorm_sub_atBot_of_integral_ne_zero
      (fun _ hs => hs.measure_eq_zero_or_top_of_iInf_shiftedDyadicFiltration) (n := 0) ?_ g
  rwa [integral_congr_ae (condExp_shiftedDyadicFiltration_ae_eq a hfi 0).symm, integral_condExp]

/-- **Dyadic averages of a nonnegative function keep its `L¹` norm.** For a measure finite on
compact sets and a nonnegative locally integrable `f`, the averages of `f` over the cubes of side
`2⁻ⁿ` of a shifted dyadic grid have the same `L¹` norm as `f` at every time `n`, finite or not.
For instance, for Lebesgue measure and the indicator of the unit cube `[0, 1)ᵈ` of the unshifted
grid (`a = 0`), the averages at time `n ≤ 0` are `2ⁿᵈ` on the cube `[0, 2⁻ⁿ)ᵈ` and `0` elsewhere:
as these cubes grow the averages tend to `0` almost everywhere, while keeping `L¹` norm one. -/
theorem eLpNorm_setAverage_shiftedDyadicCube_of_nonneg (a : ι → Fin 3) {f : (ι → ℝ) → ℝ}
    (hf : LocallyIntegrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) (n : ℤ) :
    eLpNorm (fun x => ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ) 1 μ =
      eLpNorm f 1 μ := by
  have hQ (x : ι → ℝ) : ‖⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ‖ₑ =
      ⨍⁻ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), ENNReal.ofReal (f y) ∂μ := by
    have h₀ := ae_restrict_of_ae (s := shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x)) hf₀
    have havg : 0 ≤ ⨍ y in shiftedDyadicCube a (-n) (shiftedDyadicIndex a (-n) x), f y ∂μ := by
      rw [setAverage_eq]
      exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg_of_ae h₀)
    rw [Real.eNorm_of_nonneg havg,
      ofReal_setAverage (hf.integrableOn_shiftedDyadicCube a (-n) _) h₀, setLAverage_eq]
  rw [eLpNorm_one_eq_lintegral_eNorm (((stronglyMeasurable_comp_shiftedDyadicIndex a n
      fun m => ⨍ y in shiftedDyadicCube a (-n) m, f y ∂μ).mono
      ((shiftedDyadicFiltration a).le n)).aestronglyMeasurable),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, lintegral_congr hQ,
    ← lintegral_congr_ae (condLExp_shiftedDyadicFiltration_ae_eq a _ n),
    lintegral_condLExp]
  exact lintegral_congr_ae (hf₀.mono fun x hx => (Real.eNorm_of_nonneg hx).symm)

end TauCeti
