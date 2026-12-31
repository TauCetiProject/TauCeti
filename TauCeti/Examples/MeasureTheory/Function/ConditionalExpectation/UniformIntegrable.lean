/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative.Partition

/-!
# Conditional expectations need not concentrate on a common set

Relative conditional expectations of one function in `Lᵖ` over σ-algebras containing a common
σ-algebra on which the measure is σ-finite concentrate on a single set of finite measure
(`TauCeti.exists_measurableSet_eLpNorm_indicator_compl_lt_of_isRelativeCondExp`). This file shows
that σ-finiteness of each trimmed measure separately does not suffice.

On `ℕ` with counting measure, for each `n` let `ℱ n` be the σ-algebra of the partition pairing `0`
with `n` and leaving all other points as singletons, that is, of the fibres of
`Function.update id n 0`. Its cells are finite, so the trimmed measure is σ-finite
(`TauCeti.Examples.sigmaFinite_trim_comap_update`). For `n ≠ 0` the relative conditional
expectation of the indicator of `{0}` over `ℱ n` is `1/2` on `{0, n}` and zero elsewhere. Given a
set of finite measure, that is, a finite set, choose `n ≠ 0` outside it: the point `n` alone
contributes `1/2` to the `Lᵖ` seminorm off that set. Hence the family is not uniformly tight
(`TauCeti.Examples.not_unifTight_of_isRelativeCondExp_comap_update`), although it is uniformly
integrable (`TauCeti.uniformIntegrable_of_isRelativeCondExp`). A set lying in every `ℱ n` contains
each `n` exactly when it contains `0`, so it is `∅` or `ℕ`: the only common sub-σ-algebra is the
trivial one, on which the counting measure is not σ-finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6 (conditional expectations on general measure spaces and their uniform
  integrability, whose hypotheses this example shows to be needed).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples

private theorem integrable_indicator_zero :
    Integrable (({0} : Set ℕ).indicator fun _ ↦ (1 : ℝ)) Measure.count :=
  (integrableOn_const (by simp)).integrable_indicator (measurableSet_singleton 0)

/-- The σ-algebra on `ℕ` of the partition pairing `0` with `n` has σ-finite trimmed counting
measure, since its cells are finite. -/
theorem sigmaFinite_trim_comap_update (n : ℕ) :
    SigmaFinite (Measure.count.trim
      (le_top : MeasurableSpace.comap (Function.update id n 0) ⊤ ≤ ⊤)) := by
  refine Measure.sigmaFinite_of_countable (S := range fun k ↦ Function.update id n 0 ⁻¹' {k})
    (countable_range _) ?_ (by ext x; simp)
  rintro _ ⟨k, rfl⟩
  have hk : MeasurableSet[MeasurableSpace.comap (Function.update id n 0) ⊤]
      (Function.update id n 0 ⁻¹' {k}) := ⟨{k}, trivial, rfl⟩
  rw [trim_measurableSet_eq _ hk, Measure.count_apply_lt_top]
  refine ((finite_singleton k).insert n).subset fun x hx ↦ ?_
  by_cases hxn : x = n
  · exact .inl hxn
  · exact .inr (by simpa [Function.update_apply, hxn] using hx)

/-- On `ℕ` with counting measure, relative conditional expectations of the indicator of `{0}` over
the σ-algebras of the partitions pairing `0` with `n` do not form a uniformly tight family in any
`Lᵖ`, `p ≠ 0`. -/
theorem not_unifTight_of_isRelativeCondExp_comap_update {p : ℝ≥0∞} (hp : p ≠ 0)
    {g : ℕ → ℕ → ℝ}
    (hg : ∀ n, IsRelativeCondExp (le_top : MeasurableSpace.comap (Function.update id n 0) ⊤ ≤ ⊤)
      Measure.count (({0} : Set ℕ).indicator fun _ ↦ 1) (g n)) :
    ¬UnifTight g p Measure.count := by
  -- For `n ≠ 0`, `g n` is the average `1/2` of the indicator over the cell `{0, n}` of `n`.
  have hval (n : ℕ) (hn : n ≠ 0) : g n n = 2⁻¹ := by
    have hgF := ((isRelativeCondExp_comap_iff le_top fun _ ↦
      integrable_indicator_zero.integrableOn).1 (hg n)).2
    have hcell : Function.update id n 0 ⁻¹' {Function.update id n 0 n} = {0, n} := by
      ext k
      by_cases hk : k = n <;> simp [hk]
    rw [Measure.ae_count_iff.1 hgF n]
    dsimp only
    rw [hcell, setAverage_eq, setIntegral_indicator (measurableSet_singleton 0)]
    simp [Measure.real, Measure.count_apply, encard_pair hn.symm]
  intro h
  set a : ℝ≥0∞ := ‖(2⁻¹ : ℝ)‖ₑ
  have ha : a ≠ 0 := by simp [a]
  obtain ⟨s, hs, hsg⟩ := h (a / 2) (ENNReal.half_pos ha)
  -- A set of finite counting measure is finite, so it misses some `n ≠ 0`.
  obtain ⟨n, hn⟩ := ((Measure.count_apply_lt_top.1 hs.lt_top).union
    (finite_singleton 0)).exists_notMem
  have hn0 : n ≠ 0 := fun h ↦ hn (.inr h)
  have hle : a ≤ eLpNorm (sᶜ.indicator (g n)) p Measure.count := by
    calc a = eLpNorm (({n} : Set ℕ).indicator fun _ ↦ (2⁻¹ : ℝ)) p Measure.count := by
          rw [eLpNorm_indicator_const' (measurableSet_singleton n).nullMeasurableSet (by simp) hp]
          simp [a]
      _ ≤ eLpNorm (sᶜ.indicator (g n)) p Measure.count := eLpNorm_mono
          (stronglyMeasurable_const.indicator (measurableSet_singleton n)).aestronglyMeasurable
          fun k ↦ by
          by_cases hk : k = n
          · subst hk
            simp [indicator_of_mem (show k ∈ sᶜ from fun h ↦ hn (.inl h)), hval k hn0]
          · simp [hk]
  exact (ENNReal.half_lt_self ha eNorm_ne_top).not_ge (hle.trans (hsg n))

/-- On `ℕ` with counting measure, the conditional expectations of the indicator of `{0}` over the
σ-algebras of the partitions pairing `0` with `n` are not uniformly tight in any `Lᵖ`, `p ≠ 0`,
although each trimmed measure is σ-finite. -/
theorem not_unifTight_condExp_comap_update {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬UnifTight (fun n ↦ Measure.count[({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (Function.update id n 0) ⊤]) p Measure.count :=
  not_unifTight_of_isRelativeCondExp_comap_update hp fun n ↦
    have := sigmaFinite_trim_comap_update n
    integrable_indicator_zero.isRelativeCondExp_condExp

end TauCeti.Examples
