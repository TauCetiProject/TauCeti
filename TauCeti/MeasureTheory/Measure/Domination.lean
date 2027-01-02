/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.SetAlgebra
import TauCeti.MeasureTheory.Measure.Regular.SetAlgebra

/-!
# Criteria for the domination of measures

If a measure `ν` dominates another measure on a generating semiring of sets, countably many of which
have finite measure for `ν` and cover the space, then it dominates it on the entire σ-algebra
(`Measure.le_of_generateFrom_isSetSemiring`). Indeed, the measure `ν s` is the infimum of the sums
`∑ ν (t i)` over the countable covers of `s` by sets `t i` of the semiring
(`IsSetSemiring.exists_subset_iUnion_tsum_measure_lt`). This applies in particular to a finite
measure `ν` and a generating algebra of sets (`Measure.le_of_generateFrom_isSetAlgebra`). It is not
enough to compare the measures on a generating π-system: two finite measures with the same total
mass which agree on it are equal, but an inequality on the π-system does not extend to the
σ-algebra.

On a countable space, domination can be checked at the points (`Measure.le_iff_singleton`), also in
real numbers and with a real factor (`Measure.ofReal_smul_le_of_forall_mul_measureReal_le`). On any
space it can be checked on the integrals of nonnegative measurable functions
(`Measure.le_of_forall_lintegral_le`).
-/

open scoped ENNReal

namespace MeasureTheory.Measure

/-- Domination by a measure `ν` can be checked on a generating semiring of sets, if countably many
sets of the semiring of finite measure for `ν` cover the space. -/
public theorem le_of_generateFrom_isSetSemiring {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} {C : Set (Set α)} {B : ℕ → Set α} (hC : IsSetSemiring C)
    (hgen : m = MeasurableSpace.generateFrom C) (hB_univ : ⋃ i, B i = Set.univ)
    (hB : ∀ i, B i ∈ C) (hνB : ∀ i, ν (B i) ≠ ∞) (h : ∀ s ∈ C, μ s ≤ ν s) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rcases eq_or_ne (ν s) ∞ with hs | hs
  · exact hs ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨t, ht, hst, hlt⟩ := hC.exists_subset_iUnion_tsum_measure_lt hgen
    ⟨B, hB, fun i ↦ (hνB i).lt_top, hB_univ⟩ hs (ENNReal.coe_ne_zero.2 hε.ne')
  calc μ s ≤ ∑' n, μ (t n) := (measure_mono hst).trans (measure_iUnion_le _)
    _ ≤ ∑' n, ν (t n) := tsum_le_tsum fun n ↦ h _ (ht n)
    _ ≤ ν s + ε := hlt.le

/-- Domination by a finite measure can be checked on a generating algebra. -/
public theorem le_of_generateFrom_isSetAlgebra {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {𝒜 : Set (Set α)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (h : ∀ s ∈ 𝒜, μ s ≤ ν s) : μ ≤ ν :=
  le_of_generateFrom_isSetSemiring h𝒜.isSetRing.isSetSemiring hgen (Set.iUnion_const _)
    (fun _ : ℕ ↦ h𝒜.univ_mem) (fun _ ↦ measure_ne_top _ _) h

/-- If `∫ f dμ ≤ ∫ f dν` for every measurable `f ≥ 0`, then `μ ≤ ν`. -/
public theorem le_of_forall_lintegral_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ f : α → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν :=
  Measure.le_iff.2 fun s hs ↦ by
    simpa only [lintegral_indicator_one hs] using h (s.indicator 1) (measurable_one.indicator hs)

variable {α : Type*} [MeasurableSpace α] [Countable α] {μ ν : Measure α}

/-- On a countable space, `ν ≤ μ` can be checked at the points. -/
public theorem le_iff_singleton : ν ≤ μ ↔ ∀ x, ν {x} ≤ μ {x} := by
  refine ⟨fun h x ↦ h {x}, fun h ↦ Measure.le_iff.2 fun A hA ↦ ?_⟩
  -- The fibres of `measurableAtom` are the measurable atoms, and `A` is a union of them.
  have hfib (x : α) : measurableAtom ⁻¹' {measurableAtom x} = measurableAtom x :=
    Set.ext fun y ↦ ⟨fun hy ↦ hy ▸ mem_measurableAtom_self y, measurableAtom_eq_of_mem⟩
  have hU : measurableAtom ⁻¹' (measurableAtom '' A) = A := Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦
    mem_of_mem_measurableAtom (hxy ▸ mem_measurableAtom_self y) hA hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hm : ∀ T ∈ measurableAtom '' A, MeasurableSet (measurableAtom ⁻¹' {T}) :=
    Set.forall_mem_image.2 fun x _ ↦ (hfib x).symm ▸ .measurableAtom_of_countable x
  have hle (x : α) : ν (measurableAtom x) ≤ μ (measurableAtom x) := calc
    _ ≤ ν (toMeasurable ν {x}) := measure_mono <|
      measurableAtom_subset (measurableSet_toMeasurable _ _) (subset_toMeasurable _ _ rfl)
    _ ≤ _ := (measure_toMeasurable _).trans_le <| (h x).trans <| measure_mono (by simp)
  have hc := A.to_countable.image measurableAtom
  rw [← hU, ← tsum_measure_preimage_singleton hc hm, ← tsum_measure_preimage_singleton hc hm]
  exact tsum_le_tsum fun ⟨T, x, _, hT⟩ ↦ by simpa only [← hT, hfib] using hle x

/-- On a countable space, if `ν {x} ≠ ∞` and `c * ν {x} ≤ μ {x}`, in real numbers, at every point
`x`, then `μ` dominates `c • ν`, which is `0` for `c ≤ 0`. -/
public theorem ofReal_smul_le_of_forall_mul_measureReal_le {c : ℝ} (hν : ∀ x, ν {x} ≠ ∞)
    (h : ∀ x, c * ν.real {x} ≤ μ.real {x}) : ENNReal.ofReal c • ν ≤ μ :=
  le_iff_singleton.2 fun x ↦ by
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (hν x),
      ← ENNReal.ofReal_mul' measureReal_nonneg]
    exact (ENNReal.ofReal_le_ofReal (h x)).trans ENNReal.ofReal_toReal_le

end MeasureTheory.Measure
