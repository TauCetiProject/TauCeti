/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.SetAlgebra
import TauCeti.MeasureTheory.Measure.Regular.SetAlgebra

/-!
# Measure domination on a generating semiring or algebra and at the points

If a measure `ν` dominates another measure on a semiring of sets which generates the σ-algebra and
contains a countable cover of the space by sets of finite `ν`-measure, then it dominates it on the
entire σ-algebra (`Measure.FiniteSpanningSetsIn.le`). In particular, domination by a finite measure
can be checked on a generating algebra (`Measure.le_of_generateFrom_isSetAlgebra`).

On a countable space, domination can be checked at the points (`Measure.le_iff_singleton`), also in
real numbers and with a real factor (`Measure.ofReal_smul_le_of_forall_mul_measureReal_le`).
-/

open scoped ENNReal

namespace MeasureTheory.Measure

/-- **An inequality between measures extends from a semiring to the σ-algebra it generates.** Let
`C` be a semiring of sets which generates the σ-algebra, such that countably many sets of `C` of
finite `ν`-measure cover the space. If `μ s ≤ ν s` for all `s ∈ C`, then `μ ≤ ν`. For a π-system
`C`, equality extends in this way (`Measure.FiniteSpanningSetsIn.ext`), but not the inequality. -/
public protected theorem FiniteSpanningSetsIn.le {α : Type*} {m : MeasurableSpace α}
    {μ ν : Measure α} {C : Set (Set α)} (hν : ν.FiniteSpanningSetsIn C)
    (hC_gen : m = MeasurableSpace.generateFrom C) (hC : IsSetSemiring C)
    (h : ∀ s ∈ C, μ s ≤ ν s) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s _ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε hs ↦ ?_
  obtain ⟨t, ht, hst, hlt⟩ := hC.exists_subset_iUnion_tsum_measure_lt hC_gen hν hs.ne
    (ENNReal.coe_ne_zero.2 hε.ne')
  calc μ s ≤ ∑' n, μ (t n) := (measure_mono hst).trans (measure_iUnion_le _)
    _ ≤ ∑' n, ν (t n) := tsum_le_tsum fun n ↦ h _ (ht n)
    _ ≤ ν s + ε := hlt.le

/-- Domination by a finite measure can be checked on a generating algebra. -/
public theorem le_of_generateFrom_isSetAlgebra {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {𝒜 : Set (Set α)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (h : ∀ s ∈ 𝒜, μ s ≤ ν s) : μ ≤ ν :=
  FiniteSpanningSetsIn.le ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒜.univ_mem, fun _ ↦ measure_lt_top _ _,
    Set.iUnion_const _⟩ hgen h𝒜.isSetRing.isSetSemiring h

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
