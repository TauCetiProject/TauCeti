/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measure domination on a generating algebra and at the points

If a finite measure dominates another measure on a generating set algebra, it dominates
it on the entire σ-algebra. The proof approximates each measurable set by a set in the
algebra, using the sum of the two measures to control both approximation errors.

On a countable space, domination can be checked at the points (`Measure.le_iff_singleton`), also in
real numbers and with a real factor (`Measure.ofReal_smul_le_of_forall_mul_measureReal_le`).
-/

open scoped ENNReal symmDiff

namespace MeasureTheory.Measure

/-- Domination by a finite measure can be checked on a generating algebra. -/
public theorem le_of_generateFrom_isSetAlgebra {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {𝒜 : Set (Set α)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (h : ∀ s ∈ 𝒜, μ s ≤ ν s) : μ ≤ ν := by
  have : IsFiniteMeasure μ := ⟨(h _ h𝒜.univ_mem).trans_lt (measure_lt_top ν _)⟩
  have hd : (μ + ν).MeasureDense 𝒜 :=
    MeasureDense.of_generateFrom_isSetAlgebra_finite _ h𝒜 hgen
  refine Measure.le_iff.2 fun s hs ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨t, ht, hst⟩ := hd.approx s hs (measure_ne_top _ _) ε hε
  rw [add_apply, ENNReal.ofReal_coe_nnreal] at hst
  calc
    μ s ≤ μ t + μ (s ∆ t) := tsub_le_iff_left.mp le_measure_symmDiff
    _ ≤ (ν s + ν (t ∆ s)) + μ (s ∆ t) := by
      gcongr
      exact (h t ht).trans (tsub_le_iff_left.mp le_measure_symmDiff)
    _ ≤ ν s + ε := by
      rw [symmDiff_comm t s, add_assoc, add_comm (ν (s ∆ t))]
      exact add_le_add_right hst.le _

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
