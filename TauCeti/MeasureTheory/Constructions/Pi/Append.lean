/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Concatenating tuples preserves product measures

For σ-finite measures `μ i` on `T`, `i : Fin (m + k)`, concatenation of tuples
`(s, u) ↦ Fin.append s u` carries the product of `Measure.pi` over the first `m` factors and
`Measure.pi` over the last `k` factors to `Measure.pi μ` on `Fin (m + k) → T`. It lets an integral
over `Fin (m + k) → T` be computed by Fubini's theorem over the first `m` and the last `k`
coordinates. Appending a single coordinate, `(s, t) ↦ Fin.snoc s t`, likewise carries the product of
`Measure.pi` over the first `k` factors and the last factor to `Measure.pi μ` on `Fin (k + 1) → T`.
-/

public section

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T]

/-- Concatenation of tuples carries the product of the product measures over the first `m` and
the last `k` coordinates to the product measure over all `m + k` coordinates. -/
theorem measurePreserving_finAppend {m k : ℕ} (μ : Fin (m + k) → Measure T)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2)
      ((Measure.pi fun i ↦ μ (Fin.castAdd k i)).prod (Measure.pi fun j ↦ μ (Fin.natAdd m j)))
      (Measure.pi μ) := by
  -- Concatenation is reindexing along `finSumFinEquiv` after merging the two tuples.
  have h := (measurePreserving_piCongrLeft (α := fun _ ↦ T) μ finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm fun b ↦ μ (finSumFinEquiv b))
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
  convert h using 1
  funext z i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;>
    simp [MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_apply_eq_cast]

/-- Appending a coordinate to a tuple carries the product of the product measure over the first
`k` coordinates and the last measure to the product measure over all `k + 1` coordinates. -/
theorem measurePreserving_finSnoc {k : ℕ} (μ : Fin (k + 1) → Measure T)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : (Fin k → T) × T ↦ (Fin.snoc z.1 z.2 : Fin (k + 1) → T))
      ((Measure.pi fun i : Fin k ↦ μ i.castSucc).prod (μ (Fin.last k))) (Measure.pi μ) := by
  -- This is `MeasurableEquiv.piFinSuccAbove` at the last index, read backwards.
  have h := (measurePreserving_piFinSuccAbove μ (Fin.last k)).symm.comp
    (Measure.measurePreserving_swap (μ := Measure.pi fun i ↦ μ ((Fin.last k).succAbove i))
      (ν := μ (Fin.last k)))
  simp only [Fin.succAbove_last] at h
  convert h using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

end MeasureTheory
