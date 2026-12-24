/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concatenating tuples preserves product measures

For σ-finite measures `μ i` on `T`, `i : Fin (m + k)`, concatenation of tuples
`(s, u) ↦ Fin.append s u` carries the product of `Measure.pi` over the first `m` factors and
`Measure.pi` over the last `k` factors to `Measure.pi μ` on `Fin (m + k) → T`. It lets an integral
over `Fin (m + k) → T` be computed by Fubini's theorem over the first `m` and the last `k`
coordinates.

It also gives the measurability of functions of the first coordinates: if `H (Fin.take k hk x)` is
almost everywhere strongly measurable for the product measure on `Fin n → T`, then so is `H` for the
product of the first `k` factors, provided that no other factor is zero
(`MeasureTheory.AEStronglyMeasurable.of_comp_finTake`).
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

/-- A function of the first `k` of `n` coordinates that is almost everywhere strongly measurable for
the product of `n` σ-finite measures is so, as a function on `Fin k → T`, for the product of the
first `k` of them. The discarded measures must be nonzero: otherwise the product of all `n` measures
is zero, and the hypothesis on `H` is empty. -/
protected theorem AEStronglyMeasurable.of_comp_finTake {X : Type*} [TopologicalSpace X] {k n : ℕ}
    {hk : k ≤ n} {μ : Fin n → Measure T} [∀ i, SigmaFinite (μ i)] {H : (Fin k → T) → X}
    (hH : AEStronglyMeasurable (fun x ↦ H (Fin.take k hk x)) (Measure.pi μ))
    (hμ : ∀ i : Fin n, k ≤ i → μ i ≠ 0) :
    AEStronglyMeasurable H (Measure.pi fun i ↦ μ (Fin.castLE hk i)) := by
  -- Under the splitting of a tuple into prefix and suffix, this is a function of the prefix.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsuffix : Measure.pi (fun j : Fin m ↦ μ (Fin.natAdd k j)) ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, Measure.pi_univ, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ Measure.measure_univ_ne_zero.2 (hμ _ (Fin.le_coe_natAdd k j))
  refine .of_comp_fst (ν := Measure.pi fun j : Fin m ↦ μ (Fin.natAdd k j)) ?_ hsuffix
  convert hH.comp_measurePreserving (measurePreserving_finAppend μ) using 1
  · funext z
    exact congrArg H ((Fin.take_append_left k le_rfl z.1 z.2).trans (Fin.take_eq_self z.1)).symm
  · rfl

end MeasureTheory
