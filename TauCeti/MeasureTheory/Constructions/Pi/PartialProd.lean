/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Partial products under a product measure

The partial products `(1, y₀, y₀ y₁, …, y₀ ⋯ yₙ₋₁)` of a tuple `y : Fin n → M` in a measurable
monoid, Mathlib's `Fin.partialProd y`, are the positions of a walk whose steps are the entries of
`y`. When the steps are independent, that is, when `y` has a product law, the walk of length
`n + 1` is the walk of length `n` followed by one more independent step. This file records the
measurability of the partial products and this last-step decomposition for integrals of
nonnegative functions.

## Main statements

* `Fin.measurable_partialProd`, `Fin.measurable_partialSum`: the tuple of partial products (sums)
  is a measurable function of the tuple.
* `MeasureTheory.lintegral_pi_partialProd_succ`, `MeasureTheory.lintegral_pi_partialSum_succ`:
  under a product measure on `Fin (n + 1) → M`, integrate the last step first.
-/

public section

open MeasureTheory

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]

/-- The tuple of partial products is a measurable function of the tuple of factors. -/
@[to_additive (attr := fun_prop) /-- The tuple of partial sums is a measurable function of the
tuple of summands. -/]
theorem Fin.measurable_partialProd {n : ℕ} :
    Measurable (Fin.partialProd : (Fin n → M) → Fin (n + 1) → M) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.partialProd_succ]
    exact ih.mul (measurable_pi_apply k)

namespace MeasureTheory

/-- Under a product measure, the partial products of `n + 1` factors are the partial products of
the first `n` factors, followed by the product of the last of these with one more independent
factor. -/
@[to_additive /-- Under a product measure, the partial sums of `n + 1` summands are the partial
sums of the first `n` summands, followed by the sum of the last of these and one more independent
summand. -/]
theorem lintegral_pi_partialProd_succ {n : ℕ} (μ : Fin (n + 1) → Measure M)
    [∀ i, SigmaFinite (μ i)] {F : (Fin (n + 2) → M) → ENNReal} (hF : Measurable F) :
    ∫⁻ y, F (Fin.partialProd y) ∂Measure.pi μ =
      ∫⁻ y, ∫⁻ z, F (Fin.snoc (Fin.partialProd y) (Fin.partialProd y (Fin.last n) * z))
        ∂μ (Fin.last n) ∂Measure.pi fun i : Fin n ↦ μ i.castSucc := by
  have hsnoc (y : Fin n → M) (z : M) : Fin.partialProd (Fin.snoc y z : Fin (n + 1) → M) =
      Fin.snoc (Fin.partialProd y) (Fin.partialProd y (Fin.last n) * z) := by
    have hinit (k : Fin (n + 1)) :
        Fin.partialProd (Fin.snoc y z : Fin (n + 1) → M) k.castSucc = Fin.partialProd y k := by
      rw [← Fin.partialProd_init, Fin.init_snoc]
    refine funext fun k ↦ Fin.lastCases ?_ (fun k ↦ ?_) k
    · rw [Fin.snoc_last, ← Fin.succ_last, Fin.partialProd_succ, hinit, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, hinit]
  have h := (measurePreserving_piFinSuccAbove μ (Fin.last n)).symm
  refine (h.lintegral_comp (hF.comp Fin.measurable_partialProd)).symm.trans ?_
  rw [lintegral_prod_symm' _ (by fun_prop)]
  simp [MeasurableEquiv.piFinSuccAbove, hsnoc]

end MeasureTheory
