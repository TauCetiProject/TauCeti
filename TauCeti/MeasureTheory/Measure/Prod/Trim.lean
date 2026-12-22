/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Trim

/-!
# Restricting a product measure to a product of sub-σ-algebras

Let `m ≤ mα` and `m' ≤ mβ` be sub-σ-algebras on which `μ` and `ν` are σ-finite. The restriction of
`μ ⊗ ν` to `m ⊗ m'` is the product of the restrictions of `μ` and `ν`
(`MeasureTheory.trim_prod`); in particular it is σ-finite
(`MeasureTheory.sigmaFinite_trim_prod`).
-/

public section

namespace MeasureTheory

variable {α β : Type*} {m mα : MeasurableSpace α} {m' mβ : MeasurableSpace β}

/-- The identity is measure preserving from `μ` to its restriction to a sub-σ-algebra. -/
theorem measurePreserving_id_trim (hm : m ≤ mα) (μ : Measure α) :
    @MeasurePreserving α α mα m id μ (μ.trim hm) :=
  @MeasurePreserving.mk α α mα m id μ (μ.trim hm) (measurable_id'' hm) (trim_eq_map hm).symm

variable {μ : Measure α} {ν : Measure β}

/-- **The restriction of a product measure.** If `μ` is σ-finite on `m` and `ν` on `m'`, the
restriction of `μ ⊗ ν` to `m ⊗ m'` is the product of the restrictions. -/
theorem trim_prod (hm : m ≤ mα) (hm' : m' ≤ mβ) [SigmaFinite (μ.trim hm)]
    [SigmaFinite (ν.trim hm')] :
    (μ.prod ν).trim (MeasurableSpace.prod_mono hm hm') =
      @Measure.prod α β m m' (μ.trim hm) (ν.trim hm') := by
  have := SigmaFinite.of_trim (μ := ν) hm'
  exact (@Measure.prod_eq α β m m' (μ.trim hm) _ (ν.trim hm') _ _ fun s t hs ht ↦ by
    rw [trim_measurableSet_eq _ (hs.prod ht), trim_measurableSet_eq hm hs,
      trim_measurableSet_eq hm' ht, Measure.prod_prod]).symm

/-- If `μ` is σ-finite on `m` and `ν` on `m'`, then `μ ⊗ ν` is σ-finite on `m ⊗ m'`. -/
theorem sigmaFinite_trim_prod (hm : m ≤ mα) (hm' : m' ≤ mβ) [SigmaFinite (μ.trim hm)]
    [SigmaFinite (ν.trim hm')] :
    SigmaFinite ((μ.prod ν).trim (MeasurableSpace.prod_mono hm hm')) := by
  rw [trim_prod]
  infer_instance

end MeasureTheory
