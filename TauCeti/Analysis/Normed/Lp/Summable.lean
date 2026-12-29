/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Absolute summability from ℓᵖ summability

`Summable.of_norm_rpow_of_le_one` applies the inclusion `Memℓp.of_exponent_ge` to a family
of norms, with the exponent given as a real number.
-/

public section

/-- For `0 ≤ p ≤ 1`, summability of the `p`-th powers of the norms implies absolute summability. -/
theorem Summable.of_norm_rpow_of_le_one {ι : Type*} {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {g : ∀ i, E i} {p : ℝ}
    (hg : Summable fun i ↦ ‖g i‖ ^ p) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Summable fun i ↦ ‖g i‖ := by
  have hm : Memℓp (fun i ↦ ‖g i‖) (ENNReal.ofReal p) :=
    memℓp_gen (by simpa [hp] using hg)
  have he : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp1
  exact (hm.of_exponent_ge he).summable_of_one
