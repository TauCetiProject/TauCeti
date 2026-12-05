/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.Prod

/-!
# Vanishing 2×2 determinant on pairs over a field

Characterizes scalar proportionality of two pairs `w, w' : k × k` over a field `k` (with `w' ≠ 0`)
via vanishing of the 2×2 determinant `w.1 * w'.2 - w.2 * w'.1`.

## Main results

* `Prod.exists_eq_smul_iff_det_eq_zero`: for `w' ≠ 0` in `k × k` over a field `k`, `w` is a scalar
  multiple of `w'` if and only if `w.1 * w'.2 - w.2 * w'.1 = 0`.
-/

public section

namespace Prod

/-- Over a field, a pair `w : k × k` is a scalar multiple of a nonzero pair `w' : k × k` if and
only if the 2×2 determinant `w.1 * w'.2 - w.2 * w'.1` vanishes. -/
theorem exists_eq_smul_iff_det_eq_zero {k : Type*} [Field k] {w w' : k × k} (hw' : w' ≠ 0) :
    (∃ a : k, w = a • w') ↔ w.1 * w'.2 - w.2 * w'.1 = 0 := by
  refine ⟨?_, fun hdet ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_right_comm, sub_self]
  · by_cases h : w'.1 = 0
    · have h₂ : w'.2 ≠ 0 := fun h₂ ↦ hw' (Prod.ext h h₂)
      refine ⟨w.2 / w'.2, Prod.ext ?_ (div_mul_cancel₀ w.2 h₂).symm⟩
      simpa [h, h₂] using hdet
    · refine ⟨w.1 / w'.1, Prod.ext (div_mul_cancel₀ w.1 h).symm ?_⟩
      rw [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h]
      exact (sub_eq_zero.mp hdet).symm

end Prod
