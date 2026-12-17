/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Complex.Log.Reciprocal
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.LFunction.OffAxis
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate

/-!
# Why conjugating a newform L-function reflects the argument

At height `π / (2 log 2)` the two factors of the conjugate second coefficient are
`-i / 2^x` and `i / 2^x`. If the second coefficient is nonzero, in particular if it is
nonreal, the discrepancy persists in the full sums for all sufficiently large `x`.
-/

open Complex Filter HeckeRing.GL2 UpperHalfPlane
open scoped ComplexConjugate

namespace TauCeti.Examples

/-- At height `π / (2 log 2)`, the difference between the value of the conjugate and the
conjugate value is eventually at least `|a₂| / 2^x` in absolute value. -/
example {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (f : Newform N k) :
    let s := (Real.pi : ℂ) / 2 * I / log 2
    ∀ᶠ x : ℝ in atTop, ‖(qExpansion 1 f.toCuspForm).coeff 2‖ ≤
      ‖(2 : ℂ) ^ (x : ℂ) * (ModularForm.L hk f.conj.toCuspForm (s + x) -
        conj (ModularForm.L hk f.toCuspForm (s + x)))‖ := by
  intro s
  by_cases ha : (qExpansion 1 f.toCuspForm).coeff 2 = 0
  · simp only [ha, norm_zero]
    exact Eventually.of_forall fun _ ↦ norm_nonneg _
  have hlog : log 2 ≠ 0 := Complex.log_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hs : (2 : ℂ) ^ s = I := by
    unfold s
    rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), mul_div_cancel₀ _ hlog,
      exp_pi_div_two_mul_I]
  have hs' : (2 : ℂ) ^ conj s = -I := by
    simpa only [Complex.ofReal_ofNat, hs, conj_I] using
      TauCeti.ofReal_cpow_conj (r := 2) (by norm_num) s
  have h := CuspForm.tendsto_two_cpow_mul_L_conj_sub hk f.toCuspForm s
  rw [← f.toCuspForm_conj, hs, hs', div_neg, sub_neg_eq_add, ← two_mul] at h
  refine h.norm.eventually (le_mem_nhds ?_)
  simpa using lt_two_mul_self (norm_pos_iff.mpr ha)

end TauCeti.Examples
