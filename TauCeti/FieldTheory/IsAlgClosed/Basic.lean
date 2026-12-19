/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Splitting off a linear factor over an algebraically closed field

Over an algebraically closed field a polynomial of degree `n + 1` has a root `σ`
(`IsAlgClosed.exists_root`), so it is `q * (X - C σ)` for a nonzero `q` of degree `n`. This is the
step of an induction on the degree that peels off one linear factor at a time.

## Main results

* `Polynomial.exists_eq_mul_X_sub_C_of_natDegree_eq_add_one`: a polynomial of degree `n + 1` over
  an algebraically closed field is `q * (X - C σ)` with `q ≠ 0` of degree `n`.
-/

public section

namespace Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field a polynomial of degree `n + 1` is `q * (X - C σ)` for a
nonzero polynomial `q` of degree `n`. -/
theorem exists_eq_mul_X_sub_C_of_natDegree_eq_add_one {p : k[X]} {n : ℕ}
    (hn : p.natDegree = n + 1) : ∃ σ q, p = q * (X - C σ) ∧ q.natDegree = n ∧ q ≠ 0 := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree (by rintro rfl; simp at hn), hn]; exact_mod_cast Nat.succ_ne_zero n)
  have hp : (X - C σ) * (p /ₘ (X - C σ)) = p := mul_divByMonic_eq_iff_isRoot.mpr hσ
  refine ⟨σ, p /ₘ (X - C σ), by rw [mul_comm, hp], ?_, ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_sub_C σ), natDegree_X_sub_C, hn, Nat.add_sub_cancel]
  · intro h0
    rw [h0, mul_zero] at hp
    simp [← hp] at hn

end Polynomial
