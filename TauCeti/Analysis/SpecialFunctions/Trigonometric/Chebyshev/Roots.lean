/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Chebyshev points of the first kind

The Chebyshev points of the first kind are `chebyshevRoot n i = cos ((2 i + 1) π / (2 n))`. For
`i < n` they are the `n` zeros of the Chebyshev polynomial `T n`, they are distinct, and they lie
in `[-1, 1]`.

These points are not Mathlib's `Polynomial.Chebyshev.node n i = cos (i π / n)`, which are the
extreme points of `T n` on `[-1, 1]`.

## Main declarations

* `TauCeti.chebyshevRoot`: the Chebyshev points of the first kind.
* `TauCeti.eval_T_real_chebyshevRoot`: for `n ≠ 0`, every `chebyshevRoot n i` is a zero of
  `T n`.
* `TauCeti.chebyshevRoot_injOn`: the points `chebyshevRoot n i`, `i < n`, are distinct.
* `TauCeti.chebyshevRoot_mem_Icc`: every `chebyshevRoot n i` lies in `[-1, 1]`.
* `TauCeti.roots_T_real_eq_map_chebyshevRoot`: the roots of `T n` over `ℝ` are the points
  `chebyshevRoot n i`, `i < n`, each with multiplicity one.

## References

The identification of the points with the roots of `T n` comes from Mathlib's
`Polynomial.Chebyshev.roots_T_real` and `Polynomial.Chebyshev.roots_T_real_nodup` in
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/RootsExtrema.lean` (Yuval Filmus).
-/

public section

noncomputable section

namespace TauCeti

open Polynomial Polynomial.Chebyshev Real

/-- The Chebyshev points of the first kind: `chebyshevRoot n i = cos ((2 i + 1) π / (2 n))`.
For `i < n` these are the `n` zeros of `T n`. -/
def chebyshevRoot (n i : ℕ) : ℝ :=
  cos ((2 * i + 1) * π / (2 * n))

/-- The defining formula of `chebyshevRoot`. -/
@[simp]
theorem chebyshevRoot_def (n i : ℕ) :
    chebyshevRoot n i = cos ((2 * i + 1) * π / (2 * n)) :=
  (rfl)

/-- Every Chebyshev point lies in `[-1, 1]`. -/
theorem chebyshevRoot_mem_Icc (n i : ℕ) : chebyshevRoot n i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebyshevRoot_def]
  exact cos_mem_Icc _

/-- The Chebyshev points `chebyshevRoot n i`, `i < n`, are distinct. -/
theorem chebyshevRoot_injOn (n : ℕ) : Set.InjOn (chebyshevRoot n) (Finset.range n) := by
  rw [funext (chebyshevRoot_def n)]
  exact (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)

/-- The roots of `T n` over `ℝ` are the Chebyshev points `chebyshevRoot n i`, `i < n`, each with
multiplicity one. -/
theorem roots_T_real_eq_map_chebyshevRoot (n : ℕ) :
    (T ℝ n).roots = (Multiset.range n).map (chebyshevRoot n) := by
  rw [roots_T_real, ← funext (chebyshevRoot_def n),
    Finset.image_val_of_injOn (chebyshevRoot_injOn n), Finset.range_val]

/-- For `n ≠ 0`, every Chebyshev point `chebyshevRoot n i` is a zero of `T n`. -/
theorem eval_T_real_chebyshevRoot {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    (T ℝ n).eval (chebyshevRoot n i) = 0 := by
  rw [chebyshevRoot_def, T_real_cos, cos_eq_zero_iff]
  refine ⟨i, ?_⟩
  field_simp
  push_cast
  ring

end TauCeti
