/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.OfDigits
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.RecursiveIn

/-!
# Computability of dyadic truncations

For any set `A : Set ℕ`, the `k`-bit binary truncation numerator `A.dyadicNum k` (defined in
`TauCeti.Analysis.Real.OfDigits`) satisfies the recurrence
`A.dyadicNum (k + 1) = 2 * A.dyadicNum k + A.indicator 1 k` and is therefore computable in the
oracle `A.oracle`.

## Main results

* `Set.computableIn_dyadicNum`: `A.dyadicNum` is computable in `{A.oracle}`.
-/

public section

namespace Set

/-- `A.dyadicNum` is computable in the oracle `A.oracle`. -/
theorem computableIn_dyadicNum (A : Set ℕ) : ComputableIn {A.oracle} A.dyadicNum := by
  have hind : ComputableIn {A.oracle} (A.indicator (1 : ℕ → ℕ)) := A.computableIn_indicator
  let hstep : ℕ → ℕ × ℕ → ℕ := fun _ p => 2 * p.2 + A.indicator 1 p.1
  have hh : ComputableIn₂ {A.oracle} hstep :=
    Primrec.nat_add.computableIn.comp
      ((Primrec.nat_mul.computableIn.comp
        ((ComputableIn.const 2).pair (ComputableIn.snd.comp ComputableIn.snd))).pair
        (hind.comp (ComputableIn.fst.comp ComputableIn.snd)))
  refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hh).of_eq fun k => ?_
  have hrec : ∀ m, Nat.rec 0 (fun n b => hstep k (n, b)) m = A.dyadicNum m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => simp [hstep, ihm]
  exact hrec k

end Set
