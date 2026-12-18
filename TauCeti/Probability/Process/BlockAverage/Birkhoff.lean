/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.BlockAverage.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Dynamics.BirkhoffSum.Average

/-!
# Birkhoff averages as prefix averages

Identifies Mathlib's `birkhoffAverage` of an arbitrary self-map `T` and observable `F` with the
`prefixAverage` of the iterated observable `i ↦ F ∘ T^[i]`. Keeping this bridge separate from
`TauCeti.Probability.Process.BlockAverage.Basic` lets elementary block-average consumers avoid
importing dynamical systems.
-/

public section

namespace TauCeti

namespace Probability

/-- **A Birkhoff average is a prefix average of the iterated observable.** For any self-map `T` and
any observable `F`, `birkhoffAverage R T F n` is the prefix average of `i ↦ F ∘ T^[i]`.

Nothing about any particular dynamical system enters: both sides are the same normalised sum. This
is the bridge from Mathlib's mean-ergodic theory, which speaks of Birkhoff averages, to the
block-average API, which speaks of averages of a process over a selection of coordinates. -/
theorem birkhoffAverage_eq_prefixAverage {R β E : Type*} [DivisionSemiring R]
    [AddCommMonoid E] [Module R E] [Module ℚ≥0 E] (T : β → β) (F : β → E) (n : ℕ) :
    birkhoffAverage R T F n = prefixAverage (fun i (x : β) => F (T^[i] x)) n := by
  rw [TauCeti.birkhoffAverage_eq_smul_sum_comp_iterate, prefixAverage_def,
    blockAverage_eq_smul_sum R]
  congr 1
  exact Finset.sum_range fun i => F ∘ T^[i]

end Probability

end TauCeti
