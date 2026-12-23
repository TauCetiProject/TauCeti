/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.AdicCompletion.DerivedComplete

/-!
# Checks for derived completeness of modules

These examples exercise derived `p`-completeness over the `p`-adic integers. The ring `ℤ_[p]` and
every product of copies of it are derived `p`-complete, but the countable direct sum is not,
although each of its summands is. Derived completeness is therefore not a condition that can be
tested summand by summand. Placed in a single degree of the derived category `D(ℤ_[p])`, `ℤ_[p]`
is derived `p`-complete (degree zero) and `⊕_ℕ ℤ_[p]` is not (degree one).

The telescope maps on sequences of integers are computed for `f = 0`, where the map is the identity,
for `f = 1`, where both constant sequences `0` and `1` lie in the kernel, and for `f = 2`, where the
constant sequence `-1` is sent to the constant sequence `1`. The last value fixes the sign in
`xₙ - f xₙ₊₁`; with a sum in place of the difference it would be `-3`.
-/

universe w

namespace TauCeti.Examples

variable (p : ℕ) [Fact p.Prime]

-- The `p`-adic integers are classically, hence derived, `p`-complete.
example : IsDerivedComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact .of_isAdicComplete

-- A countable product of copies of `ℤ_[p]` is derived `p`-complete.
example : IsDerivedComplete (Ideal.span {(p : ℤ_[p])}) (ℕ → ℤ_[p]) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact .pi fun _ ↦ .of_isAdicComplete

-- The countable direct sum `⊕_ℕ ℤ_[p]` is not derived `p`-complete.
example : ¬IsDerivedComplete (Ideal.span {(p : ℤ_[p])}) (ℕ →₀ ℤ_[p]) :=
  not_isDerivedComplete_finsupp (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _))
    PadicInt.p_nonunit

-- Every module is derived complete for the zero ideal, and only the zero module for the unit
-- ideal.
example : IsDerivedComplete (⊥ : Ideal ℤ) ℚ := isDerivedComplete_bot

example : ¬IsDerivedComplete (⊤ : Ideal ℤ) ℤ := by
  rw [isDerivedComplete_top_iff]
  exact not_subsingleton ℤ

-- The telescope map of `0` is the identity.
example : telescope ℤ (0 : ℤ) = LinearMap.id := by
  ext x n
  simp

-- The constant sequences `0` and `1` lie in the kernel of the telescope map of `1`.
example : telescope ℤ (1 : ℤ) (fun _ ↦ 0) = 0 ∧ telescope ℤ (1 : ℤ) (fun _ ↦ 1) = 0 := by
  constructor <;> ext n <;> simp

-- The telescope map of `2` sends the constant sequence `-1` to the constant sequence `1`.
example : telescope ℤ (2 : ℤ) (fun _ ↦ -1) = fun _ ↦ 1 := by
  ext n
  norm_num [telescope_apply]

section DerivedCategory

open DerivedCategory

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ_[p])]

-- `ℤ_[p]`, placed in degree zero, is derived `p`-complete in `D(ℤ_[p])`.
example : derivedComplete (Ideal.span {(p : ℤ_[p])})
    ((singleFunctor (ModuleCat ℤ_[p]) 0).obj (.of ℤ_[p] ℤ_[p])) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact derivedComplete_singleFunctor_of_isAdicComplete

-- `⊕_ℕ ℤ_[p]`, placed in degree one, is not derived `p`-complete in `D(ℤ_[p])`.
example : ¬derivedComplete (Ideal.span {(p : ℤ_[p])})
    ((singleFunctor (ModuleCat ℤ_[p]) 1).obj (.of ℤ_[p] (ℕ →₀ ℤ_[p]))) := by
  rw [derivedComplete_singleFunctor_iff]
  exact not_isDerivedComplete_finsupp (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _))
    PadicInt.p_nonunit

end DerivedCategory

end TauCeti.Examples
