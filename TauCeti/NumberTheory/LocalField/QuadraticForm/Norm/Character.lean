/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Norm.Character
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity

/-!
# The norm character of `K[√d]` over a nonarchimedean local field

Let `K` be a nonarchimedean local field with `2 ≠ 0`. The local Hilbert symbol is multiplicative
in its second argument (`TauCeti.hilbertSymbol_mul_right`), so the quadratic norm subgroup of
every `d ∈ Kˣ` has index dividing two. Hence the norm character of `K[√d] = QuadraticAlgebra K d 0`,
a field when `d` is not a square and split otherwise, is the Hilbert symbol `a ↦ (d, a)`
(`TauCeti.normCharacter_quadraticAlgebra_apply_of_two_ne_zero`).

## References

* J. S. Milne, *Class Field Theory*, Chapter III, Theorem 4.4(d) and Remark 4.5.
* J.-P. Serre, *Local Fields*, Chapter XIV, §§1–2.
-/

public section

noncomputable section

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The norm character of `K[√d]` is the Hilbert symbol** `a ↦ (d, a)`, when `2 ≠ 0` in `K`: the
Hilbert symbol is then multiplicative in its second argument (`hilbertSymbol_mul_right`), so the
quadratic norm subgroup of `d` has index dividing two. -/
theorem normCharacter_quadraticAlgebra_apply_of_two_ne_zero (h2 : (2 : K) ≠ 0) (d a : Kˣ) :
    normCharacter K (QuadraticAlgebra K (d : K) 0) a = hilbertSymbol d a :=
  normCharacter_quadraticAlgebra_apply d
    ((hilbertSymbol_mul_iff_quadraticNormSubgroup_index_dvd_two d).1
      (hilbertSymbol_mul_right h2 d)) a

end TauCeti
