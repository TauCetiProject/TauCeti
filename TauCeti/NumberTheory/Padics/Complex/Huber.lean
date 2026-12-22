/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair

import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Integral elements of the p-adic complex numbers

The valuation subring `𝓞_ℂ_[p]` is the ring of power-bounded elements of `ℂ_[p]`, so it
is a ring of integral elements in the sense of Huber.
-/

public section

open TauCeti.Huber

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- The valuation subring of `ℂ_p` is a ring of integral elements. -/
theorem isRingOfIntegralElements :
    IsRingOfIntegralElements (𝓞_ℂ_[p]).toSubring := by
  have h : (𝓞_ℂ_[p]).toSubring = powerBoundedSubring ℂ_[p] := by
    ext z
    exact PadicComplexInt.mem_iff_norm_le_one.trans
      (isPowerBounded_iff_norm_le_one.symm.trans mem_powerBoundedSubring.symm)
  rw [h]
  exact isRingOfIntegralElements_powerBoundedSubring ℂ_[p]

end TauCeti.PadicComplexInt
