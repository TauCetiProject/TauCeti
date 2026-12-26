/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Noetherian
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Overring

/-!
# The ring of all algebraic integers

The integral closure of `ℤ` in an algebraic closure of `ℚ` is a Prüfer domain by Krull's
theorem (`TauCeti.isPruferDomain_integralClosure`). The chain of principal ideals generated
by successive square roots of `2` shows why Noetherianity can fail when passing to the
integral closure in an infinite algebraic extension.
-/

namespace TauCeti

/-- The chain `(2) < (√2) < (√√2) < ⋯` in the ring of all algebraic integers. -/
example :
    ∃ r : ℕ → integralClosure ℤ (AlgebraicClosure ℚ), r 0 = 2 ∧
      (∀ n, r (n + 1) ^ 2 = r n) ∧ StrictMono fun n ↦ Ideal.span {r n} := by
  apply IsAbsolutelyIntegrallyClosed.exists_compatible_roots_strictMono_span_singleton
    le_rfl two_ne_zero
  have h := (isUnit_map_iff (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) 2).not.mpr
    (by norm_num [Int.isUnit_iff])
  simpa using h

/-- The ring of all algebraic integers separates Prüfer domains from Dedekind domains. -/
example :
    IsPruferDomain (integralClosure ℤ (AlgebraicClosure ℚ)) ∧
    ¬ IsNoetherianRing (integralClosure ℤ (AlgebraicClosure ℚ)) ∧
    ¬ IsDedekindDomain (integralClosure ℤ (AlgebraicClosure ℚ)) := by
  rw [isDedekindDomain_iff_isPruferDomain_and_isNoetherianRing,
    IsAbsolutelyIntegrallyClosed.isNoetherianRing_integralClosure_iff_isField]
  exact ⟨inferInstance, Int.not_isField, fun h ↦ Int.not_isField h.2⟩

end TauCeti
