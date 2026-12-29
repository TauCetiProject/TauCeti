/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Noetherian
import TauCeti.RingTheory.PruferDomain.Overring

/-!
# The ring of all algebraic integers is a non-Noetherian Prüfer domain

The ring of all algebraic integers, the integral closure of `ℤ` in an algebraic closure of `ℚ`, is
a Prüfer domain by Krull's theorem (`TauCeti.isPruferDomain_integralClosure`). It is not
Noetherian (`TauCeti.isNoetherianRing_integralClosure_iff_isField`): every algebraic integer is the
square of an algebraic integer, so `(2) ⊊ (√2) ⊊ (√√2) ⊊ ⋯` never stabilizes. Hence it is not a
Dedekind domain either, so Prüfer domains need not be Noetherian.

More generally, the integral closure of a Prüfer domain `R` that is not a field in an
algebraically closed field containing it is a Prüfer domain that is not Noetherian.

## References

* F. Gotti, *Ideal theory and Prüfer domains: Prüfer domains II*, lecture notes, MIT,
  [author's page](https://math.mit.edu/~fgotti/docs/Courses/B.%20Ideal%20Theory/15.%20Prufer%20Domains%20II/Prufer%20Domains%20II.pdf):
  Theorem 9.
-/

namespace TauCeti

/-- The ring of all algebraic integers is a Prüfer domain. -/
example : IsPruferDomain (integralClosure ℤ (AlgebraicClosure ℚ)) := inferInstance

/-- The chain `(2) < (√2) < (√√2) < ⋯` in the ring of all algebraic integers. -/
example :
    ∃ r : ℕ → integralClosure ℤ (AlgebraicClosure ℚ), r 0 = 2 ∧
      (∀ n, r (n + 1) ^ 2 = r n) ∧ StrictMono fun n ↦ Ideal.span {r n} := by
  apply IsAbsolutelyIntegrallyClosed.exists_compatible_roots_strictMono_span_singleton
    le_rfl two_ne_zero
  have h := (isUnit_map_iff (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) 2).not.mpr
    (by norm_num [Int.isUnit_iff])
  simpa using h

/-- The ring of all algebraic integers is not Noetherian. -/
example : ¬IsNoetherianRing (integralClosure ℤ (AlgebraicClosure ℚ)) :=
  (isNoetherianRing_integralClosure_iff_isField ℤ _).not.2 Int.not_isField

/-- The ring of all algebraic integers is not a Dedekind domain. -/
example : ¬IsDedekindDomain (integralClosure ℤ (AlgebraicClosure ℚ)) := fun _ ↦
  (isNoetherianRing_integralClosure_iff_isField ℤ (AlgebraicClosure ℚ)).not.2 Int.not_isField
    inferInstance

/-- The integral closure of a Prüfer domain `R` that is not a field in an algebraically closed
field `L` containing it, such as an algebraic closure of its fraction field, is a Prüfer domain that
is not Noetherian. -/
example (R L : Type*) [CommRing R] [IsDomain R] [IsPruferDomain R] (hR : ¬IsField R) [Field L]
    [IsAlgClosed L] [Algebra R L] [FaithfulSMul R L] :
    IsPruferDomain (integralClosure R L) ∧ ¬IsNoetherianRing (integralClosure R L) :=
  ⟨inferInstance, (isNoetherianRing_integralClosure_iff_isField R L).not.2 hR⟩

end TauCeti
