/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Free modules of finite rank and the tower law over commutative rings

`Module.finite_of_free_of_finrank_pos`: a free module of positive finite rank over any semiring,
including the trivial one, is finite.

Mathlib's `Module.finrank_mul_finrank` assumes the strong rank condition for both rings of the
tower. A commutative ring satisfies it exactly when it is nontrivial, and the tower law also holds
for trivial rings, so over commutative rings no such hypothesis is needed
(`Module.finrank_mul_finrank_of_commRing`).
-/

public section

namespace Module

/-- A free module of positive `finrank` over a semiring is finite. Mathlib's
`Module.finite_of_finrank_pos` needs the strong rank condition, which excludes the zero ring. -/
theorem finite_of_free_of_finrank_pos {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] (h : 0 < finrank R M) : Module.Finite R M :=
  finite_of_rank_eq_nat ((Cardinal.toNat_eq_iff h.ne').mp rfl)

/-- **Tower law over commutative rings.** If `S` is a free `R`-module and `M` is a free `S`-module,
then `finrank R S * finrank S M = finrank R M`. Neither ring is assumed to be nontrivial. -/
theorem finrank_mul_finrank_of_commRing (R S M : Type*) [CommRing R] [CommRing S]
    [AddCommMonoid M] [Module R S] [Module S M] [Module R M] [IsScalarTower R S M]
    [Module.Free R S] [Module.Free S M] :
    finrank R S * finrank S M = finrank R M := by
  cases subsingleton_or_nontrivial S
  · have := Module.subsingleton S M
    cases subsingleton_or_nontrivial R
    · simp
    · simp [finrank_eq_zero_of_subsingleton]
  · have : Nontrivial R := Module.nontrivial R S
    exact finrank_mul_finrank R S M

end Module
