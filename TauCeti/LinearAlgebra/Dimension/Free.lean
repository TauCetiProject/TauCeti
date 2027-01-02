/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Ranks over commutative rings, without assuming nontriviality

Mathlib's `Module.finrank_mul_finrank` assumes the strong rank condition for both rings of the
tower. A commutative ring satisfies it exactly when it is nontrivial, and the tower law also holds
for trivial rings, so over commutative rings no such hypothesis is needed
(`Module.finrank_mul_finrank_of_commRing`).

In the same way, over any commutative semiring, the line spanned by a vector `x` has rank one as
soon as `r ↦ r • x` is injective (`Module.finrank_span_singleton_of_injective`).
-/

public section

namespace Module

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

/-- The line spanned by a vector `x` has rank one if `r ↦ r • x` is injective. The commutative
semiring is not assumed to be nontrivial. Over a division ring, where injectivity means `x ≠ 0`,
this is Mathlib's `finrank_span_singleton`. -/
theorem finrank_span_singleton_of_injective {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {x : M} (hx : Function.Injective (LinearMap.toSpanSingleton R M x)) :
    finrank R (Submodule.span R {x}) = 1 := by
  cases subsingleton_or_nontrivial R
  · exact finrank_subsingleton
  · rw [← LinearMap.range_toSpanSingleton, LinearMap.finrank_range_of_inj hx, finrank_self]

end Module
