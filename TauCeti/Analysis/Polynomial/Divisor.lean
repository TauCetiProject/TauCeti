/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Polynomial.Order

/-!
# Divisors of polynomial functions

On any set the meromorphic divisor of polynomial evaluation has finite support.
Its sum counts the roots in that set with multiplicity, allowing polynomial root counts
to be combined with divisor arithmetic for quotients.
-/

public noncomputable section

open Polynomial MeromorphicOn Function

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace Polynomial

/-- The divisor of a polynomial has finite support even on a noncompact set. -/
theorem hasFiniteSupport_divisor_eval (p : 𝕜[X]) (s : Set 𝕜) :
    HasFiniteSupport (divisor (fun z ↦ p.eval z) s) := by
  classical
  by_cases hp : p = 0
  · simp [hp, HasFiniteSupport]
  have h : AnalyticOnNhd 𝕜 (fun z ↦ p.eval z) s :=
    (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ s)
  refine p.roots.toFinset.finite_toSet.subset (h.support_divisor_subset fun z _ hz ↦ ?_)
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)

/-- The sum of the polynomial divisor counts roots in the domain with multiplicity. -/
theorem finsum_divisor_eval (p : 𝕜[X]) (s : Set 𝕜) [DecidablePred (· ∈ s)] :
    ∑ᶠ z, divisor (fun t ↦ p.eval t) s z = ((p.roots.filter (· ∈ s)).card : ℤ) := by
  rw [← finsum_mem_analyticOrderNatAt_eval, finsum_mem_def]
  refine Eq.trans ?_ ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective
    Nat.cast_injective _).symm
  refine finsum_congr fun z ↦ ?_
  by_cases hz : z ∈ s
  · have h : AnalyticOnNhd 𝕜 (fun t ↦ p.eval t) s :=
      (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ s)
    rw [Set.indicator_of_mem hz, h.meromorphicOn.divisor_eq_analyticOrderNatAt (h z hz) hz]
    rw [Nat.coe_castAddMonoidHom]
  · rw [Set.indicator_of_notMem hz, locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, map_zero]

end Polynomial
