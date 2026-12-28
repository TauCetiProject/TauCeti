/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Polynomial.Order
public import TauCeti.FieldTheory.RatFunc.RootIndex

/-!
# Divisors of polynomial and rational functions

On any set the meromorphic divisor of polynomial evaluation has finite support.
Its sum counts the roots in that set with multiplicity, so the divisor sum of a
rational function equals its root index.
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

namespace RatFunc

/-- The divisor of rational evaluation is the difference of the polynomial divisors. -/
theorem divisor_eval (f : RatFunc 𝕜) (s : Set 𝕜) :
    divisor (fun z ↦ eval (RingHom.id 𝕜) z f) s =
      divisor (fun z ↦ f.num.eval z) s - divisor (fun z ↦ f.denom.eval z) s := by
  by_cases hf : f = 0
  · simp [hf]
  simp_rw [eval_id_eq_div, div_eq_mul_inv]
  have ha (p : 𝕜[X]) : AnalyticOnNhd 𝕜 (fun z ↦ p.eval z) s :=
    (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ s)
  have hfin {p : 𝕜[X]} (hp : p ≠ 0) (z : 𝕜) (hz : z ∈ s) :
      meromorphicOrderAt (fun t ↦ p.eval t) z ≠ ⊤ := by
    rw [(ha p z hz).meromorphicOrderAt_eq, analyticOrderAt_eval hp]
    simp
  rw [divisor_fun_mul (ha f.num).meromorphicOn (ha f.denom).meromorphicOn.fun_inv
    (hfin (num_ne_zero hf)) ?_, divisor_fun_inv, sub_eq_add_neg]
  intro z hz
  simpa [fun_meromorphicOrderAt_inv] using hfin f.denom_ne_zero z hz

/-- Rational evaluation has a finitely supported divisor on every set. -/
theorem hasFiniteSupport_divisor_eval (f : RatFunc 𝕜) (s : Set 𝕜) :
    HasFiniteSupport (divisor (fun z ↦ eval (RingHom.id 𝕜) z f) s) := by
  rw [divisor_eval f, locallyFinsuppWithin.coe_sub]
  exact HasFiniteSupport.sub (f.num.hasFiniteSupport_divisor_eval s)
    (f.denom.hasFiniteSupport_divisor_eval s)

/-- The index on any set is the total meromorphic order there. -/
theorem rootIndex_eq_finsum_divisor (f : RatFunc 𝕜) (s : Set 𝕜) [DecidablePred (· ∈ s)] :
    f.rootIndex s = ∑ᶠ z, divisor (fun t ↦ eval (RingHom.id 𝕜) t f) s z := by
  rw [divisor_eval f]
  simp only [locallyFinsuppWithin.coe_sub, Pi.sub_apply]
  rw [finsum_sub_distrib (f.num.hasFiniteSupport_divisor_eval _)
    (f.denom.hasFiniteSupport_divisor_eval _), finsum_divisor_eval, finsum_divisor_eval]
  exact rootIndex_def s f

end RatFunc
