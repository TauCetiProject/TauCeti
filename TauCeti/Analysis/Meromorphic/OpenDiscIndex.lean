/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.Analysis.Polynomial.Divisor
public import TauCeti.FieldTheory.RatFunc.RootIndex

/-!
# The open-disc index of a rational function

The number of zeros minus the number of poles in the open unit disc counts multiplicities
and ignores boundary factors. For a nonzero rational function one can compute
this integer from any polynomial presentation, even before cancelling
common factors. It also equals the sum of the meromorphic divisor of the evaluated function.
The latter comparison uses orders of germs, so values assigned at poles do not affect it.

## References

Hongjie Yu, *Comptage des systèmes locaux ℓ-adiques sur une courbe*,
[arXiv:1807.04659v5](https://arxiv.org/abs/1807.04659v5), Corollary 6.1.2, p. 43.
-/

public noncomputable section

open Polynomial MeromorphicOn Function

namespace RatFunc

section Disc

variable {𝕜 : Type*} [Field 𝕜] [Norm 𝕜]

/-- Zeros minus poles in the open unit disc, counted with multiplicity.
The value at the zero function is conventionally zero. -/
def openDiscIndex (f : RatFunc 𝕜) : ℤ :=
  f.rootIndex {z | ‖z‖ < 1}

theorem openDiscIndex_def (f : RatFunc 𝕜) :
    f.openDiscIndex = ((f.num.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) -
      (f.denom.roots.filter fun z ↦ ‖z‖ < 1).card :=
  rootIndex_def {z | ‖z‖ < 1} f

variable {f g : RatFunc 𝕜} {p q : 𝕜[X]}

/-- Compute the index directly on an arbitrary nonzero polynomial fraction. -/
theorem openDiscIndex_algebraMap_div (hp : p ≠ 0) (hq : q ≠ 0) :
    (algebraMap 𝕜[X] (RatFunc 𝕜) p / algebraMap 𝕜[X] (RatFunc 𝕜) q).openDiscIndex =
      ((p.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) - (q.roots.filter fun z ↦ ‖z‖ < 1).card :=
  rootIndex_algebraMap_div {z | ‖z‖ < 1} hp hq

@[simp] theorem openDiscIndex_zero : (0 : RatFunc 𝕜).openDiscIndex = 0 :=
  rootIndex_zero {z | ‖z‖ < 1}

@[simp] theorem openDiscIndex_one : (1 : RatFunc 𝕜).openDiscIndex = 0 :=
  rootIndex_one {z | ‖z‖ < 1}

/-- Open-disc indices add under multiplication of nonzero rational functions. -/
theorem openDiscIndex_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).openDiscIndex = f.openDiscIndex + g.openDiscIndex :=
  rootIndex_mul {z | ‖z‖ < 1} hf hg

/-- Inversion interchanges zeros and poles in the disc. -/
@[simp] theorem openDiscIndex_inv (f : RatFunc 𝕜) :
    f⁻¹.openDiscIndex = -f.openDiscIndex :=
  rootIndex_inv {z | ‖z‖ < 1} f

/-- The index of a quotient is the difference of the indices of its nonzero terms. -/
theorem openDiscIndex_div (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).openDiscIndex = f.openDiscIndex - g.openDiscIndex :=
  rootIndex_div {z | ‖z‖ < 1} hf hg

@[simp] theorem openDiscIndex_algebraMap (p : 𝕜[X]) :
    (algebraMap 𝕜[X] (RatFunc 𝕜) p).openDiscIndex =
      ((p.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) :=
  rootIndex_algebraMap {z | ‖z‖ < 1} p

@[simp] theorem openDiscIndex_C (a : 𝕜) : (C a).openDiscIndex = 0 :=
  rootIndex_C {z | ‖z‖ < 1} a

@[simp] theorem openDiscIndex_X_sub_C (a : 𝕜) :
    (X - C a).openDiscIndex = if ‖a‖ < 1 then 1 else 0 :=
  rootIndex_X_sub_C {z | ‖z‖ < 1} a

end Disc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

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

/-- The index is the total meromorphic order in the open unit disc. -/
theorem openDiscIndex_eq_finsum_divisor (f : RatFunc 𝕜) :
    f.openDiscIndex = ∑ᶠ z, divisor (fun t ↦ eval (RingHom.id 𝕜) t f) {t | ‖t‖ < 1} z :=
  rootIndex_eq_finsum_divisor f {z | ‖z‖ < 1}

section Checks

variable {K : Type*} [NormedField K]

@[simp] theorem openDiscIndex_X : (X : RatFunc K).openDiscIndex = 1 := by
  simpa using openDiscIndex_X_sub_C (0 : K)

example : (X - 1 : RatFunc K).openDiscIndex = 0 := by
  simpa using openDiscIndex_X_sub_C (1 : K)

example : (1 / X : RatFunc K).openDiscIndex = -1 := by simp

example : (X / X : RatFunc K).openDiscIndex = 0 := by simp [X_ne_zero]

end Checks

end RatFunc
