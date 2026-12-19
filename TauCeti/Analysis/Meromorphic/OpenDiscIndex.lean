/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.Analysis.Polynomial.Divisor
public import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# The open-disc index of a rational function

The number of zeros minus the number of poles in the open unit disc counts multiplicities
and ignores boundary factors (Hongjie Yu, Corollary 6.1.2, p. 43). For a nonzero rational function
one can compute this integer from any polynomial presentation, even before cancelling
common factors. It also equals the sum of the meromorphic divisor of the evaluated function.
The latter comparison uses orders of germs, so values assigned at poles do not affect it.
-/

public noncomputable section

open Polynomial MeromorphicOn Function

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

namespace RatFunc

/-- Zeros minus poles in the open unit disc, counted with multiplicity.
The value at the zero function is conventionally zero. -/
def openDiscIndex (f : RatFunc 𝕜) : ℤ :=
  ((f.num.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) -
    (f.denom.roots.filter fun z ↦ ‖z‖ < 1).card

theorem openDiscIndex_def (f : RatFunc 𝕜) :
    f.openDiscIndex = ((f.num.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) -
      (f.denom.roots.filter fun z ↦ ‖z‖ < 1).card := (rfl)

variable {f g : RatFunc 𝕜} {p q : 𝕜[X]}

/-- Compute the index directly on an arbitrary nonzero polynomial fraction. -/
theorem openDiscIndex_div (hp : p ≠ 0) (hq : q ≠ 0) :
    (algebraMap 𝕜[X] (RatFunc 𝕜) p / algebraMap 𝕜[X] (RatFunc 𝕜) q).openDiscIndex =
      ((p.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) - (q.roots.filter fun z ↦ ‖z‖ < 1).card := by
  rw [openDiscIndex_def]
  exact card_filter_roots_sub_eq_of_mul_eq_mul (fun z ↦ ‖z‖ < 1)
    (mul_ne_zero hp (denom_ne_zero _)) ((num_mul_eq_mul_denom_iff hq).mpr rfl)

@[simp] theorem openDiscIndex_zero : (0 : RatFunc 𝕜).openDiscIndex = 0 := by
  simp [openDiscIndex_def]

@[simp] theorem openDiscIndex_one : (1 : RatFunc 𝕜).openDiscIndex = 0 := by
  simp [openDiscIndex_def]

/-- Indices add under multiplication of nonzero rational functions. -/
theorem openDiscIndex_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).openDiscIndex = f.openDiscIndex + g.openDiscIndex := by
  have hn := mul_ne_zero (num_ne_zero hf) (num_ne_zero hg)
  have hd := mul_ne_zero f.denom_ne_zero g.denom_ne_zero
  rw [openDiscIndex_def, card_filter_roots_sub_eq_of_mul_eq_mul (fun z ↦ ‖z‖ < 1)
    (mul_ne_zero hn (denom_ne_zero _)) (num_denom_mul f g)]
  simp only [roots_mul hn, roots_mul hd, Multiset.filter_add, Multiset.card_add,
    openDiscIndex_def]
  omega

/-- Inversion interchanges zeros and poles. -/
@[simp] theorem openDiscIndex_inv (f : RatFunc 𝕜) :
    f⁻¹.openDiscIndex = -f.openDiscIndex := by
  by_cases hf : f = 0
  · simp [hf]
  have h := openDiscIndex_mul (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, openDiscIndex_one] at h
  omega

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

/-- The index is the total meromorphic order in the open unit disc. -/
theorem openDiscIndex_eq_finsum_divisor (f : RatFunc 𝕜) :
    f.openDiscIndex = ∑ᶠ z, divisor (fun t ↦ eval (RingHom.id 𝕜) t f) {t | ‖t‖ < 1} z := by
  rw [divisor_eval f]
  simp only [locallyFinsuppWithin.coe_sub, Pi.sub_apply]
  rw [finsum_sub_distrib (f.num.hasFiniteSupport_divisor_eval _)
    (f.denom.hasFiniteSupport_divisor_eval _), finsum_divisor_eval, finsum_divisor_eval]
  exact openDiscIndex_def f

@[simp] theorem openDiscIndex_X : (X : RatFunc 𝕜).openDiscIndex = 1 := by
  simp [openDiscIndex_def, Multiset.filter_singleton]

@[simp] theorem openDiscIndex_X_sub_one : (X - 1 : RatFunc 𝕜).openDiscIndex = 0 := by
  rw [← algebraMap_X, ← map_one (algebraMap 𝕜[X] (RatFunc 𝕜)), ← map_sub]
  rw [openDiscIndex_def, num_algebraMap, denom_algebraMap, ← Polynomial.C_1, roots_X_sub_C]
  simp [Multiset.filter_singleton]

example : (1 / X : RatFunc 𝕜).openDiscIndex = -1 := by simp

example : (X / X : RatFunc 𝕜).openDiscIndex = 0 := by simp [X_ne_zero]

end RatFunc
