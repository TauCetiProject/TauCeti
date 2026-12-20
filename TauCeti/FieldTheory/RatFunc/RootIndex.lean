/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Counting zeros and poles of rational functions

The root index counts zeros minus poles in a set with multiplicity. Cross multiplication
shows that common factors cancel in this count, so one can use any nonzero fraction
to compute it without first reducing the fraction.
-/

public noncomputable section

open Polynomial

namespace RatFunc

variable {K : Type*} [Field K] (s : Set K) [DecidablePred (· ∈ s)]
variable {f g : RatFunc K} {p q : K[X]}

/-- Zeros minus poles in a set, counted with multiplicity, with value zero at zero. -/
def rootIndex (f : RatFunc K) : ℤ :=
  ((f.num.roots.filter (· ∈ s)).card : ℤ) - (f.denom.roots.filter (· ∈ s)).card

theorem rootIndex_def (f : RatFunc K) :
    f.rootIndex s = ((f.num.roots.filter (· ∈ s)).card : ℤ) -
      (f.denom.roots.filter (· ∈ s)).card := (rfl)

/-- Compute the index directly on an arbitrary nonzero polynomial fraction. -/
theorem rootIndex_algebraMap_div (hp : p ≠ 0) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).rootIndex s =
      ((p.roots.filter (· ∈ s)).card : ℤ) - (q.roots.filter (· ∈ s)).card := by
  rw [rootIndex_def]
  exact card_filter_roots_sub_eq_of_mul_eq_mul (· ∈ s)
    (mul_ne_zero hp (denom_ne_zero _)) ((num_mul_eq_mul_denom_iff hq).mpr rfl)

@[simp] theorem rootIndex_zero : (0 : RatFunc K).rootIndex s = 0 := by
  simp [rootIndex_def]

@[simp] theorem rootIndex_one : (1 : RatFunc K).rootIndex s = 0 := by
  simp [rootIndex_def]

/-- Indices add under multiplication of nonzero rational functions. -/
theorem rootIndex_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).rootIndex s = f.rootIndex s + g.rootIndex s := by
  have hn := mul_ne_zero (num_ne_zero hf) (num_ne_zero hg)
  have hd := mul_ne_zero f.denom_ne_zero g.denom_ne_zero
  rw [rootIndex_def, card_filter_roots_sub_eq_of_mul_eq_mul (· ∈ s)
    (mul_ne_zero hn (denom_ne_zero _)) (num_denom_mul f g)]
  simp only [roots_mul hn, roots_mul hd, Multiset.filter_add, Multiset.card_add,
    rootIndex_def]
  omega

/-- Inversion interchanges zeros and poles. -/
@[simp] theorem rootIndex_inv (f : RatFunc K) :
    f⁻¹.rootIndex s = -f.rootIndex s := by
  by_cases hf : f = 0
  · simp [hf]
  have h := rootIndex_mul s (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, rootIndex_one] at h
  omega

/-- Indices subtract under division of nonzero rational functions. -/
theorem rootIndex_div (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).rootIndex s = f.rootIndex s - g.rootIndex s := by
  rw [div_eq_mul_inv, rootIndex_mul s hf (inv_ne_zero hg), rootIndex_inv, sub_eq_add_neg]

@[simp] theorem rootIndex_algebraMap (p : K[X]) :
    (algebraMap K[X] (RatFunc K) p).rootIndex s = ((p.roots.filter (· ∈ s)).card : ℤ) := by
  simp [rootIndex_def]

@[simp] theorem rootIndex_C (a : K) : (C a).rootIndex s = 0 := by
  simp [rootIndex_def]

@[simp] theorem rootIndex_X_sub_C (a : K) :
    (X - C a).rootIndex s = if a ∈ s then 1 else 0 := by
  have h := rootIndex_algebraMap s (Polynomial.X - Polynomial.C a)
  rw [map_sub, algebraMap_X, algebraMap_C, roots_X_sub_C] at h
  rw [h, Multiset.filter_singleton]
  split <;> simp

@[simp] theorem rootIndex_X : (X : RatFunc K).rootIndex s = if 0 ∈ s then 1 else 0 := by
  simpa only [map_zero, sub_zero] using rootIndex_X_sub_C s 0

end RatFunc
