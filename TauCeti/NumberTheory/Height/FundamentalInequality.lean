/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The fundamental inequality

Let `K` be a number field and `x ≠ 0` an element of `K`. Multiply the local factors of `x` over a
finite set `S∞` of infinite places, weighted by `InfinitePlace.mult`, and a finite set `S₀` of
finite places. The **fundamental inequality** traps the result between the multiplicative height
of `x` and its reciprocal:

```text
(mulHeight₁ x)⁻¹ ≤ (∏ v ∈ S∞, |x|_v ^ mult v) * ∏ v ∈ S₀, |x|_v ≤ mulHeight₁ x.
```

The upper bound holds for `x = 0` as well. The lower bound follows from the upper bound for
`x⁻¹`, since inversion inverts the product and preserves the height (`Height.mulHeight₁_inv`).

In the form used by Liouville's inequality and Roth's theorem, every local factor is truncated
to `min 1 |x|_v` and the product is taken over **all** places. Then it is exactly
`(mulHeight₁ x)⁻¹`, because `min 1 t * max t 1 = t` turns the product formula into the definition
of the height. Every truncated factor is at most `1`, so cutting the product down to `S∞` and `S₀`
can only increase it. At a single place the two bounds read
`(mulHeight₁ x)⁻¹ ≤ min 1 |x|_v` and `max |x|_v 1 ≤ mulHeight₁ x`.

## Main results

* `NumberField.prod_apply_le_mulHeight₁` and `NumberField.inv_mulHeight₁_le_prod_apply`: the two
  halves of the fundamental inequality.
* `NumberField.one_le_prod_apply_of_forall_le_one`: the product over all infinite places and a
  finite set of finite places is at least one for a nonzero element integral outside that set.
* `NumberField.log_abs_norm_le_logHeight₁` and `NumberField.abs_log_abs_norm_le_logHeight₁`:
  `log |N_{K/ℚ}(x)|` and its absolute value are at most the relative height `logHeight₁ x`.
* `NumberField.prod_max_apply_one_le_mulHeight₁`: the upper bound with every local factor
  truncated to `max |x|_v 1`.
* `NumberField.prod_min_one_apply_eq_inv_mulHeight₁`: over all places the truncated local factors
  of `x ≠ 0` multiply to `(mulHeight₁ x)⁻¹`.
* `NumberField.inv_mulHeight₁_le_prod_min_one_apply`: over finitely many places the truncated
  product is at least `(mulHeight₁ x)⁻¹`.
* `NumberField.InfinitePlace.max_apply_one_le_mulHeight₁`,
  `NumberField.FinitePlace.max_apply_one_le_mulHeight₁`,
  `NumberField.InfinitePlace.inv_mulHeight₁_le_min_one_apply` and
  `NumberField.FinitePlace.inv_mulHeight₁_le_min_one_apply`: the bounds at a single place.
* `NumberField.InfinitePlace.max_apply_one_pow_mult_le_mulHeight₁` and
  `NumberField.InfinitePlace.inv_mulHeight₁_le_min_one_apply_pow_mult`: the bounds at a single
  infinite place, keeping the weight `mult v`.
* `NumberField.InfinitePlace.exp_neg_le_apply_sub_one`: Liouville's inequality
  `|x - 1|_v ≥ exp (-([K : ℚ] log 2 + h(x)))` for `x ≠ 1` at an infinite place.
* `NumberField.InfinitePlace.exp_neg_le_apply_prod_zpow_sub_one`: Liouville's inequality for
  `∏ j, α j ^ s j - 1` at an infinite place.
* `NumberField.exp_neg_le_norm_prod_zpow_sub_one_of_le`: the same under a complex embedding, with
  bounds on the heights of the `α j` and on the exponents `|s j|`.

The logarithmic form of the single-place bounds, for the normalized absolute value at a place, is
`TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  §1.5, the fundamental inequality (1.8).

The same statements, along the same route, are formalized in Ralf Stephan's
`rwst/Subspace-Theorems` at `09835cb23557ae5ae0cf55a9c4ab9055f5d60338`, file
`DiophantineApproximation/FundamentalInequality.lean` (Apache 2.0).
-/

public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))

/-! ### The fundamental inequality -/

/-- The truncated local factors `max |x|_v 1` of `x` over finitely many places, weighted by `mult`
at the infinite places, multiply to at most the height of `x`. -/
theorem prod_max_apply_one_le_mulHeight₁ (x : K) :
    (∏ v ∈ Sinf, max (v x) 1 ^ v.mult) * ∏ v ∈ Sfin, max (v x) 1 ≤ mulHeight₁ x := by
  have hinf : ∏ v ∈ Sinf, max (v x) 1 ^ v.mult ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun v _ ↦ by positivity) fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : ∏ v ∈ Sfin, max (v x) 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    Finset.prod_le_finprod_of_one_le₀ Sfin (FinitePlace.hasFiniteMulSupport_max_one x)
      (fun v _ ↦ by positivity) fun v _ ↦ le_max_right _ _
  rw [mulHeight₁_eq]
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ by positivity) (by positivity)

/-- **The fundamental inequality, upper bound** (Bombieri–Gubler (1.8)): the product of the local
factors of `x` over finitely many places, weighted by `mult` at the infinite places, is at most
the height of `x`. -/
theorem prod_apply_le_mulHeight₁ (x : K) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  refine le_trans ?_ (prod_max_apply_one_le_mulHeight₁ Sinf Sfin x)
  gcongr <;> exact le_max_left _ _

/-- **The fundamental inequality, lower bound** (Bombieri–Gubler (1.8)): the product of the local
factors of a nonzero `x` over finitely many places, weighted by `mult` at the infinite places, is
at least the reciprocal of the height of `x`. -/
theorem inv_mulHeight₁_le_prod_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x := by
  have h := prod_apply_le_mulHeight₁ Sinf Sfin x⁻¹
  simp only [map_inv₀, inv_pow, Finset.prod_inv_distrib, ← mul_inv, mulHeight₁_inv] at h
  have hpos : 0 < (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x :=
    mul_pos (Finset.prod_pos fun v _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hx) _)
      (Finset.prod_pos fun v _ ↦ FinitePlace.pos_iff.mpr hx)
  exact (inv_le_comm₀ hpos (mulHeight₁_pos x)).mp h

/-- A nonzero element integral at every finite place outside `Sfin` has product of local
absolute values at least one over all infinite places and `Sfin`. -/
theorem one_le_prod_apply_of_forall_le_one {x : K} (hx : x ≠ 0)
    (h : ∀ v : FinitePlace K, v ∉ Sfin → v x ≤ 1) :
    1 ≤ (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ v ∈ Sfin, v x := by
  rw [← prod_abs_eq_one hx]
  exact mul_le_mul_of_nonneg_left
    (Finset.finprod_le_prod_of_le_one₀ Sfin (FinitePlace.hasFiniteMulSupport hx)
      (fun v ↦ apply_nonneg v x) h)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (apply_nonneg v x) _)

/-! ### The norm -/

/-- The logarithm of the absolute norm `|N_{K/ℚ}(x)|` is at most `logHeight₁ x`, the logarithmic
height of `x` relative to `K` (not divided by `[K : ℚ]`). This is the upper bound over all
infinite places and no finite place. For `x = 0` both sides are `0`. -/
theorem log_abs_norm_le_logHeight₁ (x : K) :
    Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  have h := prod_apply_le_mulHeight₁ Finset.univ ∅ x
  rw [Finset.prod_empty, mul_one, InfinitePlace.prod_eq_abs_norm, Rat.cast_abs] at h
  rw [logHeight₁_eq_log_mulHeight₁,
    ← Real.posLog_eq_log ((one_le_mulHeight₁ x).trans (le_abs_self _))]
  calc Real.log |(Algebra.norm ℚ x : ℝ)| ≤ Real.posLog |(Algebra.norm ℚ x : ℝ)| := by
        rw [Real.posLog_apply]
        exact le_max_right _ _
    _ ≤ Real.posLog (mulHeight₁ x) :=
        Real.posLog_le_posLog (neg_one_lt_zero.le.trans (abs_nonneg _)) h

/-- The absolute value of `log |N_{K/ℚ}(x)|` is at most `logHeight₁ x`, the logarithmic height
of `x` relative to `K` (not divided by `[K : ℚ]`). The lower bound is
`NumberField.log_abs_norm_le_logHeight₁` for `x⁻¹`. -/
theorem abs_log_abs_norm_le_logHeight₁ (x : K) :
    |Real.log (|(Algebra.norm ℚ x : ℝ)|)| ≤ logHeight₁ x := by
  refine abs_le.mpr ⟨neg_le.mp ?_, log_abs_norm_le_logHeight₁ x⟩
  simpa only [Algebra.norm_inv, Rat.cast_inv, abs_inv, Real.log_inv, logHeight₁_inv] using
    log_abs_norm_le_logHeight₁ x⁻¹

/-! ### The truncated product -/

/-- The truncated local factors `min 1 |x|_v` of a nonzero `x`, taken over all places and weighted
by `mult` at the infinite places, multiply to the reciprocal of the height of `x`. This is the
product formula read through `min 1 t * max t 1 = t`. -/
theorem prod_min_one_apply_eq_inv_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x) =
      (mulHeight₁ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  calc ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x)) *
        mulHeight₁ x
      = (∏ v : InfinitePlace K, min 1 (v x) ^ v.mult * max (v x) 1 ^ v.mult) *
          ∏ᶠ v : FinitePlace K, min 1 (v x) * max (v x) 1 := by
        rw [mulHeight₁_eq, Finset.prod_mul_distrib,
          finprod_mul_distrib (FinitePlace.hasFiniteMulSupport_min_one hx)
            (FinitePlace.hasFiniteMulSupport_max_one x)]
        ring
    _ = (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ᶠ v : FinitePlace K, v x := by
        simp_rw [← mul_pow, max_comm _ (1 : ℝ), min_mul_max, one_mul]
    _ = 1 := prod_abs_eq_one hx

/-- **The fundamental inequality in truncated form**: the truncated local factors `min 1 |x|_v`
of a nonzero `x` over finitely many places, weighted by `mult` at the infinite places, multiply to
at least the reciprocal of the height of `x`. -/
theorem inv_mulHeight₁_le_prod_min_one_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ (∏ v ∈ Sinf, min 1 (v x) ^ v.mult) * ∏ v ∈ Sfin, min 1 (v x) := by
  have h₀ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ min 1 t := le_min zero_le_one ht
  have hinf : ∏ v : InfinitePlace K, min 1 (v x) ^ v.mult ≤ ∏ v ∈ Sinf, min 1 (v x) ^ v.mult :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun v _ ↦ pow_nonneg (h₀ _ (apply_nonneg _ _)) _)
      fun v _ _ ↦ pow_le_one₀ (h₀ _ (apply_nonneg _ _)) (min_le_left _ _)
  have hfin : ∏ᶠ v : FinitePlace K, min 1 (v x) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
    Finset.finprod_le_prod_of_le_one₀ Sfin (FinitePlace.hasFiniteMulSupport_min_one hx)
      (fun v ↦ h₀ _ (apply_nonneg _ _)) fun v _ ↦ min_le_left _ _
  rw [← prod_min_one_apply_eq_inv_mulHeight₁ hx]
  exact mul_le_mul hinf hfin (finprod_nonneg fun v ↦ h₀ _ (apply_nonneg _ _))
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (h₀ _ (apply_nonneg _ _)) _)

/-! ### One place at a time -/

/-- The truncated local factor of `x` at an infinite place, weighted by `mult`, is at most the
height of `x`: `max |x|_v 1 ^ mult v ≤ H(x)`. -/
theorem InfinitePlace.max_apply_one_pow_mult_le_mulHeight₁ (v : InfinitePlace K) (x : K) :
    max (v x) 1 ^ v.mult ≤ mulHeight₁ x := by
  simpa using prod_max_apply_one_le_mulHeight₁ {v} (∅ : Finset (FinitePlace K)) x

/-- The value of `x` at an infinite place is at most the height of `x`: `max |x|_v 1 ≤ H(x)`. -/
theorem InfinitePlace.max_apply_one_le_mulHeight₁ (v : InfinitePlace K) (x : K) :
    max (v x) 1 ≤ mulHeight₁ x :=
  (le_self_pow₀ (le_max_right _ _) v.mult_ne_zero).trans (v.max_apply_one_pow_mult_le_mulHeight₁ x)

/-- The value of `x` at a finite place is at most the height of `x`: `max |x|_v 1 ≤ H(x)`. -/
theorem FinitePlace.max_apply_one_le_mulHeight₁ (v : FinitePlace K) (x : K) :
    max (v x) 1 ≤ mulHeight₁ x := by
  refine max_le ?_ (one_le_mulHeight₁ x)
  simpa using prod_apply_le_mulHeight₁ ∅ {v} x

/-- The truncated local factor of a nonzero `x` at an infinite place, weighted by `mult`, is at
least the reciprocal of the height of `x`: `H(x)⁻¹ ≤ min 1 |x|_v ^ mult v`. -/
theorem InfinitePlace.inv_mulHeight₁_le_min_one_apply_pow_mult (v : InfinitePlace K) {x : K}
    (hx : x ≠ 0) : (mulHeight₁ x)⁻¹ ≤ min 1 (v x) ^ v.mult := by
  simpa using inv_mulHeight₁_le_prod_min_one_apply {v} (∅ : Finset (FinitePlace K)) hx

/-- The value of a nonzero `x` at an infinite place is at least the reciprocal of the height of
`x`: `H(x)⁻¹ ≤ min 1 |x|_v`. -/
theorem InfinitePlace.inv_mulHeight₁_le_min_one_apply (v : InfinitePlace K) {x : K}
    (hx : x ≠ 0) : (mulHeight₁ x)⁻¹ ≤ min 1 (v x) :=
  (v.inv_mulHeight₁_le_min_one_apply_pow_mult hx).trans <|
    pow_le_of_le_one (le_min zero_le_one (apply_nonneg _ _)) (min_le_left _ _) v.mult_ne_zero

/-- The value of a nonzero `x` at a finite place is at least the reciprocal of the height of
`x`: `H(x)⁻¹ ≤ min 1 |x|_v`. -/
theorem FinitePlace.inv_mulHeight₁_le_min_one_apply (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ min 1 (v x) := by
  simpa using inv_mulHeight₁_le_prod_min_one_apply ∅ {v} hx

/-! ### Liouville's inequality -/

/-- **Liouville's inequality** at an infinite place: if `x ≠ 1`, then
`|x - 1|_v ≥ exp (-([K : ℚ] log 2 + h(x)))`, where `h` is the logarithmic height `logHeight₁`. -/
theorem InfinitePlace.exp_neg_le_apply_sub_one (v : InfinitePlace K) {x : K} (hx : x ≠ 1) :
    Real.exp (-(Module.finrank ℚ K * Real.log 2 + logHeight₁ x)) ≤ v (x - 1) := by
  have hheight : logHeight₁ (x - 1) ≤ Module.finrank ℚ K * Real.log 2 + logHeight₁ x := by
    simpa [totalWeight_eq_finrank, add_comm] using logHeight₁_sub_le x 1
  calc Real.exp (-(Module.finrank ℚ K * Real.log 2 + logHeight₁ x))
      ≤ Real.exp (-logHeight₁ (x - 1)) := Real.exp_le_exp.mpr (neg_le_neg hheight)
    _ = (mulHeight₁ (x - 1))⁻¹ := by
        rw [Real.exp_neg, logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos _)]
    _ ≤ v (x - 1) :=
        (v.inv_mulHeight₁_le_min_one_apply (sub_ne_zero.mpr hx)).trans (min_le_right _ _)

/-- **Liouville's inequality** for a product of powers: if `∏ j, α j ^ s j ≠ 1`, then at every
infinite place `v`, `|∏ j, α j ^ s j - 1|_v ≥ exp (-([K : ℚ] log 2 + ∑ j, |s j| h(α j)))`, where
`h` is the logarithmic height `logHeight₁`. -/
theorem InfinitePlace.exp_neg_le_apply_prod_zpow_sub_one (v : InfinitePlace K) {ι : Type*}
    [Fintype ι] (α : ι → K) (s : ι → ℤ) (h : ∏ j, α j ^ s j ≠ 1) :
    Real.exp (-(Module.finrank ℚ K * Real.log 2 + ∑ j, |(s j : ℝ)| * logHeight₁ (α j))) ≤
      v (∏ j, α j ^ s j - 1) := by
  refine le_trans ?_ (v.exp_neg_le_apply_sub_one h)
  rw [Real.exp_le_exp, neg_le_neg_iff, add_le_add_iff_left]
  refine (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]

/-- Liouville's inequality under a complex embedding, with bounds `h(α j) ≤ a j` on the heights
and `|s j| ≤ R` on the exponents: if `∏ j, α j ^ s j ≠ 1`, then
`‖∏ j, φ (α j) ^ s j - 1‖ ≥ exp (-([K : ℚ] log 2 + R ∑ j, a j))`. -/
theorem exp_neg_le_norm_prod_zpow_sub_one_of_le (φ : K →+* ℂ) {ι : Type*} [Fintype ι]
    (α : ι → K) (s : ι → ℤ) (h : ∏ j, α j ^ s j ≠ 1) {a : ι → ℝ} {R : ℝ}
    (ha : ∀ j, logHeight₁ (α j) ≤ a j) (hs : ∀ j, |(s j : ℝ)| ≤ R) :
    Real.exp (-(Module.finrank ℚ K * Real.log 2 + R * ∑ j, a j)) ≤
      ‖∏ j, φ (α j) ^ s j - 1‖ := by
  refine le_trans ?_ (by
    simpa only [InfinitePlace.apply, map_sub, map_prod, map_zpow₀, map_one] using
      (InfinitePlace.mk φ).exp_neg_le_apply_prod_zpow_sub_one α s h)
  rw [Real.exp_le_exp, neg_le_neg_iff, add_le_add_iff_left, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul (hs j) (ha j) (zero_le_logHeight₁ _) ((abs_nonneg _).trans (hs j))

/-! ### Examples -/

/-- At the empty sets of places the upper bound is `Height.one_le_mulHeight₁`. -/
example (x : K) : 1 ≤ mulHeight₁ x := by
  simpa using prod_apply_le_mulHeight₁ (∅ : Finset (InfinitePlace K)) ∅ x

/-- The lower bound fails at `x = 0`: the height of `0` is `1`, while its local factor at any
infinite place vanishes. -/
example (v : InfinitePlace K) :
    ¬(mulHeight₁ (0 : K))⁻¹ ≤ (∏ w ∈ {v}, w (0 : K) ^ w.mult) *
      ∏ w ∈ (∅ : Finset (FinitePlace K)), w (0 : K) := by
  simp

end NumberField
