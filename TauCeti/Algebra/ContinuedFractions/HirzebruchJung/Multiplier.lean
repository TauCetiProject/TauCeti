/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Quadratic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The multiplier of a Hirzebruch–Jung period

Let `F` be a field with two real embeddings `v₁ v₂ : F →+* ℝ`, and let `w ∈ F` be reduced
(`v₁ w > 1`, `0 < v₂ w < 1`) with purely periodic Hirzebruch–Jung stream
`w₀ = w, w₁, …, w_d = w` of minimal period `d`. Each step `w_{j+1} = 1 / (b_j - w_j)` rescales the
lattice `M_j = ℤ + ℤ w_j`: `M_{j+1} = w_{j+1} M_j`. Going once around the period therefore gives
`ε M = M` for `M = ℤ + ℤ w` and the product of the complete quotients

```text
ε = w₁ w₂ ⋯ w_d,
```

the **multiplier** of the period (`TauCeti.HirzebruchJung.hjMultiplier`). Since every `w_j` is
reduced, `v₁ ε > 1` and `0 < v₂ ε < 1`. The main theorem of this file is the converse: every
`u ∈ F` that is positive at both embeddings and satisfies `u M = M` is an integer power of `ε`.
For a real quadratic field `F` with its two embeddings, `ε` is thus the fundamental totally
positive unit of the multiplier ring of `M`, the generator of the unit group that enters the cusp
data of Hilbert modular surfaces.

## Main definitions

* `TauCeti.HirzebruchJung.hjQuotientProd`: the product `P_j = w₁ ⋯ w_j` of complete quotients.
* `TauCeti.HirzebruchJung.hjMultiplier`: the product `w₁ ⋯ w_d` of the complete quotients over
  one minimal period.

## Main statements

* `TauCeti.HirzebruchJung.hjStep_mul_mem_span_iff`,
  `TauCeti.HirzebruchJung.hjQuotientProd_mul_mem_span_iff`: membership in the lattice after
  one nonterminal step or a sequence of such steps.
* `TauCeti.HirzebruchJung.hjQuotientProd_smul_span`: each nonzero partial product
  rescales the lattice by `(w₁ ⋯ w_n) (ℤ + ℤ w) = ℤ + ℤ w_n`.
* `TauCeti.HirzebruchJung.hjMultiplier_zero`: the fixed point `0` has multiplier `0`.
* `TauCeti.HirzebruchJung.hjMultiplier_mul_mem_span_iff`: a nonzero multiplier satisfies
  `ε (ℤ + ℤ w) = ℤ + ℤ w`.
* `TauCeti.HirzebruchJung.IsReduced.isReduced_hjMultiplier`: `v₁ ε > 1` and `0 < v₂ ε < 1`; in
  particular `ε` has infinite order as a unit
  (`TauCeti.HirzebruchJung.IsReduced.orderOf_mk0_hjMultiplier_eq_zero`).
* `TauCeti.HirzebruchJung.IsReduced.one_le_add`: a positive element `p + q w` of the lattice of a
  reduced `w` has `p + q ≥ 1`.
* `TauCeti.HirzebruchJung.IsReduced.eq_of_span_eq`: two reduced elements with the same lattice
  `ℤ + ℤ w` are equal.
* `TauCeti.HirzebruchJung.IsReduced.exists_zpow_hjMultiplier_eq`: every positive multiplier of
  `ℤ + ℤ w` is an integer power of `ε`, and
  `TauCeti.HirzebruchJung.IsReduced.exists_zpow_hjMultiplier_eq_iff` is the resulting
  characterisation.

## Implementation notes

The converse avoids convex hulls. Call an element of `M` *positive* when it is positive at both
embeddings. For reduced `w`, every positive `p + q w` has `p + q ≥ 1`, so `1` is not a sum of two
positive elements of `M`. This property is invariant under multiplication by a positive
multiplier `u` of `M`, so `u` is not a sum of two positive elements either. After multiplying `u`
by a power of `ε`, the slope `v₂ u / v₁ u` lies between the slopes of `1` and `ε⁻¹`; then some
partial product `P = w₁ ⋯ w_{i+1}` puts `P u = p + q w_{i+1}` in the positive cone spanned by `1`
and `w_{i+1}`, and indecomposability forces `P u = w_{i+1}`. Hence `w₁ ⋯ w_i u = 1`, so
`M_i = M`, and two reduced elements generating the same lattice `ℤ + ℤ w` are equal. Minimality of
the period gives `i = 0`.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, Enseign. Math. 19 (1973), 183–281, §2.5 (the lemma
  preceding (19)) and §2.6.
* G. van der Geer, *Hilbert modular surfaces*, Springer, 1988, Chapter II, §2.
-/

public section

open Function Set Submodule
open scoped Pointwise

namespace TauCeti.HirzebruchJung

variable {F : Type*} [Field F] {v₁ v₂ : F →+* ℝ} {w : F}

/-! ### Products of complete quotients -/

/-- The product `P_j = w₁ ⋯ w_j` of the complete quotients of `w` after the first. The inverses
`1 / P_j` are the successive points of `ℤw + ℤ` produced by the continued fraction, starting
from `1 / P₀ = 1`. -/
noncomputable def hjQuotientProd (v₁ : F →+* ℝ) (w : F) (j : ℕ) : F :=
  ∏ i ∈ Finset.range j, hjStream v₁ w (i + 1)

theorem hjQuotientProd_def (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjQuotientProd v₁ w j = ∏ i ∈ Finset.range j, hjStream v₁ w (i + 1) := (rfl)

@[simp]
theorem hjQuotientProd_zero (v₁ : F →+* ℝ) (w : F) : hjQuotientProd v₁ w 0 = 1 := by
  simp [hjQuotientProd_def]

theorem hjQuotientProd_succ (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjQuotientProd v₁ w (j + 1) = hjQuotientProd v₁ w j * hjStream v₁ w (j + 1) := by
  simp only [hjQuotientProd_def, Finset.prod_range_succ]

theorem hjQuotientProd_add (v₁ : F →+* ℝ) (w : F) (i j : ℕ) :
    hjQuotientProd v₁ w (i + j) =
      hjQuotientProd v₁ w i * hjQuotientProd v₁ (hjStream v₁ w i) j := by
  simp only [hjQuotientProd_def, Finset.prod_range_add, ← hjStream_add, add_assoc]

theorem hjQuotientProd_ne_zero (hw : w ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    hjQuotientProd v₁ w j ≠ 0 := by
  rw [hjQuotientProd_def]
  exact Finset.prod_ne_zero_iff.2 fun i _ h =>
    hjStream_notMem_range_ratCast (v₁ := v₁) hw (i + 1) ⟨0, by rw [h, Rat.cast_zero]⟩

/-! ### The multiplier -/

/-- The **multiplier** of the Hirzebruch–Jung expansion of `w`: the product `w₁ w₂ ⋯ w_d` of the
complete quotients over one minimal period `d` of the stream. It is the empty product `1` when the
stream never returns to `w`. -/
noncomputable def hjMultiplier (v₁ : F →+* ℝ) (w : F) : F :=
  hjQuotientProd v₁ w (minimalPeriod (hjStep v₁) w)

theorem hjMultiplier_def (v₁ : F →+* ℝ) (w : F) :
    hjMultiplier v₁ w = hjQuotientProd v₁ w (minimalPeriod (hjStep v₁) w) := (rfl)

/-- Zero is a fixed point of the Hirzebruch–Jung step, so its multiplier is zero. -/
@[simp]
theorem hjMultiplier_zero : hjMultiplier v₁ 0 = 0 := by
  have h : IsFixedPt (hjStep v₁) 0 := by simp [IsFixedPt, hjStep_def]
  rw [hjMultiplier_def, minimalPeriod_eq_one_iff_isFixedPt.mpr h]
  simp [hjQuotientProd_succ, h.eq]

/-- Over one period the product of the complete quotients is the multiplier. -/
theorem hjQuotientProd_length_hjPeriod (v₁ : F →+* ℝ) (w : F) :
    hjQuotientProd v₁ w (hjPeriod v₁ w).length = hjMultiplier v₁ w := by
  rw [hjMultiplier_def, length_hjPeriod]

/-- Over `n` periods the product of the complete quotients is the `n`-th power of the
multiplier. -/
theorem hjQuotientProd_mul_length_hjPeriod (v₁ : F →+* ℝ) (w : F) (n : ℕ) :
    hjQuotientProd v₁ w (n * (hjPeriod v₁ w).length) = hjMultiplier v₁ w ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_one_mul, hjQuotientProd_add, hjStream_mul_length_hjPeriod, ih,
      hjQuotientProd_length_hjPeriod, pow_succ]

/-! ### The lattice `ℤ + ℤ w` along the stream -/

/-- One step of the stream rescales the lattice: `ℤ + ℤ w' = w' (ℤ + ℤ w)` for the successor
`w' = 1 / (⌈v₁ w⌉ - w)` of a nonintegral `w`. -/
theorem hjStep_mul_mem_span_iff (hw : w ∉ range ((↑) : ℤ → F)) {x : F} :
    hjStep v₁ w * x ∈ span ℤ {1, hjStep v₁ w} ↔ x ∈ span ℤ {1, w} := by
  have h := sub_mul_hjStep (v₁ := v₁) hw
  have hu : hjStep v₁ w ≠ 0 := right_ne_zero_of_mul_eq_one h
  simp only [mem_span_pair, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨r, s, hrs⟩
    refine ⟨r * ⌈v₁ w⌉ + s, -r, mul_left_cancel₀ hu ?_⟩
    push_cast
    linear_combination r * h + hrs
  · rintro ⟨p, q, rfl⟩
    refine ⟨-q, p + q * ⌈v₁ w⌉, ?_⟩
    push_cast
    linear_combination q * h

/-- Multiplication by a nonzero partial product carries membership in `ℤ + ℤ w` to
membership in `ℤ + ℤ w_n` and reflects it. -/
theorem hjQuotientProd_mul_mem_span_iff {n : ℕ} (hP : hjQuotientProd v₁ w n ≠ 0) {x : F} :
    hjQuotientProd v₁ w n * x ∈ span ℤ {1, hjStream v₁ w n} ↔ x ∈ span ℤ {1, w} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hjQuotientProd_succ, hjStream_succ v₁ w n] at hP ⊢
    rw [mul_comm _ (hjStep v₁ _), mul_assoc, hjStep_mul_mem_span_iff, ih (left_ne_zero_of_mul hP)]
    rintro ⟨m, hm⟩
    apply right_ne_zero_of_mul hP
    rw [← hm]
    simp [hjStep_def]

/-- If the product of the first `j` complete quotients after `w` is nonzero, it carries
`ℤ + ℤw` to the lattice of the `j`-th complete quotient. -/
theorem hjQuotientProd_smul_span {j : ℕ} (hP : hjQuotientProd v₁ w j ≠ 0) :
    hjQuotientProd v₁ w j • span ℤ {1, w} = span ℤ {1, hjStream v₁ w j} := by
  ext m
  rw [← smul_inv_smul₀ hP m, smul_mem_pointwise_smul_iff₀ hP,
    smul_eq_mul (hjQuotientProd _ _ _), hjQuotientProd_mul_mem_span_iff hP]

/-- A nonzero multiplier `ε` preserves the lattice `ℤ + ℤ w`. -/
theorem hjMultiplier_mul_mem_span_iff (hε : hjMultiplier v₁ w ≠ 0) {x : F} :
    hjMultiplier v₁ w * x ∈ span ℤ {1, w} ↔ x ∈ span ℤ {1, w} := by
  rw [hjMultiplier_def] at hε ⊢
  simpa only [hjStream_eq_iterate, iterate_minimalPeriod] using
    hjQuotientProd_mul_mem_span_iff (x := x) hε

/-! ### Positivity of the multiplier -/

/-- The partial products `w₁ ⋯ w_{n+1}` of the complete quotients of a reduced element are
reduced. -/
theorem IsReduced.isReduced_hjQuotientProd (h : IsReduced v₁ v₂ w) (n : ℕ) :
    IsReduced v₁ v₂ (hjQuotientProd v₁ w (n + 1)) := by
  induction n with
  | zero => simpa [hjQuotientProd_succ] using isReduced_hjStream h 1
  | succ n ih =>
    rw [hjQuotientProd_succ]
    exact ih.mul (isReduced_hjStream h _)

/-- The partial products `w₁ ⋯ w_j` of the complete quotients of a reduced element are positive
at the first embedding. -/
theorem IsReduced.pos_left_hjQuotientProd (h : IsReduced v₁ v₂ w) (j : ℕ) :
    0 < v₁ (hjQuotientProd v₁ w j) := by
  cases j with
  | zero => simp [hjQuotientProd_zero]
  | succ n => exact (h.isReduced_hjQuotientProd n).pos_left

/-- The partial products `w₁ ⋯ w_j` of the complete quotients of a reduced element are positive
at the second embedding. -/
theorem IsReduced.pos_right_hjQuotientProd (h : IsReduced v₁ v₂ w) (j : ℕ) :
    0 < v₂ (hjQuotientProd v₁ w j) := by
  cases j with
  | zero => simp [hjQuotientProd_zero]
  | succ n => exact (h.isReduced_hjQuotientProd n).pos_right

/-- The multiplier of a reduced element is nonzero. -/
theorem IsReduced.hjMultiplier_ne_zero (h : IsReduced v₁ v₂ w) : hjMultiplier v₁ w ≠ 0 :=
  hjQuotientProd_ne_zero h.notMem_range_ratCast _

/-- The multiplier of a reduced, purely periodic `w` is reduced: `v₁ ε > 1` and `0 < v₂ ε < 1`. -/
theorem IsReduced.isReduced_hjMultiplier (h : IsReduced v₁ v₂ w)
    (hper : w ∈ periodicPts (hjStep v₁)) : IsReduced v₁ v₂ (hjMultiplier v₁ w) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (minimalPeriod_pos_of_mem_periodicPts hper)
  rw [hjMultiplier_def, hn, zero_add]
  exact h.isReduced_hjQuotientProd n

/-- The multiplier of a reduced, purely periodic `w` has infinite order as a unit, since
`v₁ ε > 1`. -/
theorem IsReduced.orderOf_mk0_hjMultiplier_eq_zero (h : IsReduced v₁ v₂ w)
    (hper : w ∈ periodicPts (hjStep v₁)) :
    orderOf (Units.mk0 (hjMultiplier v₁ w) h.hjMultiplier_ne_zero) = 0 := by
  refine orderOf_eq_zero_iff'.2 fun n hn hε => ?_
  have h₁ := (isReduced_iff.1 (h.isReduced_hjMultiplier hper)).1
  have := congrArg (fun u : Fˣ => v₁ (u : F)) hε
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Units.val_one, map_one] at this
  exact (one_lt_pow₀ h₁ hn.ne').ne' this

/-! ### Positive elements of the lattice of a reduced element -/

/-- **The segment from `1` to `w` supports the positive part of `ℤ + ℤ w`.** If `w` is reduced,
every `p + q w` that is positive at both embeddings has `p + q ≥ 1`. -/
theorem IsReduced.one_le_add (h : IsReduced v₁ v₂ w) {p q : ℤ} (h₁ : 0 < v₁ (p + q * w))
    (h₂ : 0 < v₂ (p + q * w)) : 1 ≤ p + q := by
  obtain ⟨hw₁, hw₂, hw₃⟩ := isReduced_iff.1 h
  simp only [map_add, map_mul, map_intCast] at h₁ h₂
  suffices (0 : ℝ) < p + q by exact_mod_cast this
  rcases le_or_gt 0 (q : ℝ) with hq | hq <;> nlinarith

/-- For reduced `w`, `1` is not a sum of two elements of `ℤ + ℤ w` that are positive at both
embeddings. -/
private theorem IsReduced.add_ne_one (h : IsReduced v₁ v₂ w) {y z : F}
    (hy : y ∈ span ℤ {1, w}) (hz : z ∈ span ℤ {1, w}) (hy₁ : 0 < v₁ y) (hy₂ : 0 < v₂ y)
    (hz₁ : 0 < v₁ z) (hz₂ : 0 < v₂ z) : y + z ≠ 1 := by
  simp only [mem_span_pair, zsmul_eq_mul, mul_one] at hy hz
  obtain ⟨p, q, rfl⟩ := hy
  obtain ⟨p', q', rfl⟩ := hz
  intro e
  have hle := h.one_le_add hy₁ hy₂
  have hle' := h.one_le_add hz₁ hz₂
  -- Comparing `(p + p' - 1) + (q + q') w = 0` at the two embeddings gives `q + q' = 0`, and then
  -- `p + p' = 1`, against `p + q ≥ 1` and `p' + q' ≥ 1`.
  have e₁ := congrArg v₁ e
  have e₂ := congrArg v₂ e
  simp only [map_add, map_mul, map_intCast, map_one] at e₁ e₂
  have hq : ((q + q' : ℤ) : ℝ) * (v₁ w - v₂ w) = 0 := by push_cast; linear_combination e₁ - e₂
  have hq' : q + q' = 0 := by
    exact_mod_cast (mul_eq_zero.1 hq).resolve_right (sub_ne_zero.2 h.map_ne)
  have hp : ((p + p' : ℤ) : ℝ) = 1 := by
    have : (q' : ℝ) = -q := by exact_mod_cast (eq_neg_of_add_eq_zero_right hq')
    push_cast
    rw [this] at e₁
    linear_combination e₁
  have hp' : p + p' = 1 := by exact_mod_cast hp
  omega

/-- For reduced `w`, a positive `Y` is not a sum of two positive elements of a set `S` that
multiplication by `Y⁻¹` carries into `ℤ + ℤ w`: rescaling would split `1` in `ℤ + ℤ w`. -/
private theorem IsReduced.add_ne_of_inv_mul_mem (h : IsReduced v₁ v₂ w) {S : Set F} {Y : F}
    (hY₁ : 0 < v₁ Y) (hY₂ : 0 < v₂ Y) (hS : ∀ z ∈ S, Y⁻¹ * z ∈ span ℤ {1, w}) {y z : F}
    (hy : y ∈ S) (hz : z ∈ S) (hy₁ : 0 < v₁ y) (hy₂ : 0 < v₂ y) (hz₁ : 0 < v₁ z)
    (hz₂ : 0 < v₂ z) : y + z ≠ Y := by
  intro hyz
  have hY : Y ≠ 0 := fun h₀ ↦ by simp [h₀] at hY₁
  have hpos : ∀ v : F →+* ℝ, 0 < v Y → ∀ x, 0 < v x → 0 < v (Y⁻¹ * x) :=
    fun v hv x hx ↦ by rw [map_mul, map_inv₀]; positivity
  exact h.add_ne_one (hS y hy) (hS z hz) (hpos v₁ hY₁ y hy₁) (hpos v₂ hY₂ y hy₂)
    (hpos v₁ hY₁ z hz₁) (hpos v₂ hY₂ z hz₂) (by rw [← mul_add, hyz, inv_mul_cancel₀ hY])

/-- **A reduced element is determined by its lattice.** Two reduced elements `w` and `w'` with
`ℤ + ℤ w = ℤ + ℤ w'` are equal. -/
theorem IsReduced.eq_of_span_eq {w' : F} (h : IsReduced v₁ v₂ w) (h' : IsReduced v₁ v₂ w')
    (e : span ℤ {1, w} = span ℤ ({1, w'} : Set F)) : w = w' := by
  have hw' : w' ∈ span ℤ {1, w} := e ▸ subset_span (by simp)
  have hw : w ∈ span ℤ {1, w'} := e ▸ subset_span (by simp)
  simp only [mem_span_pair, zsmul_eq_mul, mul_one] at hw hw'
  obtain ⟨a, b, rfl⟩ := hw'
  obtain ⟨c, d, hcd⟩ := hw
  -- Substituting, `(1 - d b) w = c + d a`; comparing the two embeddings gives `d b = 1`.
  have e₁ := congrArg v₁ hcd
  have e₂ := congrArg v₂ hcd
  simp only [map_add, map_mul, map_intCast] at e₁ e₂
  have hdb : ((1 - d * b : ℤ) : ℝ) * (v₁ w - v₂ w) = 0 := by
    push_cast; linear_combination e₂ - e₁
  have hdb' : d * b = 1 := by
    have := (mul_eq_zero.1 hdb).resolve_right (sub_ne_zero.2 h.map_ne)
    have : 1 - d * b = 0 := by exact_mod_cast this
    omega
  obtain ⟨h₁, h₂, h₃⟩ := isReduced_iff.1 h
  obtain ⟨h₁', h₂', h₃'⟩ := isReduced_iff.1 h'
  simp only [map_add, map_mul, map_intCast] at h₁' h₂' h₃'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · -- `w' = a + w`: at `v₂` both lie in `(0, 1)`, so `a = 0`.
    have ha₁ : (a : ℝ) < 1 := by push_cast at h₃'; linarith
    have ha₂ : (-1 : ℝ) < a := by push_cast at h₂'; linarith
    have ha : a = 0 := by
      have : a < 1 := by exact_mod_cast ha₁
      have : -1 < a := by exact_mod_cast ha₂
      omega
    simp [ha]
  · -- `w' = a - w`: at `v₂`, `a ∈ (0, 2)`, so `a = 1`, and then `v₁ w' = 1 - v₁ w < 0`.
    push_cast at h₁' h₂' h₃'
    have ha : a = 1 := by
      have h0 : (0 : ℝ) < a := by linarith
      have h2 : (a : ℝ) < 2 := by linarith
      have : 0 < a := by exact_mod_cast h0
      have : a < 2 := by exact_mod_cast h2
      omega
    subst ha
    push_cast at h₁'
    linarith

/-! ### Every positive multiplier is a power of the multiplier -/

/-- **The cone step.** Let `w` be reduced and let `v₁ X ≤ v₂ X`, such that `X w ∈ ℤ + ℤ w` has
`v₂ (X w) < v₁ (X w)`. Then `X w = p + q w` with `p ≥ 0` and `q > 0`. If
moreover `X w` is not a sum of two positive elements of `ℤ + ℤ w`, then `p + q = 1`, so `X = 1`. -/
private theorem IsReduced.eq_one_of_mul_mem_span (h : IsReduced v₁ v₂ w) {X : F}
    (hle : v₁ X ≤ v₂ X) (hlt : v₂ (X * w) < v₁ (X * w))
    (hmem : X * w ∈ span ℤ {1, w})
    (hind : ∀ y ∈ span ℤ {1, w}, ∀ z ∈ span ℤ {1, w}, 0 < v₁ y → 0 < v₂ y → 0 < v₁ z →
      0 < v₂ z → y + z ≠ X * w) : X = 1 := by
  obtain ⟨ha₁, hc₁, hc₂⟩ := isReduced_iff.1 h
  obtain ⟨p, q, hpq⟩ := mem_span_pair.1 hmem
  simp only [zsmul_eq_mul, mul_one] at hpq
  have e₁ := congrArg v₁ hpq
  have e₂ := congrArg v₂ hpq
  simp only [map_add, map_mul, map_intCast] at e₁ e₂
  rw [map_mul, map_mul] at hlt
  have hac : 0 < v₁ w - v₂ w := by linarith
  -- The two slope conditions give `q > 0` and `p ≥ 0`.
  have hq : 0 < q := by
    have : (0 : ℝ) < q := pos_of_mul_pos_left (by nlinarith : (0 : ℝ) < q * (v₁ w - v₂ w)) hac.le
    exact_mod_cast this
  have hp : 0 ≤ p := by
    have : (0 : ℝ) ≤ p := nonneg_of_mul_nonneg_left (by
      nlinarith [mul_le_mul_of_nonneg_right hle (mul_pos h.pos_left hc₁).le] :
        (0 : ℝ) ≤ p * (v₁ w - v₂ w)) hac
    exact_mod_cast this
  -- If `p + q ≥ 2`, then `X w` splits off `1` (when `p ≥ 1`) or `w` (when `p = 0`).
  have hsplit : ∀ p₁ q₁ p₂ q₂ : ℤ, 0 ≤ p₁ → 0 ≤ q₁ → 1 ≤ p₁ + q₁ → 0 ≤ p₂ → 0 ≤ q₂ →
      1 ≤ p₂ + q₂ → p₁ + p₂ = p → q₁ + q₂ = q → False := by
    have hpos : ∀ p₁ q₁ : ℤ, 0 ≤ p₁ → 0 ≤ q₁ → 1 ≤ p₁ + q₁ →
        0 < v₁ (p₁ + q₁ * w) ∧ 0 < v₂ (p₁ + q₁ * w) := fun p₁ q₁ hp₁ hq₁ hpq₁ ↦ by
      simp only [map_add, map_mul, map_intCast]
      have : (0 : ℝ) ≤ p₁ := by exact_mod_cast hp₁
      have : (0 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
      have : (1 : ℝ) ≤ p₁ + q₁ := by exact_mod_cast hpq₁
      constructor <;> nlinarith
    intro p₁ q₁ p₂ q₂ hp₁ hq₁ hpq₁ hp₂ hq₂ hpq₂ hp' hq'
    refine hind _ (mem_span_pair.2 ⟨p₁, q₁, by simp⟩) _ (mem_span_pair.2 ⟨p₂, q₂, by simp⟩)
      (hpos p₁ q₁ hp₁ hq₁ hpq₁).1 (hpos p₁ q₁ hp₁ hq₁ hpq₁).2 (hpos p₂ q₂ hp₂ hq₂ hpq₂).1
      (hpos p₂ q₂ hp₂ hq₂ hpq₂).2 ?_
    rw [← hpq, ← hp', ← hq']
    push_cast
    ring
  obtain rfl : p = 0 := by
    by_contra hp0
    exact hsplit 1 0 (p - 1) q (by norm_num) le_rfl (by norm_num) (by omega) hq.le (by omega)
      (by ring) (by ring)
  obtain rfl : q = 1 := by
    by_contra hq1
    exact hsplit 0 1 0 (q - 1) le_rfl (by norm_num) (by norm_num) le_rfl (by omega) (by omega)
      (by ring) (by ring)
  simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul] at hpq
  exact (mul_eq_right₀ h.ne_zero).1 hpq.symm

/-- If `w₁ ⋯ w_{i+1}` moves the slope `v₂ u / v₁ u` of a positive multiplier `u` of `ℤ + ℤ w` from
at least `1` (for `w₁ ⋯ w_i`) to below `1`, then `w₁ ⋯ w_i u = 1`. Indeed `(w₁ ⋯ w_{i+1}) u` is
not a sum of two positive elements of `ℤ + ℤ w_{i+1}`, since its inverse carries that lattice
into `ℤ + ℤ w`, and the cone step applies. -/
private theorem IsReduced.prod_mul_eq_one_of_slope (h : IsReduced v₁ v₂ w) {u : F}
    (hu₁ : 0 < v₁ u) (hu₂ : 0 < v₂ u) (hu : ∀ x, x ∈ span ℤ {1, w} ↔ u * x ∈ span ℤ {1, w})
    {i : ℕ} (hle : v₁ (hjQuotientProd v₁ w i * u) ≤ v₂ (hjQuotientProd v₁ w i * u))
    (hlt : v₂ (hjQuotientProd v₁ w (i + 1) * u) < v₁ (hjQuotientProd v₁ w (i + 1) * u)) :
    hjQuotientProd v₁ w i * u = 1 := by
  set Y := hjQuotientProd v₁ w (i + 1) * u with hY
  have hPi := h.isReduced_hjQuotientProd i
  have hY₁ : 0 < v₁ Y := by rw [hY, map_mul]; exact mul_pos hPi.pos_left hu₁
  have hY₂ : 0 < v₂ Y := by rw [hY, map_mul]; exact mul_pos hPi.pos_right hu₂
  have hy : Y = hjQuotientProd v₁ w i * u * hjStream v₁ w (i + 1) := by
    rw [hY, hjQuotientProd_succ]; ring
  refine (isReduced_hjStream h (i + 1)).eq_one_of_mul_mem_span hle (hy ▸ hlt) ?_
    fun y hy' z hz' ↦ h.add_ne_of_inv_mul_mem (hy ▸ hY₁) (hy ▸ hY₂) (fun z hz ↦ ?_) hy' hz'
  · rw [← hy, hY, hjQuotientProd_mul_mem_span_iff hPi.ne_zero]
    simpa using (hu 1).1 (subset_span (by simp))
  · rw [← hy, hu, ← hjQuotientProd_mul_mem_span_iff hPi.ne_zero, ← mul_assoc,
      ← mul_assoc, ← hY, mul_inv_cancel₀ (ne_of_apply_ne v₁ (by rw [map_zero]; exact hY₁.ne')),
      one_mul]
    exact hz

/-- If `w₁ ⋯ w_i u = 1` for a multiplier `u` of `ℤ + ℤ w`, with `i` less than the period of the
reduced element `w`, then `i = 0`: otherwise `ℤ + ℤ w_i = ℤ + ℤ w` would force `w_i = w`. -/
private theorem IsReduced.eq_zero_of_prod_mul_eq_one (h : IsReduced v₁ v₂ w) {u : F}
    (hu : ∀ x, x ∈ span ℤ {1, w} ↔ u * x ∈ span ℤ {1, w}) {i : ℕ}
    (hi : i < minimalPeriod (hjStep v₁) w)
    (h1 : hjQuotientProd v₁ w i * u = 1) : i = 0 := by
  have hMi : span ℤ {1, w} = span ℤ {1, hjStream v₁ w i} := by
    ext x
    rw [hu x, ← hjQuotientProd_mul_mem_span_iff (left_ne_zero_of_mul_eq_one h1), ← mul_assoc,
      h1, one_mul]
  have hwi : (hjStep v₁)^[i] w = w :=
    (hjStream_eq_iterate v₁ w i).symm.trans (h.eq_of_span_eq (isReduced_hjStream h i) hMi).symm
  exact Nat.eq_zero_of_dvd_of_lt (IsPeriodicPt.minimalPeriod_dvd hwi) hi

/-- **Every positive multiplier of `ℤ + ℤ w` is a power of the multiplier of the period.** If `w`
is reduced with purely periodic stream, and `u` is positive at both embeddings with
`u (ℤ + ℤ w) = ℤ + ℤ w`, then `u = εⁿ` for some `n : ℤ`, where `ε = w₁ ⋯ w_d`. -/
theorem IsReduced.exists_zpow_hjMultiplier_eq (h : IsReduced v₁ v₂ w)
    (hper : w ∈ periodicPts (hjStep v₁)) {u : F} (hu₁ : 0 < v₁ u) (hu₂ : 0 < v₂ u)
    (hu : ∀ x, x ∈ span ℤ {1, w} ↔ u * x ∈ span ℤ {1, w}) :
    ∃ n : ℤ, hjMultiplier v₁ w ^ n = u := by
  set ε := hjMultiplier v₁ w
  set P : ℕ → F := hjQuotientProd v₁ w with hP
  have hε := h.isReduced_hjMultiplier hper
  -- Step 1: normalise `u` to `u' = εᵏ u`, with slope `v₂ u' / v₁ u'` in `[1, v₁ ε / v₂ ε)`.
  obtain ⟨k, hslope₀, hslope₁⟩ := exists_zpow_mul_map_le_map_and_map_lt_map hε.pos_right
    ((isReduced_iff.1 hε).2.2.trans (isReduced_iff.1 hε).1) hu₁ hu₂
  set u' := ε ^ k * u with hu'
  have hu'₁ : 0 < v₁ u' := by
    rw [hu', map_mul, map_zpow₀]; exact mul_pos (zpow_pos hε.pos_left k) hu₁
  have hu'₂ : 0 < v₂ u' := by
    rw [hu', map_mul, map_zpow₀]; exact mul_pos (zpow_pos hε.pos_right k) hu₂
  have hu'M : ∀ x, x ∈ span ℤ {1, w} ↔ u' * x ∈ span ℤ {1, w} := fun x ↦ by
    rw [hu', mul_assoc]
    exact (hu x).trans (mem_iff_zpow_mul_mem
      (fun x ↦ (hjMultiplier_mul_mem_span_iff h.hjMultiplier_ne_zero).symm) k _)
  -- Step 2: as `P d = ε`, some first partial product `P (i + 1)` moves the slope below `1`.
  classical
  have hd :
      v₂ (P (minimalPeriod (hjStep v₁) w) * u') < v₁ (P (minimalPeriod (hjStep v₁) w) * u') := by
    simpa only [hP, ← hjMultiplier_def] using hslope₁
  have hex : ∃ j, v₂ (P j * u') < v₁ (P j * u') := ⟨_, hd⟩
  have hj₀d : Nat.find hex ≤ minimalPeriod (hjStep v₁) w := Nat.find_min' hex hd
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h₀ ↦ by
    have := Nat.find_spec hex
    rw [h₀] at this
    simp only [hP, hjQuotientProd_zero, one_mul] at this
    linarith
  have hj₀ := Nat.find_spec hex
  rw [hi] at hj₀
  have hi' : v₁ (P i * u') ≤ v₂ (P i * u') := not_lt.1 (Nat.find_min hex (by omega))
  -- Step 3: the cone step gives `P i u' = 1`.
  have hX1 := h.prod_mul_eq_one_of_slope hu'₁ hu'₂ hu'M hi' hj₀
  -- Step 4: minimality of the period forces `i = 0`, so `u' = εᵏ u = 1`.
  obtain rfl := h.eq_zero_of_prod_mul_eq_one hu'M (by omega) hX1
  refine ⟨-k, ?_⟩
  simp only [hjQuotientProd_zero, one_mul, hu'] at hX1
  rw [zpow_neg, eq_comm]
  exact eq_inv_of_mul_eq_one_right hX1

/-- **The positive multipliers of `ℤ + ℤ w` are the powers of the multiplier of the period.** For
reduced `w` with purely periodic stream, `u` is positive at both embeddings with
`u (ℤ + ℤ w) = ℤ + ℤ w` exactly when `u = εⁿ` for some `n : ℤ`. -/
theorem IsReduced.exists_zpow_hjMultiplier_eq_iff (h : IsReduced v₁ v₂ w)
    (hper : w ∈ periodicPts (hjStep v₁)) {u : F} :
    (0 < v₁ u ∧ 0 < v₂ u ∧ ∀ x, x ∈ span ℤ {1, w} ↔ u * x ∈ span ℤ {1, w}) ↔
      ∃ n : ℤ, hjMultiplier v₁ w ^ n = u := by
  refine ⟨fun ⟨hu₁, hu₂, hu⟩ ↦ h.exists_zpow_hjMultiplier_eq hper hu₁ hu₂ hu, ?_⟩
  rintro ⟨n, rfl⟩
  have hε := h.isReduced_hjMultiplier hper
  refine ⟨by rw [map_zpow₀]; exact zpow_pos hε.pos_left n,
    by rw [map_zpow₀]; exact zpow_pos hε.pos_right n,
    mem_iff_zpow_mul_mem
      (fun x ↦ (hjMultiplier_mul_mem_span_iff h.hjMultiplier_ne_zero).symm) n⟩

end TauCeti.HirzebruchJung
