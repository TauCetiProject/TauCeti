/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.List.Rotate
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.CharZero.RatCast
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.FieldTheory.Quadratic

/-!
# Hirzebruch–Jung continued fractions of quadratic irrationals

Let `F` be a field with two real embeddings `v₁ v₂ : F →+* ℝ`. The **Hirzebruch–Jung (minus)
continued fraction** of `w ∈ F` with respect to `v₁` is computed inside `F` by the stream

```text
w₀ = w,   w_{j+1} = 1 / (b_j - w_j),   b_j = ⌈v₁ w_j⌉,
```

so that `w_j = b_j - 1 / w_{j+1}` whenever `w_j` is irrational. The element `w` is **reduced** when
`v₁ w > 1` and `0 < v₂ w < 1`. This file proves the two finiteness theorems of reduction theory
for this algorithm, for any `w` that is a root of a quadratic polynomial with integer
coefficients:

* the stream of `w` is eventually reduced as soon as `v₁ w ≠ v₂ w`;
* the stream of a reduced `w` is purely periodic, so `w` is a periodic point of the step map
  and its period `[b₀, …, b_{d-1}]` is a nonempty list of digits at least `2`.

The step map is injective on reduced elements, it carries an integral quadratic relation for
`w_j` to one for `w_{j+1}` with the same discriminant, and a reduced root of an integral
quadratic of discriminant `Δ` has coefficients bounded by `Δ`. So the reduced elements of a fixed
discriminant form a finite set on which the step map acts injectively. While neither of the next
two successors of `w_j` is reduced, one step strictly increases the distance `|v₁ w_j - v₂ w_j|`,
which forces the integral leading coefficients to decrease strictly in absolute value.

For a real quadratic field `F`, with `v₁` and `v₂` its two real embeddings, these periods are the
cycles of self-intersection numbers that resolve the cusps of Hilbert modular surfaces; the
periodic continued fraction attached to a digit cycle is
`TauCeti.HirzebruchJung.hjPeriodicEval`.

## Main definitions

* `TauCeti.HirzebruchJung.hjStep`: the step `w ↦ 1 / (⌈v₁ w⌉ - w)`.
* `TauCeti.HirzebruchJung.hjStream`, `TauCeti.HirzebruchJung.hjDigit`: the complete quotients
  `w_j` and the digits `b_j = ⌈v₁ w_j⌉`.
* `TauCeti.HirzebruchJung.IsReduced`: `v₁ w > 1` and `0 < v₂ w < 1`.
* `TauCeti.HirzebruchJung.hjPeriod`: the digits over one minimal period of the stream, `[]` when
  the stream never returns to `w`.

## Main statements

* `TauCeti.HirzebruchJung.sub_mul_hjStep`: `(b_j - w_j) * w_{j+1} = 1` for nonintegral `w_j`.
* `TauCeti.HirzebruchJung.isReduced_hjStep_iff`, `TauCeti.HirzebruchJung.isReduced_hjStep`:
  the successor of `w` is reduced exactly when `v₂ w < ⌈v₁ w⌉ - 1`; in particular
  reducedness is preserved.
* `TauCeti.HirzebruchJung.map_ceil_periodicOrbit_hjStep_eq_hjPeriod`: taking ceilings
  at `v₁` along the periodic orbit gives the cycle of digits of the period.
* `TauCeti.HirzebruchJung.hjPeriod_hjStream`: advancing a periodic point along its stream rotates
  its period.
* `TauCeti.HirzebruchJung.IsReduced.mul`: a product of reduced elements is reduced.
* `TauCeti.HirzebruchJung.injOn_hjStep`: the step is injective on reduced elements.
* `TauCeti.HirzebruchJung.exists_isReduced_hjStream`: the stream of a quadratic irrational with
  `v₁ w ≠ v₂ w` is eventually reduced.
* `TauCeti.HirzebruchJung.IsReduced.mem_periodicPts`,
  `TauCeti.HirzebruchJung.IsReduced.hjPeriod_ne_nil`: the stream of a reduced quadratic
  irrational is purely periodic, with a nonempty period.
* `TauCeti.HirzebruchJung.IsReduced.exists_mem_hjPeriod_two_lt`: the period of a reduced element
  is never all `2`s.
* `TauCeti.HirzebruchJung.IsReduced.mem_periodicPts_of_finrank_le_two`: in a field of degree at
  most two over `ℚ`, every reduced element has a purely periodic stream.
* `TauCeti.HirzebruchJung.exists_hjStream_mem_periodicPts`: the stream of a quadratic irrational
  with `v₁ w ≠ v₂ w` is eventually periodic.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, Enseign. Math. 19 (1973), 183–281, §2.5.
* D. Zagier, *Zetafunktionen und quadratische Körper*, Springer, 1981, §13.
-/

public section

open Function Set

namespace TauCeti.HirzebruchJung

variable {F : Type*} [Field F]

/-! ### Definitions -/

/-- The Hirzebruch–Jung step `w ↦ 1 / (⌈v₁ w⌉ - w)` in a field with a real embedding `v₁`. -/
noncomputable def hjStep (v₁ : F →+* ℝ) (w : F) : F :=
  ((⌈v₁ w⌉ : F) - w)⁻¹

/-- The Hirzebruch–Jung stream of complete quotients `w₀ = w`, `w_{j+1} = 1 / (⌈v₁ w_j⌉ - w_j)`,
the orbit of `w` under `TauCeti.HirzebruchJung.hjStep`. -/
noncomputable def hjStream (v₁ : F →+* ℝ) (w : F) (j : ℕ) : F :=
  (hjStep v₁)^[j] w

/-- The digit `b_j = ⌈v₁ w_j⌉` of the Hirzebruch–Jung expansion, so that
`w_j = b_j - 1 / w_{j+1}` for irrational `w_j`. -/
noncomputable def hjDigit (v₁ : F →+* ℝ) (w : F) (j : ℕ) : ℤ :=
  ⌈v₁ (hjStream v₁ w j)⌉

/-- `w` is **reduced** for the ordered pair of real embeddings `(v₁, v₂)`: `v₁ w > 1` and
`0 < v₂ w < 1`. -/
def IsReduced (v₁ v₂ : F →+* ℝ) (w : F) : Prop :=
  1 < v₁ w ∧ 0 < v₂ w ∧ v₂ w < 1

/-- The period `[b₀, …, b_{d-1}]` of the Hirzebruch–Jung expansion of `w`: the digits over one
minimal period `d` of the stream, and `[]` when the stream never returns to `w`. -/
noncomputable def hjPeriod (v₁ : F →+* ℝ) (w : F) : List ℤ :=
  (List.range (minimalPeriod (hjStep v₁) w)).map (hjDigit v₁ w)

variable {v₁ v₂ : F →+* ℝ} {w : F}

theorem hjStep_def (v₁ : F →+* ℝ) (w : F) : hjStep v₁ w = ((⌈v₁ w⌉ : F) - w)⁻¹ := (rfl)

theorem hjStream_eq_iterate (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjStream v₁ w j = (hjStep v₁)^[j] w := (rfl)

@[simp]
theorem hjStream_zero (v₁ : F →+* ℝ) (w : F) : hjStream v₁ w 0 = w := (rfl)

@[simp]
theorem hjStream_succ (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjStream v₁ w (j + 1) = hjStep v₁ (hjStream v₁ w j) :=
  iterate_succ_apply' _ _ _

theorem hjStream_add (v₁ : F →+* ℝ) (w : F) (i j : ℕ) :
    hjStream v₁ w (i + j) = hjStream v₁ (hjStream v₁ w i) j := by
  rw [hjStream_eq_iterate, add_comm, iterate_add_apply, hjStream_eq_iterate, hjStream_eq_iterate]

theorem hjDigit_def (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjDigit v₁ w j = ⌈v₁ (hjStream v₁ w j)⌉ := (rfl)

theorem isReduced_iff : IsReduced v₁ v₂ w ↔ 1 < v₁ w ∧ 0 < v₂ w ∧ v₂ w < 1 := Iff.rfl

@[simp]
theorem length_hjPeriod (v₁ : F →+* ℝ) (w : F) :
    (hjPeriod v₁ w).length = minimalPeriod (hjStep v₁) w := by
  simp [hjPeriod]

@[simp]
theorem getElem_hjPeriod (v₁ : F →+* ℝ) (w : F) {j : ℕ} (hj : j < (hjPeriod v₁ w).length) :
    (hjPeriod v₁ w)[j] = hjDigit v₁ w j := by
  simp [hjPeriod]

theorem mem_hjPeriod {b : ℤ} :
    b ∈ hjPeriod v₁ w ↔ ∃ j < minimalPeriod (hjStep v₁) w, hjDigit v₁ w j = b := by
  simp [hjPeriod]

/-- Taking ceilings at the real embedding along the periodic orbit gives the cyclic word
of digits. Both cycles are empty when the stream never returns to `w`. -/
theorem map_ceil_periodicOrbit_hjStep_eq_hjPeriod (v₁ : F →+* ℝ) (w : F) :
    (periodicOrbit (hjStep v₁) w).map (fun x ↦ ⌈v₁ x⌉) = (hjPeriod v₁ w : Cycle ℤ) := by
  simp only [periodicOrbit_def, Cycle.map_coe, List.map_map, Function.comp_def,
    ← hjStream_eq_iterate, ← hjDigit_def, hjPeriod]

theorem hjPeriod_eq_nil_iff : hjPeriod v₁ w = [] ↔ w ∉ periodicPts (hjStep v₁) := by
  rw [← List.length_eq_zero_iff, length_hjPeriod, minimalPeriod_eq_zero_iff_notMem_periodicPts]

/-- The stream is periodic with period the length of `hjPeriod`. This holds trivially when the
stream is not periodic, since the period is then empty. -/
theorem hjStream_add_length_hjPeriod (v₁ : F →+* ℝ) (w : F) (j : ℕ) :
    hjStream v₁ w (j + (hjPeriod v₁ w).length) = hjStream v₁ w j := by
  rw [length_hjPeriod]
  exact iterate_add_minimalPeriod_eq

/-- Advancing a periodic point along its stream rotates its period. -/
theorem hjPeriod_hjStream (hw : w ∈ periodicPts (hjStep v₁)) (j : ℕ) :
    hjPeriod v₁ (hjStream v₁ w j) = (hjPeriod v₁ w).rotate j := by
  refine List.ext_getElem ?_ fun i hi hi' => ?_
  · rw [List.length_rotate, length_hjPeriod, length_hjPeriod, hjStream_eq_iterate,
      minimalPeriod_apply_iterate hw]
  · rw [List.getElem_rotate, getElem_hjPeriod, getElem_hjPeriod, hjDigit_def, hjDigit_def,
      length_hjPeriod, ← hjStream_add, hjStream_eq_iterate, hjStream_eq_iterate,
      iterate_mod_minimalPeriod_eq, add_comm]

/-- The stream returns to its starting point after any number of periods. -/
theorem hjStream_mul_length_hjPeriod (v₁ : F →+* ℝ) (w : F) (n : ℕ) :
    hjStream v₁ w (n * (hjPeriod v₁ w).length) = w := by
  rw [hjStream_eq_iterate, length_hjPeriod]
  exact (isPeriodicPt_minimalPeriod _ _).const_mul n

/-! ### One step of the stream -/

theorem map_hjStep (v v₁ : F →+* ℝ) (w : F) :
    v (hjStep v₁ w) = ((⌈v₁ w⌉ : ℝ) - v w)⁻¹ := by
  simp [hjStep_def]

/-- If the successor of `w` is rational then so is `w = ⌈v₁ w⌉ - (hjStep v₁ w)⁻¹`; hence
irrationality propagates along the stream. -/
theorem hjStep_notMem_range_ratCast (hw : w ∉ range ((↑) : ℚ → F)) :
    hjStep v₁ w ∉ range ((↑) : ℚ → F) := by
  have := v₁.charZero
  rintro ⟨q, hq⟩
  refine hw ⟨⌈v₁ w⌉ - q⁻¹, ?_⟩
  rw [hjStep_def] at hq
  push_cast
  rw [hq, inv_inv]
  ring

theorem hjStream_notMem_range_ratCast (hw : w ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    hjStream v₁ w j ∉ range ((↑) : ℚ → F) := by
  induction j with
  | zero => exact hw
  | succ j ih => rw [hjStream_succ]; exact hjStep_notMem_range_ratCast ih

/-- Each nonterminal step of the stream, at a nonintegral element, inverts `⌈v₁ w⌉ - w`. -/
theorem sub_mul_hjStep (hw : w ∉ range ((↑) : ℤ → F)) :
    ((⌈v₁ w⌉ : F) - w) * hjStep v₁ w = 1 := by
  refine mul_inv_cancel₀ (sub_ne_zero.2 fun h => hw ⟨⌈v₁ w⌉, ?_⟩)
  simp [h]

theorem map_lt_ceil (v₁ : F →+* ℝ) (hw : w ∉ range ((↑) : ℤ → F)) : v₁ w < ⌈v₁ w⌉ :=
  (Int.le_ceil _).lt_of_ne (v₁.map_ne_intCast hw _)

private theorem two_le_ceil_of_one_lt {x : ℝ} (h : 1 < x) : 2 ≤ ⌈x⌉ := by
  have : (1 : ℤ) < ⌈x⌉ := Int.lt_ceil.2 (by exact_mod_cast h)
  omega

theorem one_lt_map_hjStep (hw : w ∉ range ((↑) : ℤ → F)) : 1 < v₁ (hjStep v₁ w) := by
  rw [map_hjStep, one_lt_inv₀ (sub_pos.2 (map_lt_ceil v₁ hw))]
  linarith [Int.ceil_lt_add_one (v₁ w)]

/-- After the first step, every digit of an irrational element is at least `2`. -/
theorem two_le_hjDigit_succ (hw : w ∉ range ((↑) : ℚ → F)) (j : ℕ) :
    2 ≤ hjDigit v₁ w (j + 1) := by
  rw [hjDigit_def, hjStream_succ]
  exact two_le_ceil_of_one_lt (one_lt_map_hjStep
    (notMem_range_intCast_of_notMem_range_ratCast (hjStream_notMem_range_ratCast hw j)))

theorem IsReduced.map_ne (h : IsReduced v₁ v₂ w) : v₁ w ≠ v₂ w :=
  ne_of_gt (by linarith [h.1, h.2.2])

theorem IsReduced.notMem_range_ratCast (h : IsReduced v₁ v₂ w) : w ∉ range ((↑) : ℚ → F) :=
  notMem_range_ratCast_of_map_ne h.map_ne

/-- A reduced element is positive at the first embedding. -/
theorem IsReduced.pos_left (h : IsReduced v₁ v₂ w) : 0 < v₁ w :=
  zero_lt_one.trans h.1

/-- A reduced element is positive at the second embedding. -/
theorem IsReduced.pos_right (h : IsReduced v₁ v₂ w) : 0 < v₂ w :=
  h.2.1

/-- A reduced element is nonzero. -/
theorem IsReduced.ne_zero (h : IsReduced v₁ v₂ w) : w ≠ 0 :=
  fun h₀ ↦ h.pos_left.ne' (by rw [h₀, map_zero])

/-- A product of reduced elements is reduced. -/
theorem IsReduced.mul {x y : F} (hx : IsReduced v₁ v₂ x) (hy : IsReduced v₁ v₂ y) :
    IsReduced v₁ v₂ (x * y) := by
  obtain ⟨hx₁, hx₂, hx₃⟩ := isReduced_iff.1 hx
  obtain ⟨hy₁, hy₂, hy₃⟩ := isReduced_iff.1 hy
  simp only [isReduced_iff, map_mul]
  exact ⟨by nlinarith, by positivity, by nlinarith⟩

/-- The successor of `w` is reduced exactly when `v₂ w < ⌈v₁ w⌉ - 1`. -/
theorem isReduced_hjStep_iff : IsReduced v₁ v₂ (hjStep v₁ w) ↔ v₂ w < ⌈v₁ w⌉ - 1 := by
  by_cases hw : w ∈ range ((↑) : ℚ → F)
  · -- Both sides fail for rational `w`: its successor is rational, and `⌈q⌉ - 1 < q`.
    have := v₁.charZero
    obtain ⟨q, rfl⟩ := hw
    simp only [map_ratCast]
    refine iff_of_false (fun h => h.notMem_range_ratCast ⟨(⌈(q : ℝ)⌉ - q)⁻¹, ?_⟩) ?_
    · simp [hjStep_def]
    · linarith [Int.ceil_lt_add_one (q : ℝ)]
  rw [isReduced_iff, map_hjStep v₂,
    and_iff_right (one_lt_map_hjStep (notMem_range_intCast_of_notMem_range_ratCast hw)), inv_pos,
    inv_lt_one_iff₀]
  constructor
  · rintro ⟨h0, h | h⟩ <;> linarith
  · exact fun h => ⟨by linarith, Or.inr (by linarith)⟩

theorem IsReduced.two_le_ceil (h : IsReduced v₁ v₂ w) : 2 ≤ ⌈v₁ w⌉ :=
  two_le_ceil_of_one_lt h.1

/-- The successor of a reduced element is reduced. -/
theorem isReduced_hjStep (h : IsReduced v₁ v₂ w) : IsReduced v₁ v₂ (hjStep v₁ w) := by
  rw [isReduced_hjStep_iff]
  have : (2 : ℝ) ≤ ⌈v₁ w⌉ := by exact_mod_cast h.two_le_ceil
  linarith [h.2.2]

theorem isReduced_hjStream (h : IsReduced v₁ v₂ w) (j : ℕ) :
    IsReduced v₁ v₂ (hjStream v₁ w j) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [hjStream_succ]; exact isReduced_hjStep ih

theorem IsReduced.two_le_hjDigit (h : IsReduced v₁ v₂ w) (j : ℕ) : 2 ≤ hjDigit v₁ w j :=
  (isReduced_hjStream h j).two_le_ceil

/-- Every digit of the period of a reduced element is at least `2`. -/
theorem IsReduced.two_le_of_mem_hjPeriod (h : IsReduced v₁ v₂ w) {b : ℤ}
    (hb : b ∈ hjPeriod v₁ w) : 2 ≤ b := by
  obtain ⟨j, -, rfl⟩ := mem_hjPeriod.1 hb
  exact h.two_le_hjDigit j

/-- At a reduced element with digit `2`, the step strictly increases the second embedding:
`v₂ w < 1 / (2 - v₂ w)` for `0 < v₂ w < 1`. -/
private theorem IsReduced.map_lt_map_hjStep (h : IsReduced v₁ v₂ w) (h2 : ⌈v₁ w⌉ = 2) :
    v₂ w < v₂ (hjStep v₁ w) := by
  obtain ⟨-, h0, h1⟩ := h
  rw [map_hjStep, h2, Int.cast_ofNat, ← one_div, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **The period of a reduced element is not all `2`s**: some digit is at least `3`. Along a
run of digits `2` the second embedding strictly increases, so the stream could not return to
`w`. Hence the cycle of self-intersection numbers `-bᵢ` is never the degenerate all-`(-2)`
cycle. -/
theorem IsReduced.exists_mem_hjPeriod_two_lt (h : IsReduced v₁ v₂ w)
    (hp : hjPeriod v₁ w ≠ []) : ∃ b ∈ hjPeriod v₁ w, 2 < b := by
  by_contra! hall
  set d := (hjPeriod v₁ w).length with hd
  have hd0 : 0 < d := List.length_pos_iff.2 hp
  -- Every digit of the period equals `2`.
  have hdig (j : ℕ) (hj : j < d) : ⌈v₁ (hjStream v₁ w j)⌉ = 2 := by
    rw [← hjDigit_def]
    exact le_antisymm (hall _ (List.mem_iff_getElem.2 ⟨j, hj, getElem_hjPeriod v₁ w hj⟩))
      (h.two_le_hjDigit j)
  -- So the second embedding increases strictly along the first `d` steps.
  have hlt (j : ℕ) (hj : j < d) : v₂ w < v₂ (hjStream v₁ w (j + 1)) := by
    induction j with
    | zero => rw [hjStream_succ, hjStream_zero]; exact h.map_lt_map_hjStep (hdig 0 hd0)
    | succ j ih =>
      rw [hjStream_succ]
      exact (ih (by omega)).trans
        ((isReduced_hjStream h (j + 1)).map_lt_map_hjStep (hdig (j + 1) hj))
  have hret : hjStream v₁ w d = w := by
    rw [hd, ← zero_add (hjPeriod v₁ w).length, hjStream_add_length_hjPeriod, hjStream_zero]
  have := hlt (d - 1) (by omega)
  rw [Nat.sub_add_cancel hd0, hret] at this
  exact lt_irrefl _ this

/-- The Hirzebruch–Jung step is injective on reduced elements: the digit of a reduced
predecessor is determined by its successor, because the predecessor lies in `(0, 1)` at `v₂`. -/
theorem injOn_hjStep : InjOn (hjStep v₁) {w | IsReduced v₁ v₂ w} := by
  intro u hu u' hu' huu
  have e := sub_mul_hjStep (v₁ := v₁)
    (notMem_range_intCast_of_notMem_range_ratCast hu.notMem_range_ratCast)
  have e' := sub_mul_hjStep (v₁ := v₁)
    (notMem_range_intCast_of_notMem_range_ratCast hu'.notMem_range_ratCast)
  rw [← huu] at e'
  have key : (⌈v₁ u⌉ : F) - u = ⌈v₁ u'⌉ - u' :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e) (e.trans e'.symm)
  have key₂ := congrArg v₂ key
  simp only [map_sub, map_intCast] at key₂
  have hb : ⌈v₁ u⌉ = ⌈v₁ u'⌉ := by
    have h₁ : ((⌈v₁ u⌉ - ⌈v₁ u'⌉ : ℤ) : ℝ) < 1 := by
      push_cast; linarith [hu.2.2, hu'.2.1]
    have h₂ : (-1 : ℝ) < ((⌈v₁ u⌉ - ⌈v₁ u'⌉ : ℤ) : ℝ) := by
      push_cast; linarith [hu.2.1, hu'.2.2]
    have h₁' : ⌈v₁ u⌉ - ⌈v₁ u'⌉ < 1 := by exact_mod_cast h₁
    have h₂' : -1 < ⌈v₁ u⌉ - ⌈v₁ u'⌉ := by exact_mod_cast h₂
    omega
  rw [hb] at key
  exact sub_right_inj.1 key

/-! ### Integral quadratic relations along the stream -/

/-- `w` is a root of an integral quadratic polynomial with nonzero leading coefficient and
discriminant `Δ`. -/
private def HasDisc (w : F) (Δ : ℤ) : Prop :=
  ∃ A B C : ℤ, A ≠ 0 ∧ (A : F) * w ^ 2 + B * w + C = 0 ∧ discrim A B C = Δ

/-- The step carries a quadratic relation for an irrational `w` to one for its successor, with
the same discriminant. -/
private theorem HasDisc.step {Δ : ℤ} (h : HasDisc w Δ) (hw : w ∉ range ((↑) : ℚ → F)) :
    HasDisc (hjStep v₁ w) Δ := by
  obtain ⟨A, B, C, hA, hw₀, rfl⟩ := h
  have hu := sub_mul_hjStep (v₁ := v₁) (notMem_range_intCast_of_notMem_range_ratCast hw)
  set b := ⌈v₁ w⌉
  set u := hjStep v₁ w
  refine ⟨A * b ^ 2 + B * b + C, -(2 * A * b) - B, A, fun h₀ => hw ?_, ?_,
    by simp only [discrim]; ring⟩
  · -- If the integer `b` were also a root, the other root `w` would be rational.
    have h₀' : (A : F) * b ^ 2 + B * b + C = 0 := by simpa using congrArg (Int.cast : ℤ → F) h₀
    have hwb : w - b ≠ 0 := fun h => hw ⟨b, by simp [sub_eq_zero.1 h]⟩
    have hsum : (A : F) * (w + b) + B = 0 :=
      (mul_eq_zero.1 (by linear_combination hw₀ - h₀')).resolve_left hwb
    have := v₁.charZero
    refine ⟨-B / A - b, ?_⟩
    have hA' : (A : F) ≠ 0 := Int.cast_ne_zero.2 hA
    push_cast
    field_simp
    linear_combination -hsum
  · push_cast
    linear_combination u ^ 2 * hw₀ + (A * (b + w) * u + B * u - A) * hu

private theorem hasDisc_hjStream {Δ : ℤ} (h : HasDisc w Δ) (hw : w ∉ range ((↑) : ℚ → F))
    (j : ℕ) : HasDisc (hjStream v₁ w j) Δ := by
  induction j with
  | zero => exact h
  | succ j ih => rw [hjStream_succ]; exact ih.step (hjStream_notMem_range_ratCast hw j)

private theorem map_quadratic (v : F →+* ℝ) {A B C : ℤ} (h : (A : F) * w ^ 2 + B * w + C = 0) :
    (A : ℝ) * v w ^ 2 + B * v w + C = 0 := by
  simpa using congrArg v h

/-- For distinct images under the two embeddings, `(A (v₁ w - v₂ w))²` is the discriminant. -/
private theorem HasDisc.exists_sq {Δ : ℤ} (h : HasDisc w Δ) (hne : v₁ w ≠ v₂ w) :
    ∃ A : ℤ, A ≠ 0 ∧ ((A : ℝ) * (v₁ w - v₂ w)) ^ 2 = Δ := by
  obtain ⟨A, B, C, hA, hw, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := vieta_formula_quadratic_of_ne hne (map_quadratic v₁ hw) (map_quadratic v₂ hw)
  refine ⟨A, hA, ?_⟩
  simp only [discrim]
  push_cast
  linear_combination (A * (v₁ w + v₂ w) - B) * h₁ - 4 * A * h₂

/-- A reduced element is determined by any integral quadratic relation it satisfies: it is the
root greater than `1` at `v₁`. -/
private theorem subsingleton_isReduced_root (A B C : ℤ) :
    {u : F | IsReduced v₁ v₂ u ∧ A ≠ 0 ∧ (A : F) * u ^ 2 + B * u + C = 0}.Subsingleton := by
  rintro u ⟨hu, hA, hu₀⟩ u' ⟨hu', -, hu₀'⟩
  apply v₁.injective
  obtain ⟨h₁, h₂⟩ :=
    vieta_formula_quadratic_of_ne hu.map_ne (map_quadratic v₁ hu₀) (map_quadratic v₂ hu₀)
  have hfac : (A : ℝ) * (v₁ u' - v₁ u) * (v₁ u' - v₂ u) = 0 := by
    linear_combination map_quadratic v₁ hu₀' - v₁ u' * h₁ + h₂
  have hy : v₁ u' - v₂ u ≠ 0 := by linarith [hu'.1, hu.2.2]
  have := (mul_eq_zero.1 hfac).resolve_right hy
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 hA))).symm

/-- There are only finitely many reduced roots of integral quadratics of a given discriminant. -/
private theorem finite_isReduced_hasDisc (Δ : ℤ) :
    {u : F | IsReduced v₁ v₂ u ∧ HasDisc u Δ}.Finite := by
  have hbox : (Icc (-Δ) Δ ×ˢ Icc (-Δ) Δ ×ˢ Icc (-Δ) Δ : Set (ℤ × ℤ × ℤ)).Finite :=
    (finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _))
  refine (hbox.biUnion fun p _ => (subsingleton_isReduced_root (v₁ := v₁) (v₂ := v₂)
    p.1 p.2.1 p.2.2).finite).subset ?_
  rintro u ⟨hu, A, B, C, hA, hu₀, rfl⟩
  obtain ⟨h₁, h₂⟩ :=
    vieta_formula_quadratic_of_ne hu.map_ne (map_quadratic v₁ hu₀) (map_quadratic v₂ hu₀)
  have hA' : (0 : ℝ) < (A : ℝ) ^ 2 := by positivity
  have hAC : (0 : ℝ) < A * C := by
    rw [← h₂]; nlinarith [mul_pos hu.2.1 (by linarith [hu.1] : (0 : ℝ) < v₁ u)]
  have hABC : (A : ℝ) * (A + B + C) < 0 := by
    have : (A : ℝ) * (A + B + C) = A ^ 2 * ((1 - v₁ u) * (1 - v₂ u)) := by
      linear_combination A * h₁ - A * h₂
    rw [this]
    exact mul_neg_of_pos_of_neg hA' (mul_neg_of_neg_of_pos (by linarith [hu.1])
      (by linarith [hu.2.2]))
  obtain ⟨hA'', hB'', hC''⟩ :=
    Int.abs_le_discrim_of_mul_pos_of_mul_neg (by exact_mod_cast hAC) (by exact_mod_cast hABC)
  simp only [mem_iUnion, mem_prod, mem_Icc, ← abs_le]
  exact ⟨(A, B, C), ⟨hA'', hB'', hC''⟩, hu, hA, hu₀⟩

/-! ### Pure periodicity of reduced elements -/

/-- The Hirzebruch–Jung stream of a reduced quadratic irrational is purely periodic. -/
theorem IsReduced.mem_periodicPts {A B C : ℤ} (h : IsReduced v₁ v₂ w) (hA : A ≠ 0)
    (hw : (A : F) * w ^ 2 + B * w + C = 0) : w ∈ periodicPts (hjStep v₁) := by
  set S := {u : F | IsReduced v₁ v₂ u ∧ HasDisc u (discrim A B C)}
  have hmaps : MapsTo (hjStep v₁) S S := fun u hu =>
    ⟨isReduced_hjStep hu.1, hu.2.step hu.1.notMem_range_ratCast⟩
  exact hmaps.mem_periodicPts (finite_isReduced_hasDisc _) (injOn_hjStep.mono fun _ hu => hu.1)
    ⟨h, A, B, C, hA, hw, rfl⟩

theorem IsReduced.minimalPeriod_pos {A B C : ℤ} (h : IsReduced v₁ v₂ w) (hA : A ≠ 0)
    (hw : (A : F) * w ^ 2 + B * w + C = 0) : 0 < minimalPeriod (hjStep v₁) w :=
  minimalPeriod_pos_of_mem_periodicPts (h.mem_periodicPts hA hw)

/-- A reduced quadratic irrational has a nonempty Hirzebruch–Jung period. -/
theorem IsReduced.hjPeriod_ne_nil {A B C : ℤ} (h : IsReduced v₁ v₂ w) (hA : A ≠ 0)
    (hw : (A : F) * w ^ 2 + B * w + C = 0) : hjPeriod v₁ w ≠ [] :=
  hjPeriod_eq_nil_iff.not_left.2 (h.mem_periodicPts hA hw)

/-- In a field of degree at most two over `ℚ`, the Hirzebruch–Jung stream of a reduced element is
purely periodic. -/
theorem IsReduced.mem_periodicPts_of_finrank_le_two [CharZero F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F ≤ 2) (h : IsReduced v₁ v₂ w) : w ∈ periodicPts (hjStep v₁) := by
  obtain ⟨A, B, C, hA, hw⟩ := exists_int_quadratic_eq_zero hF w
  exact h.mem_periodicPts hA hw

/-! ### Eventual reducedness -/

private theorem map_hjStep_ne (h : v₁ w ≠ v₂ w) :
    v₁ (hjStep v₁ w) ≠ v₂ (hjStep v₁ w) := by
  rw [map_hjStep, map_hjStep, Ne, inv_inj, sub_right_inj]
  exact h

/-- If neither of the next two successors of a nonintegral `w` is reduced, then `v₂ w` lies in
the same unit interval `(⌈v₁ w⌉ - 1, ⌈v₁ w⌉)` as `v₁ w`. -/
private theorem ceil_sub_one_lt_map_and_map_lt_ceil (hw : w ∉ range ((↑) : ℤ → F))
    (h₁ : ¬IsReduced v₁ v₂ (hjStep v₁ w)) (h₂ : ¬IsReduced v₁ v₂ (hjStep v₁ (hjStep v₁ w))) :
    (⌈v₁ w⌉ : ℝ) - 1 < v₂ w ∧ v₂ w < ⌈v₁ w⌉ := by
  rw [isReduced_hjStep_iff, not_lt] at h₁
  refine ⟨h₁.lt_of_ne fun h => v₂.map_ne_intCast hw (⌈v₁ w⌉ - 1) (by push_cast; exact h.symm),
    lt_of_not_ge fun hge => h₂ ?_⟩
  have hgt : (⌈v₁ w⌉ : ℝ) < v₂ w :=
    hge.lt_of_ne' fun h => v₂.map_ne_intCast hw ⌈v₁ w⌉ h
  have hneg : v₂ (hjStep v₁ w) < 0 := by
    rw [map_hjStep]; exact inv_lt_zero.2 (by linarith)
  have h2 : (2 : ℝ) ≤ ⌈v₁ (hjStep v₁ w)⌉ := by
    exact_mod_cast two_le_ceil_of_one_lt (one_lt_map_hjStep hw)
  rw [isReduced_hjStep_iff]
  linarith

/-- When `v₁ w` and `v₂ w` lie in the same open unit interval below `⌈v₁ w⌉`, one step strictly
increases their distance. -/
private theorem abs_sub_lt_abs_map_hjStep_sub (hw : w ∉ range ((↑) : ℤ → F))
    (hne : v₁ w ≠ v₂ w) (hy : (⌈v₁ w⌉ : ℝ) - 1 < v₂ w ∧ v₂ w < ⌈v₁ w⌉) :
    |v₁ w - v₂ w| < |v₁ (hjStep v₁ w) - v₂ (hjStep v₁ w)| := by
  rw [map_hjStep, map_hjStep]
  set b : ℝ := (⌈v₁ w⌉ : ℝ)
  have hx₁ : v₁ w < b := map_lt_ceil v₁ hw
  have hx₂ : b - 1 < v₁ w := by linarith [Int.ceil_lt_add_one (v₁ w)]
  have hp₁ : 0 < (b - v₁ w) * (b - v₂ w) := mul_pos (by linarith) (by linarith [hy.2])
  have hp₂ : (b - v₁ w) * (b - v₂ w) < 1 := by
    nlinarith [mul_lt_mul'' (by linarith : b - v₁ w < 1) (by linarith [hy.1] : b - v₂ w < 1)
      (by linarith) (by linarith [hy.2])]
  have heq : (b - v₁ w)⁻¹ - (b - v₂ w)⁻¹ = (v₁ w - v₂ w) / ((b - v₁ w) * (b - v₂ w)) := by
    field_simp [(by linarith : b - v₁ w ≠ 0), (by linarith [hy.2] : b - v₂ w ≠ 0)]
    ring
  rw [heq, abs_div, abs_of_pos hp₁, lt_div_iff₀ hp₁]
  have : 0 < |v₁ w - v₂ w| := abs_pos.2 (sub_ne_zero.2 hne)
  nlinarith

/-- The Hirzebruch–Jung stream of a quadratic irrational `w` with `v₁ w ≠ v₂ w` is eventually
reduced. -/
theorem exists_isReduced_hjStream {A B C : ℤ} (hv : v₁ w ≠ v₂ w) (hA : A ≠ 0)
    (hw : (A : F) * w ^ 2 + B * w + C = 0) : ∃ j, IsReduced v₁ v₂ (hjStream v₁ w j) := by
  have hirr : ∀ j, hjStream v₁ w j ∉ range ((↑) : ℤ → F) := fun j =>
    notMem_range_intCast_of_notMem_range_ratCast
      (hjStream_notMem_range_ratCast (notMem_range_ratCast_of_map_ne hv) j)
  have hne : ∀ j, v₁ (hjStream v₁ w j) ≠ v₂ (hjStream v₁ w j) := by
    intro j
    induction j with
    | zero => exact hv
    | succ j ih => rw [hjStream_succ]; exact map_hjStep_ne ih
  have hdisc := hasDisc_hjStream (v₁ := v₁) ⟨A, B, C, hA, hw, rfl⟩
    (notMem_range_ratCast_of_map_ne hv)
  by_contra! hnot
  choose a ha₀ ha using fun j => (hdisc j).exists_sq (hne j)
  -- As neither `w_{j+1}` nor `w_{j+2}` is reduced, the distance `|v₁ w_j - v₂ w_j|` grows
  -- strictly at each step, so the nonzero integers `a j` with `(a j * (v₁ w_j - v₂ w_j))² = Δ`
  -- decrease strictly in absolute value.
  have hdec : ∀ j, (a (j + 1)).natAbs < (a j).natAbs := by
    intro j
    have hy := ceil_sub_one_lt_map_and_map_lt_ceil (hirr j)
      (by rw [← hjStream_succ]; exact hnot (j + 1))
      (by rw [← hjStream_succ, ← hjStream_succ]; exact hnot (j + 2))
    have hgrow := abs_sub_lt_abs_map_hjStep_sub (hirr j) (hne j) hy
    rw [← hjStream_succ] at hgrow
    have hsq := sq_lt_sq.2 hgrow
    have hsq' : ((a (j + 1)) : ℝ) ^ 2 < (a j : ℝ) ^ 2 := by
      have e := (ha (j + 1)).trans (ha j).symm
      rw [mul_pow, mul_pow] at e
      by_contra! hle
      have : (0 : ℝ) < (a j : ℝ) ^ 2 := by have := ha₀ j; positivity
      nlinarith
    exact Int.natAbs_lt_iff_sq_lt.2 (by exact_mod_cast hsq')
  exact not_strictAnti_of_wellFoundedLT (fun j => (a j).natAbs) (strictAnti_nat_of_succ_lt hdec)

/-- The Hirzebruch–Jung stream of a quadratic irrational `w` with `v₁ w ≠ v₂ w` is eventually
periodic. -/
theorem exists_hjStream_mem_periodicPts {A B C : ℤ} (hv : v₁ w ≠ v₂ w) (hA : A ≠ 0)
    (hw : (A : F) * w ^ 2 + B * w + C = 0) :
    ∃ j, hjStream v₁ w j ∈ periodicPts (hjStep v₁) := by
  obtain ⟨j, hj⟩ := exists_isReduced_hjStream hv hA hw
  obtain ⟨A', B', C', hA', hw', -⟩ := hasDisc_hjStream (v₁ := v₁) (Δ := discrim A B C)
    ⟨A, B, C, hA, hw, rfl⟩ (notMem_range_ratCast_of_map_ne hv) j
  exact ⟨j, hj.mem_periodicPts hA' hw'⟩

end TauCeti.HirzebruchJung
