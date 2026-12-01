/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.AsymptoticPreorder
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cancellation in closed Strassen preorders

A Strassen preorder `le` is closed when it contains its own asymptotic preorder `asympLE le`.
In a closed Strassen preorder three cancellation laws hold:

* additive cancellation: `a + c ≤ b + c` implies `a ≤ b`;
* multiplicative cancellation: `a * c ≤ b * c` implies `a ≤ b` when `c` is not below `0`;
* if `n * a ≤ n * b + c` for every natural number `n`, then `a ≤ b`.

The asymptotic preorder of any Strassen preorder is closed (`TauCeti.asympLE_asympLE`), so these
laws hold for `asympLE le` with no hypothesis on `le`; this is `TauCeti.asympLE_cancel`. They are
what lets one enlarge a closed Strassen preorder by a single new inequality while keeping the
natural numbers ordered as in `ℕ` (`TauCeti.isStrassenPreorder_extendLE`), the step from which
Strassen's duality theorem is built.

The proofs take place in the ordered commutative semiring `IsStrassenPreorder.Classes`. Each law
first gives a bound `xᴺ ≤ C(N) * yᴺ` with a constant `C(N) = C` or `C(N) = N + 1`, a factor that is
subexponential in `N`, and closedness then gives `x ≤ y`.

## Main results

* `TauCeti.IsStrassenPreorder.classes_le_of_add_le_add_right`,
  `TauCeti.IsStrassenPreorder.classes_le_of_mul_le_mul_right` and
  `TauCeti.IsStrassenPreorder.classes_le_of_forall_natCast_mul_le_add`: the three laws in the
  semiring of classes of a closed Strassen preorder.
* `TauCeti.IsStrassenPreorder.le_of_add_le_add_right`: additive cancellation.
* `TauCeti.IsStrassenPreorder.le_of_mul_le_mul_right`: multiplicative cancellation.
* `TauCeti.IsStrassenPreorder.le_of_forall_unaryCast_mul_le_add`: `n * a ≤ n * b + c` for all
  `n` implies `a ≤ b`.
* `TauCeti.asympLE_zero_iff`: `a ≲ 0` exactly when `a ≤ 0`.
* `TauCeti.asympLE_cancel`: the three laws for the asymptotic preorder.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Lemma 2.4.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Section 3.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R] {le : R → R → Prop}

namespace IsStrassenPreorder

variable (hP : IsStrassenPreorder le)
include hP

/-! ### Closedness in the classes -/

/-- In the classes of a closed Strassen preorder, `x ≤ y` follows from one good exponent for each
`ε > 0`: some `N ≥ 1` and `k ≤ ε N` with `xᴺ ≤ 2 ^ k * yᴺ`. -/
private theorem classes_le_of_forall_exists_pow_le (hc : ∀ a b, asympLE le a b → le a b)
    {x y : hP.Classes}
    (h : ∀ ε > 0, ∃ N k : ℕ, 0 < N ∧ (k : ℝ) ≤ ε * N ∧ x ^ N ≤ 2 ^ k * y ^ N) : x ≤ y := by
  obtain ⟨a, rfl⟩ := hP.toClasses_surjective x
  obtain ⟨b, rfl⟩ := hP.toClasses_surjective y
  refine hP.toClasses_le_toClasses.2 (hc a b (asympLE_of_forall_exists_le hP fun ε hε => ?_))
  obtain ⟨N, k, hN, hk, h⟩ := h ε hε
  refine ⟨N, k, hN, hk, ?_⟩
  rw [← hP.toClasses_le_toClasses]
  simpa using h

/-- In the classes of a closed Strassen preorder, a bound `xᴺ ≤ C * yᴺ` for every `N`, with a
constant `C`, gives `x ≤ y`. -/
private theorem classes_le_of_forall_pow_le_mul (hc : ∀ a b, asympLE le a b → le a b)
    {x y : hP.Classes} (C : ℕ) (h : ∀ N : ℕ, x ^ N ≤ C * y ^ N) : x ≤ y := by
  refine hP.classes_le_of_forall_exists_pow_le hc fun ε hε => ?_
  -- Take `k = C`, so that `C ≤ 2 ^ k`, and `N > C / ε`.
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / ε)
  have hN0 : (0 : ℝ) < N := (div_nonneg (Nat.cast_nonneg C) hε.le).trans_lt hN
  refine ⟨N, C, by exact_mod_cast hN0, ?_, (h N).trans ?_⟩
  · rw [div_lt_iff₀ hε] at hN
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (hP.zero_le _)
    exact_mod_cast Nat.lt_two_pow_self.le

/-- In the classes of a closed Strassen preorder, a bound `xᴺ ≤ (N + 1) * yᴺ` for every `N` gives
`x ≤ y`. -/
private theorem classes_le_of_forall_pow_le_succ_mul (hc : ∀ a b, asympLE le a b → le a b)
    {x y : hP.Classes} (h : ∀ N : ℕ, x ^ N ≤ (N + 1) * y ^ N) : x ≤ y := by
  refine hP.classes_le_of_forall_exists_pow_le hc fun ε hε => ?_
  -- Take `N = 2 ^ j` and `k = j + 1`, so that `N + 1 ≤ 2 ^ k`, with `j` so large that
  -- `j / 2 ^ j < ε / 2`.
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
  obtain ⟨j, hj, hj1⟩ :=
    ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop 1)).exists
  refine ⟨2 ^ j, j + 1, by positivity, ?_, (h _).trans ?_⟩
  · rw [pow_one, div_lt_iff₀ (by positivity)] at hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    push_cast
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (hP.zero_le _)
    have : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]
      linarith [Nat.one_le_two_pow (n := j)]
    exact_mod_cast this

/-! ### Cancellation in the classes -/

/-- Multiplicative cancellation in the classes of a closed Strassen preorder. -/
theorem classes_le_of_mul_le_mul_right (hc : ∀ a b, asympLE le a b → le a b)
    {x y z : hP.Classes} (h : x * z ≤ y * z) (hz : z ≠ 0) : x ≤ y := by
  have hpow (N : ℕ) : x ^ N * z ≤ y ^ N * z := by
    induction N with
    | zero => simp
    | succ N ih =>
      calc x ^ (N + 1) * z = x * (x ^ N * z) := by ring
        _ ≤ x * (y ^ N * z) := mul_le_mul_of_nonneg_left ih (hP.zero_le x)
        _ = y ^ N * (x * z) := by ring
        _ ≤ y ^ N * (y * z) := mul_le_mul_of_nonneg_left h (hP.zero_le _)
        _ = y ^ (N + 1) * z := by ring
  -- With `1 ≤ m * z` and `z ≤ r`, `xᴺ ≤ m * xᴺ * z ≤ m * yᴺ * z ≤ m * r * yᴺ`.
  obtain ⟨m, hm⟩ := hP.exists_le_natCast_mul 1 hz
  obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul z one_ne_zero
  refine hP.classes_le_of_forall_pow_le_mul hc (m * r) fun N => ?_
  calc x ^ N = x ^ N * 1 := (mul_one _).symm
    _ ≤ x ^ N * (m * z) := mul_le_mul_of_nonneg_left hm (hP.zero_le _)
    _ = m * (x ^ N * z) := by ring
    _ ≤ m * (y ^ N * z) := mul_le_mul_of_nonneg_left (hpow N) (hP.zero_le _)
    _ ≤ m * (y ^ N * (r * 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hP.zero_le _)) (hP.zero_le _)
    _ = ((m * r : ℕ) : hP.Classes) * y ^ N := by push_cast; ring

/-- In the classes of a closed Strassen preorder, `n * x ≤ n * y + z` for every `n` gives
`x ≤ y`. -/
theorem classes_le_of_forall_natCast_mul_le_add (hc : ∀ a b, asympLE le a b → le a b)
    {x y z : hP.Classes} (h : ∀ n : ℕ, (n : hP.Classes) * x ≤ n * y + z) : x ≤ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · -- If `y = 0` then `x = 0`: otherwise `1 ≤ m * x` and `z ≤ r` would give
    -- `m * r + 1 ≤ m * (m * r + 1) * x ≤ m * z ≤ m * r`.
    rcases eq_or_ne x 0 with rfl | hx
    · exact le_rfl
    obtain ⟨m, hm⟩ := hP.exists_le_natCast_mul 1 hx
    obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul z one_ne_zero
    have hmr := h (m * r + 1)
    rw [mul_zero, zero_add] at hmr
    have hle : ((m * r + 1 : ℕ) : hP.Classes) ≤ (m * r : ℕ) :=
      calc ((m * r + 1 : ℕ) : hP.Classes) = (m * r + 1 : ℕ) * 1 := (mul_one _).symm
        _ ≤ (m * r + 1 : ℕ) * (m * x) := mul_le_mul_of_nonneg_left hm (hP.zero_le _)
        _ = m * ((m * r + 1 : ℕ) * x) := by ring
        _ ≤ m * z := mul_le_mul_of_nonneg_left hmr (hP.zero_le _)
        _ ≤ m * (r * 1) := mul_le_mul_of_nonneg_left hr (hP.zero_le _)
        _ = (m * r : ℕ) := by push_cast; ring
    exact absurd (Nat.cast_le.1 hle) (Nat.not_succ_le_self _)
  -- Otherwise `z ≤ r * y`, so `(r + 1) * n * x ≤ (r + 1) * (n + 1) * y`, and cancelling `r + 1`
  -- gives `n * x ≤ (n + 1) * y`; by induction `xᴺ ≤ (N + 1) * yᴺ`.
  obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul z hy
  have hstep (n : ℕ) : (n : hP.Classes) * x ≤ (n + 1) * y := by
    refine hP.classes_le_of_mul_le_mul_right hc (z := ((r + 1 : ℕ) : hP.Classes)) ?_
      (Nat.cast_ne_zero.2 r.succ_ne_zero)
    have hr' : z ≤ ((r + 1 : ℕ) : hP.Classes) * y :=
      hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 r.le_succ) (hP.zero_le _))
    calc (n : hP.Classes) * x * (r + 1 : ℕ) = ((r + 1) * n : ℕ) * x := by push_cast; ring
      _ ≤ ((r + 1) * n : ℕ) * y + z := h _
      _ ≤ ((r + 1) * n : ℕ) * y + (r + 1 : ℕ) * y := _root_.add_le_add le_rfl hr'
      _ = (n + 1) * y * (r + 1 : ℕ) := by push_cast; ring
  refine hP.classes_le_of_forall_pow_le_succ_mul hc fun N => ?_
  induction N with
  | zero => simp
  | succ N ih =>
    calc x ^ (N + 1) = x ^ N * x := pow_succ _ _
      _ ≤ ((N : hP.Classes) + 1) * y ^ N * x := mul_le_mul_of_nonneg_right ih (hP.zero_le _)
      _ = y ^ N * (((N + 1 : ℕ) : hP.Classes) * x) := by push_cast; ring
      _ ≤ y ^ N * ((((N + 1 : ℕ) : hP.Classes) + 1) * y) :=
        mul_le_mul_of_nonneg_left (hstep _) (hP.zero_le _)
      _ = (((N + 1 : ℕ) : hP.Classes) + 1) * y ^ (N + 1) := by ring

/-- Additive cancellation in the classes of a closed Strassen preorder. -/
theorem classes_le_of_add_le_add_right (hc : ∀ a b, asympLE le a b → le a b)
    {x y z : hP.Classes} (h : x + z ≤ y + z) : x ≤ y := by
  refine hP.classes_le_of_forall_natCast_mul_le_add hc (z := z) fun n => ?_
  induction n with
  | zero => simpa using hP.zero_le z
  | succ n ih =>
    calc ((n + 1 : ℕ) : hP.Classes) * x = x + n * x := by push_cast; ring
      _ ≤ x + (n * y + z) := _root_.add_le_add le_rfl ih
      _ = n * y + (x + z) := by ring
      _ ≤ n * y + (y + z) := _root_.add_le_add le_rfl h
      _ = ((n + 1 : ℕ) : hP.Classes) * y + z := by push_cast; ring

/-! ### Cancellation in a closed Strassen preorder -/

/-- Additive cancellation in a closed Strassen preorder: `a + c ≤ b + c` implies `a ≤ b`. -/
theorem le_of_add_le_add_right (hc : ∀ a b, asympLE le a b → le a b) {a b c : R}
    (h : le (a + c) (b + c)) : le a b :=
  hP.toClasses_le_toClasses.1 <| hP.classes_le_of_add_le_add_right hc (z := hP.toClasses c) <| by
    simpa only [toClasses_add] using hP.toClasses_le_toClasses.2 h

/-- Multiplicative cancellation in a closed Strassen preorder: `a * c ≤ b * c` implies `a ≤ b`
when `c` is not below `0`. -/
theorem le_of_mul_le_mul_right (hc : ∀ a b, asympLE le a b → le a b) {a b c : R}
    (h : le (a * c) (b * c)) (hc0 : ¬ le c 0) : le a b := by
  refine hP.toClasses_le_toClasses.1 <| hP.classes_le_of_mul_le_mul_right hc
    (z := hP.toClasses c) (by simpa only [toClasses_mul] using hP.toClasses_le_toClasses.2 h)
    fun h0 => hc0 ?_
  rw [← hP.toClasses_le_toClasses, toClasses_zero, h0]

/-- In a closed Strassen preorder, if `n * a ≤ n * b + c` for every natural number `n`, then
`a ≤ b`. -/
theorem le_of_forall_unaryCast_mul_le_add (hc : ∀ a b, asympLE le a b → le a b) {a b c : R}
    (h : ∀ n : ℕ, le (Nat.unaryCast n * a) (Nat.unaryCast n * b + c)) : le a b :=
  hP.toClasses_le_toClasses.1 <| hP.classes_le_of_forall_natCast_mul_le_add hc
    (z := hP.toClasses c) fun n => by
      simpa only [toClasses_add, toClasses_mul, toClasses_unaryCast] using
        hP.toClasses_le_toClasses.2 (h n)

end IsStrassenPreorder

/-! ### Cancellation in the asymptotic preorder -/

/-- An element is asymptotically below `0` exactly when it is below `0`. -/
theorem asympLE_zero_iff (hP : IsStrassenPreorder le) {a : R} : asympLE le a 0 ↔ le a 0 := by
  refine ⟨fun h => ?_, asympLE_of_le hP⟩
  obtain ⟨f, -, h⟩ := (asympLE_iff_toClasses hP).1 h
  rw [← hP.toClasses_le_toClasses, IsStrassenPreorder.toClasses_zero]
  simpa using h 1

/-- Cancellation in the asymptotic preorder of a Strassen preorder: `a + c ≲ b + c` implies
`a ≲ b`; `a * c ≲ b * c` implies `a ≲ b` when `c` is not below `0`; and if
`n * a ≲ n * b + c` for every natural number `n`, then `a ≲ b`. -/
theorem asympLE_cancel (hP : IsStrassenPreorder le) {a b c : R} :
    (asympLE le (a + c) (b + c) → asympLE le a b) ∧
      (asympLE le (a * c) (b * c) → ¬ le c 0 → asympLE le a b) ∧
      ((∀ n : ℕ, asympLE le (Nat.unaryCast n * a) (Nat.unaryCast n * b + c)) →
        asympLE le a b) := by
  have hQ := isStrassenPreorder_asympLE hP
  have hc : ∀ a b : R, asympLE (asympLE le) a b → asympLE le a b := by
    simp [asympLE_asympLE hP]
  exact ⟨hQ.le_of_add_le_add_right hc,
    fun h hc0 => hQ.le_of_mul_le_mul_right hc h fun h0 => hc0 ((asympLE_zero_iff hP).1 h0),
    hQ.le_of_forall_unaryCast_mul_le_add hc⟩

end TauCeti
