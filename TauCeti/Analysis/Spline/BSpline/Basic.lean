/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# B-splines

For a knot sequence `t : ℕ → ℝ`, the normalized B-spline `TauCeti.bSpline t k i` of degree `k`
with knots `t i, …, t (i + k + 1)` is defined by the Cox–de Boor recurrence

`N_{i,k+1}(x) = (x - tᵢ) / (t_{i+k+1} - tᵢ) N_{i,k}(x)
  + (t_{i+k+2} - x) / (t_{i+k+2} - t_{i+1}) N_{i+1,k}(x)`,

starting from the indicator functions `N_{i,0}` of the half-open knot intervals `[tᵢ, t_{i+1})`.
At repeated knots a denominator may vanish; with the convention `x / 0 = 0` the corresponding
term drops out, as it should, since then `N_{i,k}` or `N_{i+1,k}` has empty support.

## Main definitions

* `TauCeti.bSpline t k i`: the B-spline of degree `k` with first knot `t i`.
* `TauCeti.bSplinePoly t k i l`: a polynomial defined by the same recurrence with polynomial
  coefficients. For nondecreasing `t`, it agrees with the B-spline on `[t l, t (l + 1))`.
* `TauCeti.IsClamped t k n`: the first and last `k + 1` knots among `t 0, …, t (n + k)`
  repeat the two endpoints of the basic interval, with `t` nondecreasing and `k < n`.

## Main results

For a nondecreasing knot sequence `t`:

* `TauCeti.natDegree_bSplinePoly_le`, `TauCeti.bSpline_eq_eval_bSplinePoly`: on each knot interval
  `[t l, t (l + 1))` the B-spline of degree `k` is a polynomial of degree at most `k`.
* `TauCeti.bSpline_eventuallyEq_eval_bSplinePoly`: near a point of the open knot interval
  `(t l, t (l + 1))` the B-spline agrees with this polynomial.
* `TauCeti.bSpline_eq_zero_of_notMem`, `TauCeti.bSpline_nonneg`, `TauCeti.bSpline_pos`: the
  B-spline `bSpline t k i` vanishes outside `[t i, t (i + k + 1))`, is nonnegative, and is positive
  on `(t i, t (i + k + 1))`. In particular it vanishes from its last knot on
  (`TauCeti.bSpline_eq_zero_of_le`).
* `Monotone.sum_mul_bSpline_nonneg`: nonnegative coefficients give a nonnegative spline.
* `TauCeti.IsClamped.Ico_subset`: for clamped knots the first `n` half-open knot spans
  lie in `[t k, t n)`.
* `TauCeti.sum_mul_bSpline_succ`: the Cox–de Boor recurrence rewrites a combination of B-splines
  of degree `k + 1` on `[t (k + 1), t n)` as a combination of B-splines of degree `k`.
* `TauCeti.sum_bSpline_eq_one`: the partition of unity `∑_{i < n} N_{i,k}(x) = 1` for
  `x ∈ [t k, t n)`.
* `Monotone.sum_bSpline_le_one`: the same sum is at most one everywhere on the real line.

For an arbitrary knot sequence:

* `TauCeti.bSplinePoly_eq_zero`: the polynomial piece `bSplinePoly t k i l` on the knot interval
  `[t l, t (l + 1))` is zero for `l < i` or `i + k < l`.
* `TauCeti.bSplinePoly_succ_eq_zero_of_eq`: on an empty knot interval the polynomial pieces of
  positive degree vanish.
* `TauCeti.bSplinePoly_self`, `TauCeti.bSplinePoly_self_add`: the polynomial pieces on the first
  and on the last knot interval of `bSpline t k i` are multiples of `(X - t i) ^ k` and of
  `(t (i + k + 1) - X) ^ k`; at a knot `t (i + 1) = ⋯ = t (i + k)` of multiplicity `k` they take
  the value `1` (`TauCeti.eval_bSplinePoly_self`, `TauCeti.eval_bSplinePoly_self_add`).
* `TauCeti.bSpline_comp_add_right`: shifting the knot sequence shifts the index.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorems 4.15, 4.17 and 4.20.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  (2.8) and (3.4).
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.4 and §2.4.5.

The definition, the support and nonnegativity statements and the partition of unity are adapted
from B. Braams, `lean-NASC`, `NASC/SplinesAndKernels/BSplines.lean`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

noncomputable section

open Polynomial Set Filter Topology

namespace TauCeti

/-- The normalized B-spline of degree `k` with knots `t i, …, t (i + k + 1)`, by the Cox–de Boor
recurrence, with the convention `x / 0 = 0` at repeated knots. -/
def bSpline (t : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if t i ≤ x ∧ x < t (i + 1) then 1 else 0
  | k + 1, i, x =>
    (x - t i) / (t (i + k + 1) - t i) * bSpline t k i x +
      (t (i + k + 2) - x) / (t (i + k + 2) - t (i + 1)) * bSpline t k (i + 1) x

/-- The B-spline of degree `0` is the indicator function of the knot interval
`[t i, t (i + 1))`. -/
@[simp] theorem bSpline_zero (t : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    bSpline t 0 i x = if t i ≤ x ∧ x < t (i + 1) then 1 else 0 := (rfl)

/-- The Cox–de Boor recurrence for B-splines. -/
theorem bSpline_succ (t : ℕ → ℝ) (k i : ℕ) (x : ℝ) :
    bSpline t (k + 1) i x =
      (x - t i) / (t (i + k + 1) - t i) * bSpline t k i x +
        (t (i + k + 2) - x) / (t (i + k + 2) - t (i + 1)) * bSpline t k (i + 1) x := (rfl)

/-- The polynomial defined by the Cox–de Boor recurrence with polynomial coefficients.
For nondecreasing `t`, it agrees with `bSpline t k i` on `[t l, t (l + 1))`. -/
def bSplinePoly (t : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ[X]
  | 0, i, l => if i = l then 1 else 0
  | k + 1, i, l =>
    C (t (i + k + 1) - t i)⁻¹ * (X - C (t i)) * bSplinePoly t k i l +
      C (t (i + k + 2) - t (i + 1))⁻¹ * (C (t (i + k + 2)) - X) * bSplinePoly t k (i + 1) l

/-- The degree-zero base case of the polynomial recurrence is `1` for `i = l` and `0`
otherwise. -/
@[simp] theorem bSplinePoly_zero (t : ℕ → ℝ) (i l : ℕ) :
    bSplinePoly t 0 i l = if i = l then 1 else 0 := (rfl)

/-- The Cox–de Boor recurrence for the polynomial pieces of B-splines. -/
theorem bSplinePoly_succ (t : ℕ → ℝ) (k i l : ℕ) :
    bSplinePoly t (k + 1) i l =
      C (t (i + k + 1) - t i)⁻¹ * (X - C (t i)) * bSplinePoly t k i l +
        C (t (i + k + 2) - t (i + 1))⁻¹ * (C (t (i + k + 2)) - X) *
          bSplinePoly t k (i + 1) l := (rfl)

/-- The polynomial pieces of a B-spline of degree `k` have degree at most `k`. -/
theorem natDegree_bSplinePoly_le (t : ℕ → ℝ) (k i l : ℕ) : (bSplinePoly t k i l).natDegree ≤ k := by
  induction k generalizing i with
  | zero =>
    rw [bSplinePoly_zero]
    split <;> simp
  | succ k ih =>
    rw [bSplinePoly_succ]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _))
        (ih i)).trans (by omega)
    · refine (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans ?_) (ih (i + 1))).trans
        (Nat.add_comm 1 k).le
      exact (natDegree_sub_le_of_le (natDegree_C _).le natDegree_X_le).trans (by simp)

/-- The polynomial piece `bSplinePoly t k i l` on the knot interval `[t l, t (l + 1))` vanishes
for `l < i` or `i + k < l`. -/
theorem bSplinePoly_eq_zero (t : ℕ → ℝ) {k i l : ℕ} (h : l < i ∨ i + k < l) :
    bSplinePoly t k i l = 0 := by
  induction k generalizing i with
  | zero =>
    rw [bSplinePoly_zero, ite_eq_right_iff]
    exact fun h => absurd h (by omega)
  | succ k ih =>
    rw [bSplinePoly_succ, ih (by omega), ih (by omega), mul_zero, mul_zero, add_zero]

/-- On an empty knot interval, `t l = t (l + 1)`, the polynomial pieces of positive degree vanish:
the Cox–de Boor recurrence divides by `t (l + 1) - t l = 0`, read as multiplication by `0`. -/
theorem bSplinePoly_succ_eq_zero_of_eq (t : ℕ → ℝ) (k i : ℕ) {l : ℕ} (hl : t l = t (l + 1)) :
    bSplinePoly t (k + 1) i l = 0 := by
  induction k generalizing i with
  | zero =>
    rw [bSplinePoly_succ, bSplinePoly_zero, bSplinePoly_zero]
    rcases eq_or_ne i l with rfl | h₁
    · simp [← hl]
    rcases eq_or_ne (i + 1) l with rfl | h₂
    · simp [hl]
    · simp [h₁, h₂]
  | succ k ih => rw [bSplinePoly_succ, ih, ih, mul_zero, mul_zero, add_zero]

/-- The polynomial piece of `bSplinePoly t k i` on its first knot interval `[t i, t (i + 1))` is
`(X - t i) ^ k / ((t (i + 1) - t i) ⋯ (t (i + k) - t i))`, with the convention `x / 0 = 0`. -/
theorem bSplinePoly_self (t : ℕ → ℝ) (k i : ℕ) :
    bSplinePoly t k i i =
      C (∏ r ∈ Finset.range k, (t (i + 1 + r) - t i)⁻¹) * (X - C (t i)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bSplinePoly_succ, ih, bSplinePoly_eq_zero t (Or.inl (Nat.lt_succ_self i)),
      Finset.prod_range_succ, Nat.add_right_comm i 1 k]
    simp only [map_mul, mul_zero, add_zero, pow_succ]
    ring

/-- The polynomial piece of `bSplinePoly t k i` on its last knot interval
`[t (i + k), t (i + k + 1))` is
`(t (i + k + 1) - X) ^ k / ((t (i + k + 1) - t (i + 1)) ⋯ (t (i + k + 1) - t (i + k)))`, with
the convention `x / 0 = 0`. -/
theorem bSplinePoly_self_add (t : ℕ → ℝ) (k i : ℕ) :
    bSplinePoly t k i (i + k) =
      C (∏ r ∈ Finset.range k, (t (i + k + 1) - t (i + 1 + r))⁻¹) *
        (C (t (i + k + 1)) - X) ^ k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [bSplinePoly_succ, bSplinePoly_eq_zero t (Or.inr (by omega : i + k < i + (k + 1))),
      show i + (k + 1) = i + 1 + k by omega, ih, Finset.prod_range_succ']
    simp only [show ∀ r, i + 1 + 1 + r = i + 1 + (r + 1) by omega,
      show i + 1 + k + 1 = i + k + 2 by omega, add_zero, map_mul, mul_zero, zero_add, pow_succ]
    ring

/-- At a knot `ξ = t (i + 1) = ⋯ = t (i + k)` of multiplicity `k` after a first knot
`t i ≠ ξ`, the polynomial piece of `bSplinePoly t k i` on the knot interval `[t i, t (i + 1))`
takes the value `1`. -/
theorem eval_bSplinePoly_self {t : ℕ → ℝ} {k i : ℕ} {ξ : ℝ} (hξ : ∀ r < k, t (i + 1 + r) = ξ)
    (hi : t i ≠ ξ) : (bSplinePoly t k i i).eval ξ = 1 := by
  rw [bSplinePoly_self, Finset.prod_congr rfl fun r hr => by rw [hξ r (Finset.mem_range.1 hr)]]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, Finset.prod_const,
    Finset.card_range, ← mul_pow]
  rw [inv_mul_cancel₀ (sub_ne_zero.2 hi.symm), one_pow]

/-- At a knot `ξ = t (i + 1) = ⋯ = t (i + k)` of multiplicity `k` before a last knot
`t (i + k + 1) ≠ ξ`, the polynomial piece of `bSplinePoly t k i` on the knot interval
`[t (i + k), t (i + k + 1))` takes the value `1`. -/
theorem eval_bSplinePoly_self_add {t : ℕ → ℝ} {k i : ℕ} {ξ : ℝ}
    (hξ : ∀ r < k, t (i + 1 + r) = ξ) (hi : t (i + k + 1) ≠ ξ) :
    (bSplinePoly t k i (i + k)).eval ξ = 1 := by
  rw [bSplinePoly_self_add, Finset.prod_congr rfl fun r hr => by rw [hξ r (Finset.mem_range.1 hr)]]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, Finset.prod_const,
    Finset.card_range, ← mul_pow]
  rw [inv_mul_cancel₀ (sub_ne_zero.2 hi), one_pow]

/-- On the knot interval `[t l, t (l + 1))` of a nondecreasing knot sequence, the B-spline
`bSpline t k i` is the polynomial `bSplinePoly t k i l`. -/
theorem bSpline_eq_eval_bSplinePoly {t : ℕ → ℝ} (ht : Monotone t) (k i l : ℕ) {x : ℝ}
    (hx : x ∈ Ico (t l) (t (l + 1))) : bSpline t k i x = (bSplinePoly t k i l).eval x := by
  induction k generalizing i with
  | zero =>
    rw [bSpline_zero, bSplinePoly_zero]
    obtain h | rfl | h := lt_trichotomy i l
    · have hx' : ¬x < t (i + 1) := not_lt.2 ((ht (Nat.succ_le_of_lt h)).trans hx.1)
      simp [h.ne, hx']
    · simp [hx.1, hx.2]
    · have hx' : ¬t i ≤ x := not_le.2 (hx.2.trans_le (ht (Nat.succ_le_of_lt h)))
      simp [h.ne', hx']
  | succ k ih =>
    rw [bSpline_succ, bSplinePoly_succ, ih i, ih (i + 1)]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
    ring

/-- Near a point `ξ` of the open knot interval `(t l, t (l + 1))` of a nondecreasing knot
sequence, the B-spline `bSpline t k i` agrees with the polynomial `bSplinePoly t k i l`. -/
theorem bSpline_eventuallyEq_eval_bSplinePoly {t : ℕ → ℝ} (ht : Monotone t) (k i l : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (t l) (t (l + 1))) :
    bSpline t k i =ᶠ[𝓝 ξ] fun x => (bSplinePoly t k i l).eval x :=
  eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun _ hx =>
    bSpline_eq_eval_bSplinePoly ht k i l (Ioo_subset_Ico_self hx)

/-- Shifting the knot sequence by `s` shifts the index of the B-spline by `s`. -/
theorem bSpline_comp_add_right (t : ℕ → ℝ) (s k i : ℕ) (x : ℝ) :
    bSpline (fun m => t (m + s)) k i x = bSpline t k (i + s) x := by
  induction k generalizing i with
  | zero => simp only [bSpline_zero, Nat.add_right_comm]
  | succ k ih =>
    simp only [bSpline_succ, ih, Nat.add_right_comm _ s]

/-- A B-spline with nondecreasing knots vanishes outside the half-open interval
`[t i, t (i + k + 1))` between its first and last knots. -/
theorem bSpline_eq_zero_of_notMem {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : x ∉ Ico (t i) (t (i + k + 1))) : bSpline t k i x = 0 := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero, mem_Ico] at hx
    simp [bSpline_zero, hx]
  | succ k ih =>
    have hright : t (i + k + 1) ≤ t (i + (k + 1) + 1) := ht (by omega)
    have h₀ : x ∉ Ico (t i) (t (i + k + 1)) := fun hi => hx ⟨hi.1, hi.2.trans_le hright⟩
    have h₁ : x ∉ Ico (t (i + 1)) (t (i + 1 + k + 1)) := by
      have hindex : i + 1 + k + 1 = i + (k + 1) + 1 := by omega
      rw [hindex]
      exact fun hi => hx ⟨(ht (Nat.le_succ _)).trans hi.1, hi.2⟩
    rw [bSpline_succ, ih i h₀, ih (i + 1) h₁, mul_zero, mul_zero, add_zero]

/-- A B-spline with nondecreasing knots vanishes from its last knot `t (i + k + 1)` on. -/
theorem bSpline_eq_zero_of_le {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : t (i + k + 1) ≤ x) : bSpline t k i x = 0 :=
  bSpline_eq_zero_of_notMem ht k i fun h => not_lt.2 hx h.2

/-- A B-spline with nondecreasing knots is nonnegative. -/
theorem bSpline_nonneg {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) (x : ℝ) : 0 ≤ bSpline t k i x := by
  induction k generalizing i with
  | zero =>
    rw [bSpline_zero]
    split <;> norm_num
  | succ k ih =>
    rw [bSpline_succ]
    apply add_nonneg
    · by_cases hi : x ∈ Ico (t i) (t (i + k + 1))
      · exact mul_nonneg (div_nonneg (sub_nonneg.2 hi.1) (sub_nonneg.2 (ht (by omega)))) (ih i)
      · rw [bSpline_eq_zero_of_notMem ht k i hi, mul_zero]
    · by_cases hi : x ∈ Ico (t (i + 1)) (t (i + 1 + k + 1))
      · have hindex : i + 1 + k + 1 = i + k + 2 := by omega
        rw [hindex] at hi
        exact mul_nonneg (div_nonneg (sub_nonneg.2 hi.2.le) (sub_nonneg.2 (ht (by omega))))
          (ih (i + 1))
      · rw [bSpline_eq_zero_of_notMem ht k (i + 1) hi, mul_zero]

/-- With nondecreasing knots, nonnegative coefficients give a nonnegative spline. -/
theorem _root_.Monotone.sum_mul_bSpline_nonneg {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ)
    {s : Finset ℕ} {c : ℕ → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (x : ℝ) :
    0 ≤ ∑ i ∈ s, c i * bSpline t k i x :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (bSpline_nonneg ht k i x)

/-- A B-spline with nondecreasing knots is positive to the left of its last knot, at a point
to the right of its first knot or at or to the right of its penultimate knot. In particular,
this includes the first knot when the first `k + 1` knots coincide. -/
theorem bSpline_pos_of_lt_or_le {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : x < t (i + k + 1)) (h : t i < x ∨ t (i + k) ≤ x) : 0 < bSpline t k i x := by
  induction k generalizing i with
  | zero =>
    have hi : t i ≤ x := h.elim le_of_lt id
    simp [bSpline_zero, hi, hx]
  | succ k ih =>
    rw [bSpline_succ]
    have hindex : i + (k + 1) + 1 = i + k + 2 := by omega
    rw [hindex] at hx
    rcases lt_or_ge x (t (i + k + 1)) with hlt | hge
    · have hi : t i < x := h.elim id fun h' => absurd h' (not_le.2 hlt)
      refine add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.2 hi) (sub_pos.2 (hi.trans hlt)))
        (ih i hlt (Or.inl hi))) ?_
      exact mul_nonneg (div_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 (ht (by omega))))
        (bSpline_nonneg ht k (i + 1) x)
    · have hx' : x < t (i + 1 + k + 1) := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx
      have hge' : t (i + 1 + k) ≤ x := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hge
      have hi₁ : t (i + 1) < t (i + k + 2) := ((ht (by omega)).trans hge).trans_lt hx
      refine add_pos_of_nonneg_of_pos ?_ (mul_pos (div_pos (sub_pos.2 hx) (sub_pos.2 hi₁))
        (ih (i + 1) hx' (Or.inr hge')))
      exact mul_nonneg (div_nonneg (sub_nonneg.2 ((ht (by omega)).trans hge))
        (sub_nonneg.2 (ht (by omega)))) (bSpline_nonneg ht k i x)

/-- A B-spline with nondecreasing knots is positive on the open interval
`(t i, t (i + k + 1))` between its first and last knots. -/
theorem bSpline_pos {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (t i) (t (i + k + 1))) : 0 < bSpline t k i x :=
  bSpline_pos_of_lt_or_le ht k i hx.2 (Or.inl hx.1)

/-- The first `n` B-splines of degree `0` telescope: their sum at `x` is
`[t 0 ≤ x] - [t n ≤ x]`. -/
theorem sum_range_bSpline_zero {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range n, bSpline t 0 i x =
      (if t 0 ≤ x then (1 : ℝ) else 0) - if t n ≤ x then 1 else 0 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bSpline_zero]
    by_cases h₁ : t n ≤ x
    · by_cases h₂ : t (n + 1) ≤ x
      · simp only [h₁, h₂, true_and, not_lt.2 h₂, ite_true, ite_false, add_zero]
      · simp only [h₁, h₂, true_and, lt_of_not_ge h₂, ite_true, ite_false, sub_zero]
        ring
    · have h₂ : ¬t (n + 1) ≤ x := fun h => h₁ ((ht (Nat.le_succ n)).trans h)
      simp only [h₁, h₂, false_and, ite_false, add_zero]

/-- The Cox–de Boor recurrence in a B-spline expansion: for `x ∈ [t (k + 1), t n)`, a
combination `∑_{i < n} cᵢ N_{i,k+1}(x)` of B-splines of degree `k + 1` is the combination of the
B-splines `N_{i,k}` of degree `k` with the coefficients
`((x - tᵢ) cᵢ + (t_{i+k+1} - x) c_{i-1}) / (t_{i+k+1} - tᵢ)`. -/
theorem sum_mul_bSpline_succ {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t (k + 1)) (t n)) (c : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, c i * bSpline t (k + 1) i x =
      ∑ i ∈ Finset.range n, (c i * (x - t i) + c (i - 1) * (t (i + k + 1) - x)) /
        (t (i + k + 1) - t i) * bSpline t k i x := by
  let G := fun i : ℕ =>
    c (i - 1) * ((t (i + k + 1) - x) / (t (i + k + 1) - t i) * bSpline t k i x)
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [bSpline_eq_zero_of_le ht k 0 (by simpa only [Nat.zero_add] using hx.1), mul_zero,
      mul_zero]
  have hGn : G n = 0 := by
    dsimp only [G]
    rw [bSpline_eq_zero_of_notMem ht k n fun h => not_le.2 hx.2 h.1, mul_zero, mul_zero]
  have hsum := (Finset.sum_range_succ' G n).symm.trans (Finset.sum_range_succ G n)
  rw [hG0, hGn, add_zero, add_zero] at hsum
  calc
    _ = ∑ i ∈ Finset.range n,
        (c i * ((x - t i) / (t (i + k + 1) - t i) * bSpline t k i x) + G (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hindex : i + 1 + k + 1 = i + k + 2 := by omega
      simp only [bSpline_succ, G, hindex, Nat.add_sub_cancel, mul_add]
    _ = ∑ i ∈ Finset.range n,
        (c i * ((x - t i) / (t (i + k + 1) - t i) * bSpline t k i x) + G i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      simp only [G]
      ring

/-- **Partition of unity** for B-splines: for nondecreasing knots and `x ∈ [t k, t n)`, the
B-splines of degree `k` with indices `0, …, n - 1` sum to one at `x`. -/
theorem sum_bSpline_eq_one {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t k) (t n)) : ∑ i ∈ Finset.range n, bSpline t k i x = 1 := by
  induction k with
  | zero =>
    simp only [sum_range_bSpline_zero ht, hx.1, not_le.2 hx.2, ite_true, ite_false, sub_zero]
  | succ k ih =>
    have h := sum_mul_bSpline_succ ht hx fun _ => 1
    simp only [one_mul] at h
    rw [h, ← ih ⟨(ht (Nat.le_succ k)).trans hx.1, hx.2⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x ∈ Ico (t i) (t (i + k + 1))
    · rw [sub_add_sub_cancel', div_self (sub_ne_zero.2 (hi.1.trans_lt hi.2).ne'), one_mul]
    · rw [bSpline_eq_zero_of_notMem ht k i hi, mul_zero]

/-- For nondecreasing knots the first `n` B-splines of degree `k` sum to at most one
even outside the basic interval. -/
theorem _root_.Monotone.sum_bSpline_le_one {t : ℕ → ℝ} (ht : Monotone t) (k n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range n, bSpline t k i x ≤ 1 := by
  by_cases hx : x ∈ Ico (t 0) (t (n + k))
  · -- Prepend k copies of the first knot so the partition covers every original span.
    let u (i : ℕ) := t (i - k)
    have hu : Monotone u := fun _ _ h => ht (Nat.sub_le_sub_right h k)
    have hux : x ∈ Ico (u k) (u (n + k + k)) := by
      simpa only [u, Nat.sub_self, Nat.add_sub_cancel] using hx
    refine le_trans ?_ (sum_bSpline_eq_one hu hux).le
    refine Finset.sum_le_sum_of_injOn (· + k) (add_left_injective k).injOn ?_ ?_
      (fun i _ _ => bSpline_nonneg hu k i x)
    · simp only [Finset.image_subset_iff, Finset.mem_range]
      omega
    · intro i _
      rw [← bSpline_comp_add_right]
      simp only [u, Nat.add_sub_cancel, le_refl]
  · refine (Finset.sum_eq_zero ?_).trans_le zero_le_one
    intro i hi
    rw [Finset.mem_range] at hi
    exact bSpline_eq_zero_of_notMem ht k i fun h =>
      hx (Ico_subset_Ico (ht (Nat.zero_le i)) (ht (by omega)) h)

/-- A nondecreasing knot sequence clamped on `[t k, t n]`, with `k < n` and at least
`k + 1` copies of each endpoint. The interval may collapse to a point. -/
structure IsClamped (t : ℕ → ℝ) (k n : ℕ) : Prop where
  monotone : Monotone t
  lt : k < n
  left : ∀ i ≤ k, t i = t k
  right : ∀ i, n ≤ i → i ≤ n + k → t i = t n

/-- With clamped knots every knot span of the first `n` splines lies in the basic interval. -/
theorem IsClamped.Ico_subset {t : ℕ → ℝ} {k n : ℕ} (ht : IsClamped t k n) {j : ℕ} (hj : j < n) :
    Ico (t j) (t (j + k + 1)) ⊆ Ico (t k) (t n) := by
  apply Ico_subset_Ico
  · rw [← ht.left 0 (Nat.zero_le k)]
    exact ht.monotone (Nat.zero_le j)
  · rw [← ht.right (n + k) (by omega) le_rfl]
    exact ht.monotone (by omega)

end TauCeti
