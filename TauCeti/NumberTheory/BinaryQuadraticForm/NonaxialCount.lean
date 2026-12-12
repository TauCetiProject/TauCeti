/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.SpecialFunctions.Integrals.OneSubSqMulSqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.ParabolaMidpointSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# The nonaxial lattice-point count of a binary quadratic form

For an integral binary quadratic form `q = a x² + b x y + c y²` and a real `t`, the nonaxial count
`N_q(t)` is the number of lattice points `(m, n)` with `n ≥ 1` and `q(m, n) ≤ t`. For a positive
definite form of discriminant `-d < 0`, `N_q(t) = π t / √d + O(√t)`, where `π t / √d` is the area
of the half-ellipse `q ≤ t, y > 0`; in particular `N_q(t) ∼ π t / √d` as `t → ∞`. For a reduced
form every counted value is moreover at least `c ≥ √d / 2`, and Oesterlé's integrated
lattice-point estimate compares `N_q(t)` with `π t / √d` after one integration:
```
∫₀^A N_q(t) dt ≤ ∫₀^A (π t / √d) · 1_{[√d/2, ∞)}(t) dt.
```
In terms of measures, the cumulative masses of `ν_q = ∑_{n ≥ 1} δ_{q(m, n)}` and of
`(π / 2) δ_{√d/2} + (π / √d) · 1_{[√d/2, ∞)} dt` are compared after integration; this is the input
that a positive Mellin comparison turns into a bound for the Epstein sums of `q`.

## Main definitions

* `TauCeti.BinaryQuadraticForm.nonaxialCount q t`: the number `N_q(t)` of `(m, n) ∈ ℤ × ℤ` with
  `n ≥ 1` and `q(m, n) ≤ t`, as a natural cardinality.

## Main results

* `TauCeti.BinaryQuadraticForm.finite_setOf_nonaxial`,
  `TauCeti.BinaryQuadraticForm.nonaxialCount_mono` and
  `TauCeti.BinaryQuadraticForm.intervalIntegrable_nonaxialCount`: for a positive definite form the
  counted set is finite, and `N_q` is monotone and integrable on bounded intervals.
* `TauCeti.BinaryQuadraticForm.nonaxialCount_eq_zero_of_lt` and
  `TauCeti.BinaryQuadraticForm.nonaxialCount_eq_zero_of_lt_sqrt_div_two`: for a reduced form,
  `N_q(t) = 0` when `t < c`, in particular when `t < √d / 2`.
* `TauCeti.BinaryQuadraticForm.integral_nonaxialCount_le`: Oesterlé's integrated estimate.
* `TauCeti.BinaryQuadraticForm.abs_nonaxialCount_sub_le`: for a positive definite form and
  `t ≥ 0`, `|N_q(t) - π t / √d| ≤ 2 (√(a / d) + 1 / √a) √t`.
* `TauCeti.BinaryQuadraticForm.isEquivalent_nonaxialCount`: the asymptotic
  `N_q(t) ∼ π t / √d` as `t → ∞`.

## Proof of the integrated estimate

The integral of `N_q` over `[0, A]` is `∑ (A - q(m, n))` over the counted points. Writing
`q(m, n) = a u² + κ n²` with `u = m + b n / (2 a)` and `κ = d / (4 a)`, the point `(m, n)` is
given the cell `[u - 1/2, u + 1/2] × [n - 1, n]` in the coordinates `(u, y)`, in which the cells
of distinct points do not overlap and all lie in the half-plane `y ≥ 0`. The mean of the concave
function `A - a u² - κ y²` over the cell is `A - q(m, n) + δ_n`, where
`δ_n = κ (n - 1/3) - a / 12 ≥ π √d / 16` because `3 a² ≤ d`. Integrating row by row
(`TauCeti.sum_sub_mul_sq_add_le` in `u`, then over `y ∈ [0, √(A / κ)]`) bounds the sum of these
means by `π A² / (2 √d)`, the integral of `(A - q)₊` over the half-plane. With at least two points
the gains `δ_n` pay for the correction `π √d / 8`; with at most one point the estimate is
elementary, as `q(m, n) ≥ c ≥ √d / 2`.

## Proof of the asymptotic

The points of `N_q(t)` in the row `n ≥ 1` are the integers of an interval of length
`2 √((t - κ n²) / a)`, so they number that length up to one, and the rows with `κ n² > t` are
empty. As the row length is decreasing in `n`, the sum over the `N ≤ √(t / κ)` nonempty rows is
within the first row length `2 √(t / a)` of the integral `π t / √d` of the row lengths
(`AntitoneOn.abs_sum_range_sub_integral_le`). Both errors are `O(√t)`.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
  1983/84, exposé 631, Astérisque **121–122** (1985), 309–323, §1.3.
-/

public section

open MeasureTheory Set Real

namespace TauCeti

/-- One row of cells: if the points `x v`, `v ∈ Q`, are pairwise at least `1` apart, then the
integrals over `y ∈ [k, k + 1]` of `A - κ y² - a (x v² + 1/12)` sum to at most the integral of
the area function `(4 / 3) (A - κ y²) √((A - κ y²) / a)` of `sum_sub_mul_sq_add_le`. -/
private theorem sum_integral_row_le {ι : Type*} {a κ A : ℝ} (ha : 0 < a) (k : ℝ) (Q : Finset ι)
    (x : ι → ℝ) (hx : (Q : Set ι).Pairwise fun v w ↦ 1 ≤ |x v - x w|) :
    ∑ v ∈ Q, ∫ y in k..(k + 1), (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)) ≤
      ∫ y in k..(k + 1), 4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a) := by
  rw [← intervalIntegral.integral_finsetSum fun v _ ↦ (by fun_prop : Continuous fun y : ℝ ↦
    A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)).intervalIntegrable _ _]
  exact intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun y : ℝ ↦
      ∑ v ∈ Q, (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ ↦
      4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a)).intervalIntegrable _ _)
    fun y _ ↦ sum_sub_mul_sq_add_le Q x hx ha _

/-- **The cells of a set of lattice points.** Let the points `v ∈ P` lie in rows `v.2 ≥ 1` with
`κ v.2² ≤ A`, and let the points `x v` of each row be pairwise at least `1` apart. Then the
integrals over `y ∈ [v.2 - 1, v.2]` of `A - κ y² - a (x v² + 1/12)` sum to at most
`π A² / (4 √(a κ))`, the integral of `(A - a u² - κ y²)₊` over the half-plane `y ≥ 0`. -/
private theorem sum_integral_cell_le {a κ A : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hA : 0 ≤ A)
    (P : Finset (ℤ × ℤ)) (x : ℤ × ℤ → ℝ) (hP : ∀ v ∈ P, 1 ≤ v.2 ∧ κ * (v.2 : ℝ) ^ 2 ≤ A)
    (hx : ∀ v ∈ P, ∀ w ∈ P, v.2 = w.2 → v ≠ w → 1 ≤ |x v - x w|) :
    ∑ v ∈ P, ∫ y in ((v.2 : ℝ) - 1)..(v.2 : ℝ), (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)) ≤
      π * A ^ 2 / (4 * √(a * κ)) := by
  set Y := √(A / κ) with hY
  set f : ℝ → ℝ := fun y ↦ 4 / 3 * (A - κ * y ^ 2) * √((A - κ * y ^ 2) / a) with hf_def
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ y, 0 ≤ f y := fun y ↦ by
    rcases le_total 0 (A - κ * y ^ 2) with h | h
    · positivity
    · simp only [hf_def, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h ha.le),
        mul_zero, le_refl]
  -- the row `v.2 = k + 1` is sent to `k < ⌊Y⌋₊`
  set N := ⌊Y⌋₊
  have hmaps : ∀ v ∈ P, (v.2 - 1).toNat ∈ Finset.range N := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := hP v hv
    have h3 : v.2 ≤ ⌊Y⌋ := Int.le_floor.2 <| by
      rw [hY, Real.le_sqrt (by exact_mod_cast (zero_le_one.trans h1)) (div_nonneg hA hκ.le),
        le_div_iff₀ hκ]
      linarith
    rw [Finset.mem_range, show N = ⌊Y⌋.toNat from (Int.floor_toNat Y).symm]
    omega
  have hrow : ∀ k ∈ Finset.range N, ∑ v ∈ P with (v.2 - 1).toNat = k,
      ∫ y in ((v.2 : ℝ) - 1)..(v.2 : ℝ), (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)) ≤
        ∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), f y := fun k _ ↦ by
    have hQ : ∀ v ∈ P.filter fun v ↦ (v.2 - 1).toNat = k, v.2 = (k : ℤ) + 1 := fun v hv ↦ by
      have := (hP v (Finset.mem_filter.1 hv).1).1
      have := (Finset.mem_filter.1 hv).2
      omega
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [show (v.2 : ℝ) = k + 1 by exact_mod_cast hQ v hv,
      add_sub_cancel_right], Nat.cast_succ]
    exact sum_integral_row_le ha _ _ x fun v hv w hw hvw ↦
      hx v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 ((hQ v hv).trans (hQ w hw).symm)
        hvw
  calc _ = ∑ k ∈ Finset.range N, ∑ v ∈ P with (v.2 - 1).toNat = k,
          ∫ y in ((v.2 : ℝ) - 1)..(v.2 : ℝ), (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range N, ∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), f y := Finset.sum_le_sum hrow
    _ = ∫ y in (0 : ℝ)..(N : ℝ), f y := by
        rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hfc.intervalIntegrable _ _]
        simp
    _ ≤ ∫ y in (0 : ℝ)..Y, f y :=
        intervalIntegral.integral_mono_interval le_rfl (Nat.cast_nonneg _)
          (Nat.floor_le (Real.sqrt_nonneg _)) (Filter.Eventually.of_forall hf0)
          (hfc.intervalIntegrable _ _)
    _ = π * A ^ 2 / (4 * √(a * κ)) := integral_mul_sqrt_sub_mul_sq ha hκ hA

/-- For `0 < d` and `√d / 2 ≤ A`, `∫₀^A (π t / √d) · 1_{[√d/2, ∞)}(t) dt` is
`π (A² - (√d / 2)²) / (2 √d)`. -/
private theorem integral_ite_sqrt_div_two_le {d : ℕ} (hd : 0 < d) {A : ℝ} (hA : √d / 2 ≤ A) :
    ∫ t in (0 : ℝ)..A, (if √d / 2 ≤ t then π * t / √d else 0) =
      π * (A ^ 2 - (√d / 2) ^ 2) / (2 * √d) := by
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  simp_rw [← mem_Ici, ← indicator_apply (Ici (√d / 2)) fun t ↦ π * t / √d]
  rw [intervalIntegral.integral_indicator_Ici_eq_integral_max ((half_pos hsd).le.trans hA) hA
    (.inr Real.volume_singleton), max_eq_right (half_pos hsd).le, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_id]
  field_simp

/-- For `0 < √d / 2 ≤ A`, `A - √d / 2 ≤ π (A² - (√d / 2)²) / (2 √d)`, as `A + √d / 2 ≥ √d`
and `π ≥ 2`. -/
private theorem sub_le_pi_mul_sq_sub_sq_div {s A : ℝ} (hs : 0 < s) (hA : s / 2 ≤ A) :
    A - s / 2 ≤ π * (A ^ 2 - (s / 2) ^ 2) / (2 * s) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pi_gt_three, mul_nonneg (sub_nonneg.2 hA) hs.le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hA) hs.le) (sub_nonneg.2 pi_gt_three.le)]

/-- If `0 < a`, `3 a² ≤ d` and `1 ≤ n`, then `π √d / 16 ≤ (d / (4 a)) (n - 1/3) - a / 12`: the gain
of a cell in row `n` over the value of `A - q` at its lattice point. -/
private theorem pi_mul_sqrt_div_sixteen_le {a d n : ℝ} (ha : 0 < a) (h3a : 3 * a ^ 2 ≤ d)
    (hn : 1 ≤ n) : π * √d / 16 ≤ d / (4 * a) * (n - 1 / 3) - a / 12 := by
  have hd : 0 ≤ d := le_trans (by positivity) h3a
  have hmono : d / (4 * a) * (2 / 3) ≤ d / (4 * a) * (n - 1 / 3) := by
    gcongr
    linarith
  -- `a ≤ 0.58 √d`, so `3 π a √d ≤ 9.45 · 0.58 d ≤ 8 d - 4 a²`
  have hle : a ≤ 0.58 * √d := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hd]
    nlinarith
  have e1 : a * √d ≤ 0.58 * d := by
    nlinarith [mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg d), Real.mul_self_sqrt hd]
  have e2 : π * (a * √d) ≤ 3.15 * (a * √d) :=
    mul_le_mul_of_nonneg_right pi_lt_d2.le (by positivity)
  have hkey : π * √d / 16 ≤ d / (4 * a) * (2 / 3) - a / 12 := by
    rw [show d / (4 * a) * (2 / 3) - a / 12 = (8 * d - 4 * a ^ 2) / (48 * a) by
      field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

namespace BinaryQuadraticForm

variable {q : BinaryQuadraticForm ℤ}

/-- The **nonaxial count** `N_q(t)` of an integral binary quadratic form `q`: the number of
lattice points `(m, n)` with `n ≥ 1` and `q(m, n) ≤ t`. For a positive definite form the set is
finite (`finite_setOf_nonaxial`); otherwise the natural cardinality may be the junk value `0`. -/
noncomputable def nonaxialCount (q : BinaryQuadraticForm ℤ) (t : ℝ) : ℕ :=
  {v : ℤ × ℤ | 1 ≤ v.2 ∧ (q.eval v.1 v.2 : ℝ) ≤ t}.ncard

/-- `N_q(t)` is the natural cardinality of `{(m, n) | 1 ≤ n ∧ q(m, n) ≤ t}`. -/
theorem nonaxialCount_def (q : BinaryQuadraticForm ℤ) (t : ℝ) :
    q.nonaxialCount t = {v : ℤ × ℤ | 1 ≤ v.2 ∧ (q.eval v.1 v.2 : ℝ) ≤ t}.ncard :=
  (rfl)

/-- For a positive definite form there are finitely many `(m, n)` with `n ≥ 1` and
`q(m, n) ≤ t`. -/
theorem finite_setOf_nonaxial (ha : 0 < q.a) (hD : q.discrim < 0) (t : ℝ) :
    {v : ℤ × ℤ | 1 ≤ v.2 ∧ (q.eval v.1 v.2 : ℝ) ≤ t}.Finite := by
  have hD' : q.b ^ 2 - 4 * q.a * q.c ≤ -1 := by
    rw [discrim_def, discrim] at hD
    lia
  have hc : 0 < q.c := by nlinarith [sq_nonneg q.b]
  set B : ℤ := 4 * (q.a + q.c) * ⌊t⌋
  refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset ?_
  rintro ⟨m, n⟩ ⟨-, hv⟩
  have hT : q.eval m n ≤ ⌊t⌋ := Int.le_floor.2 hv
  -- `4 a q(m, n) = (2 a m + b n)² + d n²` and `4 c q(m, n) = (2 c n + b m)² + d m²`, `d ≥ 1`
  have h1 : n ^ 2 ≤ 4 * q.a * q.eval m n := by
    rw [eval_def]
    nlinarith [sq_nonneg (2 * q.a * m + q.b * n), sq_nonneg n]
  have h2 : m ^ 2 ≤ 4 * q.c * q.eval m n := by
    rw [eval_def]
    nlinarith [sq_nonneg (2 * q.c * n + q.b * m), sq_nonneg m]
  have hq0 : 0 ≤ q.eval m n := by
    rw [eval_def]
    nlinarith [sq_nonneg (2 * q.a * m + q.b * n), sq_nonneg n]
  have : 0 ≤ ⌊t⌋ := hq0.trans hT
  have h1' := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℤ) ≤ 4 * q.a)
  have h2' := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℤ) ≤ 4 * q.c)
  have : 4 * q.a * ⌊t⌋ ≤ B := by nlinarith
  have : 4 * q.c * ⌊t⌋ ≤ B := by nlinarith
  have := Int.le_self_sq m
  have := Int.le_self_sq (-m)
  have := Int.le_self_sq n
  have := Int.le_self_sq (-n)
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- For a positive definite form, `N_q` is monotone. -/
theorem nonaxialCount_mono (ha : 0 < q.a) (hD : q.discrim < 0) : Monotone q.nonaxialCount :=
  fun _ t hst ↦ Set.ncard_le_ncard (fun _ hv ↦ ⟨hv.1, hv.2.trans hst⟩)
    (finite_setOf_nonaxial ha hD t)

/-- For a positive definite form, `N_q` is integrable on every bounded interval, being
monotone. -/
theorem intervalIntegrable_nonaxialCount (ha : 0 < q.a) (hD : q.discrim < 0) (s t : ℝ) :
    IntervalIntegrable (fun t ↦ (q.nonaxialCount t : ℝ)) volume s t :=
  (Nat.mono_cast.comp (nonaxialCount_mono ha hD)).intervalIntegrable

/-- The values of a reduced form at the counted points are at least `c`, as reals. -/
private theorem c_le_eval_of_one_le (hq : IsReducedForm q) {v : ℤ × ℤ} (hv : 1 ≤ v.2) :
    (q.c : ℝ) ≤ q.eval v.1 v.2 := by
  exact_mod_cast hq.c_le_eval v.1 (by lia : v.2 ≠ 0)

/-- For a reduced form, `N_q(t) = 0` when `t < c`: every value `q(m, n)` with `n ≠ 0` is at
least `c` (`IsReducedForm.c_le_eval`). -/
theorem nonaxialCount_eq_zero_of_lt (hq : IsReducedForm q) {t : ℝ} (ht : t < q.c) :
    q.nonaxialCount t = 0 := by
  refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun v hv ↦ ?_)).trans
    (Set.ncard_empty _)
  exact ((c_le_eval_of_one_le hq hv.1).trans hv.2).not_gt ht

/-- For a reduced form of discriminant `-d`, `N_q(t) = 0` when `t < √d / 2`, as `√d / 2 ≤ c`. -/
theorem nonaxialCount_eq_zero_of_lt_sqrt_div_two (hq : IsReducedForm q) {d : ℕ}
    (hdiscr : q.discrim = -d) {t : ℝ} (ht : t < √d / 2) : q.nonaxialCount t = 0 :=
  nonaxialCount_eq_zero_of_lt hq (ht.trans_le (hq.sqrt_div_two_le_c hdiscr))

/-- Completing the square: for a form of discriminant `-d` with `a ≠ 0`,
`q(m, n) = a (m + b n / (2 a))² + (d / (4 a)) n²`. -/
private theorem cast_eval_eq (ha : q.a ≠ 0) {d : ℕ} (hdiscr : q.discrim = -d) (m n : ℤ) :
    (q.eval m n : ℝ) = q.a * (m + q.b * n / (2 * q.a)) ^ 2 + d / (4 * q.a) * n ^ 2 := by
  have hdR : (d : ℝ) = 4 * q.a * q.c - q.b ^ 2 := by
    have h : (q.b ^ 2 - 4 * q.a * q.c : ℝ) = -d := by
      exact_mod_cast (show q.b ^ 2 - 4 * q.a * q.c = -(d : ℤ) by
        rw [← hdiscr, discrim_def, discrim])
    linarith
  have ha' : (q.a : ℝ) ≠ 0 := by exact_mod_cast ha
  simp only [eval_def, Int.cast_add, Int.cast_mul, Int.cast_pow, hdR]
  field_simp
  ring

/-- `∫₀^A N_q(t) dt = ∑ (A - q(m, n))`, the sum over the counted points with `q(m, n) ≤ A`. -/
private theorem integral_nonaxialCount_eq_sum (hq : IsReducedForm q) (ha : 0 < q.a)
    (hD : q.discrim < 0) {A : ℝ} (hA : 0 ≤ A) :
    ∫ t in (0 : ℝ)..A, (q.nonaxialCount t : ℝ) =
      ∑ v ∈ (finite_setOf_nonaxial ha hD A).toFinset, (A - q.eval v.1 v.2) := by
  set P := (finite_setOf_nonaxial ha hD A).toFinset
  have hN : ∀ t ∈ uIcc 0 A, (q.nonaxialCount t : ℝ) =
      ∑ v ∈ P, (Ici (q.eval v.1 v.2 : ℝ)).indicator 1 t := by
    intro t ht
    rw [uIcc_of_le hA, mem_Icc] at ht
    simp only [indicator_apply, mem_Ici, Pi.one_apply]
    rw [Finset.sum_boole, nonaxialCount_def, ← Set.ncard_coe_finset]
    congr 2
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, P, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [intervalIntegral.integral_congr hN, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [P, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    have hc0 : (0 : ℝ) ≤ q.c := by exact_mod_cast hq.c_nonneg
    have hv0 := hc0.trans (c_le_eval_of_one_le hq hv.1)
    rw [intervalIntegral.integral_indicator_Ici_eq_integral_max (hv0.trans hv.2) hv.2
      (.inr Real.volume_singleton), max_eq_right hv0]
    simp
  · exact fun v _ ↦ intervalIntegrable_indicator_one measurableSet_Ici.nullMeasurableSet _ _

/-- The lattice estimate behind `integral_nonaxialCount_le`: for counted points `(m, n)` with
`q(m, n) ≤ A`, the sum of `A - q(m, n) + δ_n`, where `δ_n = (d / (4 a)) (n - 1/3) - a / 12`, is at
most `π A² / (2 √d)`. Each summand is the integral of `A - a u² - κ y²` over the cell
`[u - 1/2, u + 1/2] × [n - 1, n]` of the point, in coordinates where `q = a u² + κ y²`. -/
private theorem sum_sub_eval_add_le (hqa : 0 < q.a) {d : ℕ} (hd : 0 < d)
    (hdiscr : q.discrim = -d) {A : ℝ} (P : Finset (ℤ × ℤ))
    (hP : ∀ v ∈ P, 1 ≤ v.2 ∧ (q.eval v.1 v.2 : ℝ) ≤ A) :
    ∑ v ∈ P, (A - q.eval v.1 v.2 + (d / (4 * q.a) * (v.2 - 1 / 3) - q.a / 12)) ≤
      π * A ^ 2 / (2 * √d) := by
  have ha : (0 : ℝ) < q.a := by exact_mod_cast hqa
  set a : ℝ := (q.a : ℝ)
  set κ : ℝ := d / (4 * a) with hκ_def
  have hκ : 0 < κ := by positivity
  rcases P.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp only [Finset.sum_empty]
    positivity
  -- the coordinates `(u, n)` in which `q(m, n) = a u² + κ n²`
  set x : ℤ × ℤ → ℝ := fun v ↦ v.1 + q.b * v.2 / (2 * a) with hx_def
  have heval : ∀ v : ℤ × ℤ, (q.eval v.1 v.2 : ℝ) = a * x v ^ 2 + κ * (v.2 : ℝ) ^ 2 := fun v ↦
    cast_eval_eq hqa.ne' hdiscr v.1 v.2
  have hA : 0 ≤ A := by
    have := (hP v₀ hv₀).2
    rw [heval] at this
    nlinarith [sq_nonneg (x v₀), sq_nonneg (v₀.2 : ℝ)]
  have hcell : ∀ v : ℤ × ℤ, A - q.eval v.1 v.2 + (κ * (v.2 - 1 / 3) - a / 12) =
      ∫ y in ((v.2 : ℝ) - 1)..(v.2 : ℝ), (A - κ * y ^ 2 - a * (x v ^ 2 + 1 / 12)) := fun v ↦ by
    simp only [sub_right_comm A (κ * _)]
    rw [integral_sub_mul_sq, heval]
    ring
  have hle := sum_integral_cell_le ha hκ hA P x
    (fun v hv ↦ ⟨(hP v hv).1, by nlinarith [heval v, (hP v hv).2, sq_nonneg (x v)]⟩)
    fun v _ w _ h2 hvw ↦ by
      have h1 : v.1 ≠ w.1 := fun h ↦ hvw (Prod.ext h h2)
      have : (1 : ℝ) ≤ |(v.1 : ℝ) - w.1| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h1)
      simpa only [hx_def, h2, add_sub_add_right_eq_sub] using this
  have hak : √(a * κ) = √d / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hκ_def]
    field_simp
    linear_combination 4 * Real.sq_sqrt d.cast_nonneg
  rw [Finset.sum_congr rfl fun v _ ↦ hcell v]
  refine hle.trans_eq ?_
  rw [hak]
  ring

/-- **Oesterlé's integrated nonaxial lattice-point estimate.** For a reduced integral form `q` of
discriminant `-d < 0` and every real `A`,
```
∫₀^A N_q(t) dt ≤ ∫₀^A (π t / √d) · 1_{[√d/2, ∞)}(t) dt.
```
The right side is the integrated cumulative mass of `(π / 2) δ_{√d/2} + (π / √d) dt` on
`[√d/2, ∞)`, so this compares the measure `∑_{n ≥ 1} δ_{q(m, n)}` with that comparison measure
after one integration (Oesterlé, §1.3). -/
theorem integral_nonaxialCount_le (hq : IsReducedForm q) {d : ℕ} (hd : 0 < d)
    (hdiscr : q.discrim = -d) (A : ℝ) :
    ∫ t in (0 : ℝ)..A, (q.nonaxialCount t : ℝ) ≤
      ∫ t in (0 : ℝ)..A, if √d / 2 ≤ t then π * t / √d else 0 := by
  have hD : q.discrim < 0 := by
    rw [hdiscr]
    lia
  have ha : 0 < q.a :=
    pos_of_nonneg_of_discrim_lt_zero hq.a_nonneg (by rwa [← discrim_def])
  have hcs := hq.sqrt_div_two_le_c hdiscr
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rcases lt_or_ge A (√d / 2) with hAs | hAs
  · -- both integrands vanish between `0` and `A < √d / 2`
    have hlt : ∀ t ∈ uIcc 0 A, t < √d / 2 := fun t ht ↦ ht.2.trans_lt (max_lt (by positivity) hAs)
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        simp [nonaxialCount_eq_zero_of_lt hq ((hlt t ht).trans_le hcs)],
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
        ite_eq_right (not_le.2 (hlt t ht))]
  rw [integral_ite_sqrt_div_two_le hd hAs]
  rw [integral_nonaxialCount_eq_sum hq ha hD ((half_pos hsd).le.trans hAs)]
  set P := (finite_setOf_nonaxial ha hD A).toFinset
  have hP : ∀ v ∈ P, 1 ≤ v.2 ∧ (q.eval v.1 v.2 : ℝ) ≤ A := fun v hv ↦ by
    simpa [P] using hv
  rcases Nat.lt_or_ge P.card 2 with hP2 | hP2
  · -- at most one point: `A - q(m, n) ≤ A - √d / 2 ≤ π (A² - d / 4) / (2 √d)`
    calc ∑ v ∈ P, (A - q.eval v.1 v.2) ≤ ∑ _v ∈ P, (A - √d / 2) :=
          Finset.sum_le_sum fun v hv ↦ by linarith [c_le_eval_of_one_le hq (hP v hv).1]
      _ = P.card * (A - √d / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (A - √d / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 hP2) (by linarith)
      _ ≤ π * (A ^ 2 - (√d / 2) ^ 2) / (2 * √d) :=
          (one_mul _).trans_le (sub_le_pi_mul_sq_sub_sq_div hsd hAs)
  · -- at least two points: each gains `δ_n ≥ π √d / 16`
    have h3a : 3 * (q.a : ℝ) ^ 2 ≤ d := by
      exact_mod_cast (show 3 * q.a ^ 2 ≤ (d : ℤ) by
        simpa [hdiscr] using hq.three_mul_a_sq_le_neg_discrim)
    have hmain := sum_sub_eval_add_le ha hd hdiscr P hP
    rw [Finset.sum_add_distrib] at hmain
    have hsum : P.card * (π * √d / 16) ≤
        ∑ v ∈ P, (d / (4 * q.a) * (v.2 - 1 / 3) - q.a / 12 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv ↦ pi_mul_sqrt_div_sixteen_le (by exact_mod_cast ha) h3a
        (by exact_mod_cast (hP v hv).1)
    have hcard : (2 : ℝ) ≤ P.card := by exact_mod_cast hP2
    have hfinal : π * (A ^ 2 - (√d / 2) ^ 2) / (2 * √d) =
        π * A ^ 2 / (2 * √d) - 2 * (π * √d / 16) := by
      field_simp
      ring
    rw [hfinal]
    nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ π * √d / 16)]

/-! ### The asymptotic `N_q(t) ∼ π t / √d` -/

/-- The row `n` of the count: the integers `m` with `q(m, n) ≤ t` fill the integer points of an
interval of length `2 √((t - κ n²) / a)`, `κ = d / (4 a)`, so they number that length up to one.
-/
private theorem ncard_row_bounds (ha : 0 < q.a) {d : ℕ} (hdiscr : q.discrim = -d) (n : ℤ)
    (t : ℝ) :
    2 * √((t - d / (4 * q.a) * n ^ 2) / q.a) - 1 ≤
        ({m : ℤ | (q.eval m n : ℝ) ≤ t}.ncard : ℝ) ∧
      ({m : ℤ | (q.eval m n : ℝ) ≤ t}.ncard : ℝ) ≤
        2 * √((t - d / (4 * q.a) * n ^ 2) / q.a) + 1 := by
  have ha' : (0 : ℝ) < q.a := by exact_mod_cast ha
  set s : ℝ := (t - d / (4 * q.a) * n ^ 2) / q.a with hs
  set c : ℝ := -(q.b * n / (2 * q.a)) with hc
  have hmem (m : ℤ) : (q.eval m n : ℝ) ≤ t ↔ ((m : ℝ) - c) ^ 2 ≤ s := by
    rw [cast_eval_eq ha.ne' hdiscr, hs, hc, le_div_iff₀ ha', sub_neg_eq_add]
    constructor <;> intro h <;> linarith
  rcases lt_or_ge s 0 with hs0 | hs0
  · -- no point at all in this row
    have hempty : {m : ℤ | (q.eval m n : ℝ) ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun m hm ↦
        (((hmem m).1 hm).trans_lt hs0).not_ge (sq_nonneg _)
    rw [hempty, Set.ncard_empty, Real.sqrt_eq_zero_of_nonpos hs0.le]
    norm_num
  have hrow : {m : ℤ | (q.eval m n : ℝ) ≤ t} = ↑(Finset.Icc ⌈c - √s⌉ ⌊c + √s⌋) := by
    ext m
    rw [Set.mem_ofPred_eq, hmem, Real.sq_le hs0, Finset.coe_Icc, Set.mem_Icc, Int.ceil_le,
      Int.le_floor]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hrow, Set.ncard_coe_finset]
  have hr := Real.sqrt_nonneg s
  refine ⟨?_, (card_Icc_ceil_floor_le (by linarith)).trans_eq (by ring)⟩
  rw [Int.card_Icc, ← Int.cast_natCast]
  push_cast [Int.toNat_eq_max]
  refine le_max_of_le_left ?_
  linarith [Int.lt_floor_add_one (c + √s), Int.ceil_lt_add_one (c - √s)]

/-- `N_q(t)` is the sum over the rows `n = 1, …, ⌊√(t / κ)⌋`, `κ = d / (4 a)`, of the number of
`m` with `q(m, n) ≤ t`: the higher rows are empty, as `q(m, n) ≥ κ n²`. -/
private theorem nonaxialCount_eq_sum_ncard_row (ha : 0 < q.a) {d : ℕ} (hd : 0 < d)
    (hdiscr : q.discrim = -d) (t : ℝ) :
    q.nonaxialCount t = ∑ k ∈ Finset.range ⌊√(t / (d / (4 * q.a)))⌋₊,
      {m : ℤ | (q.eval m ((k : ℤ) + 1) : ℝ) ≤ t}.ncard := by
  have hD : q.discrim < 0 := by
    rw [hdiscr]
    lia
  have ha' : (0 : ℝ) < q.a := by exact_mod_cast ha
  have hκ : (0 : ℝ) < d / (4 * q.a) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hfin := finite_setOf_nonaxial ha hD t
  rw [nonaxialCount_def, Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := fun v : ℤ × ℤ ↦ v.2.toNat - 1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinj : Function.Injective fun m : ℤ ↦ (m, (k : ℤ) + 1) :=
      fun m m' h ↦ (Prod.ext_iff.1 h).1
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext ⟨m, n⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hn, hq⟩, hk⟩
      obtain rfl : n = k + 1 := by omega
      exact ⟨m, hq, rfl, rfl⟩
    · rintro ⟨m', hq, rfl, rfl⟩
      exact ⟨⟨by omega, hq⟩, by omega⟩
  · intro v hv
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    simp only [Finset.coe_range, Set.mem_Iio]
    -- `κ n² ≤ q(m, n) ≤ t`, so `n ≤ √(t / κ)`
    have hle : (d / (4 * q.a) : ℝ) * (v.2 : ℝ) ^ 2 ≤ t := by
      have := cast_eval_eq ha.ne' hdiscr v.1 v.2
      nlinarith [sq_nonneg ((v.1 : ℝ) + q.b * v.2 / (2 * q.a))]
    have hv2 : (v.2 : ℝ) ≤ √(t / (d / (4 * q.a))) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by rw [le_div_iff₀ hκ]; linarith))
    have hcast : ((v.2.toNat : ℕ) : ℝ) = (v.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have := Nat.le_floor (hcast.trans_le hv2)
    omega

/-- Summing the rows: `N_q(t)` is `∑_{n = 1}^{N} 2 √((t - κ n²) / a)`, `κ = d / (4 a)`, up to the
number `N = ⌊√(t / κ)⌋` of rows that can be nonempty. -/
private theorem abs_nonaxialCount_sub_sum_le (ha : 0 < q.a) {d : ℕ} (hd : 0 < d)
    (hdiscr : q.discrim = -d) (t : ℝ) :
    |(q.nonaxialCount t : ℝ) - ∑ k ∈ Finset.range ⌊√(t / (d / (4 * q.a)))⌋₊,
        2 * √((t - d / (4 * q.a) * ((k : ℝ) + 1) ^ 2) / q.a)| ≤
      ⌊√(t / (d / (4 * q.a)))⌋₊ := by
  rw [nonaxialCount_eq_sum_ncard_row ha hd hdiscr t, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (by simp : ∑ _k ∈ Finset.range ⌊√(t / (d / (4 * q.a)))⌋₊, (1 : ℝ) = _))
  have h := ncard_row_bounds ha hdiscr ((k : ℤ) + 1) t
  push_cast at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The lengths `2 √((t - κ y²) / a)` of the rows, `κ = d / (4 a)`, integrate over
`0 ≤ y ≤ √(t / κ)` to the area `π t / √d` of the half-ellipse `a u² + κ y² ≤ t`, `y ≥ 0`. -/
private theorem integral_two_mul_sqrt_eq {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ y in (0 : ℝ)..√(t / (d / (4 * a))), 2 * √((t - d / (4 * a) * y ^ 2) / a) =
      π * t / √d := by
  have hak : √(a * (d / (4 * a))) = √d / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (half_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)))]
    field_simp
    linear_combination 4 * Real.sq_sqrt d.cast_nonneg
  rw [intervalIntegral.integral_const_mul, integral_sqrt_sub_mul_sq_div ha (by positivity) ht, hak]
  field_simp
  ring

/-- **The nonaxial lattice-point count with an explicit error.** For a positive definite integral
form `q` of discriminant `-d < 0` and `t ≥ 0`,
```
|N_q(t) - π t / √d| ≤ 2 (√(a / d) + 1 / √a) √t,
```
where `π t / √d` is the area of the half-ellipse `q ≤ t`, `y > 0`. -/
theorem abs_nonaxialCount_sub_le (ha : 0 < q.a) {d : ℕ} (hd : 0 < d) (hdiscr : q.discrim = -d)
    {t : ℝ} (ht : 0 ≤ t) :
    |(q.nonaxialCount t : ℝ) - π * t / √d| ≤ 2 * (√(q.a / d) + 1 / √q.a) * √t := by
  have ha' : (0 : ℝ) < q.a := by exact_mod_cast ha
  set a : ℝ := (q.a : ℝ)
  set κ : ℝ := d / (4 * a) with hκ_def
  set Y := √(t / κ) with hY_def
  set N := ⌊Y⌋₊
  -- `f y` is the length of the row at height `y`; `|N_q(t) - ∑_{n ≤ N} f n| ≤ N ≤ Y`
  set f : ℝ → ℝ := fun y ↦ 2 * √((t - κ * y ^ 2) / a) with hf_def
  have hrows : |(q.nonaxialCount t : ℝ) - ∑ k ∈ Finset.range N, f (k + 1)| ≤ N :=
    abs_nonaxialCount_sub_sum_le ha hd hdiscr t
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (Real.sqrt_nonneg _)
  have hYN : Y - N ≤ 1 := by linarith [Nat.lt_floor_add_one Y]
  -- the sum and the integral: `|∑_{n ≤ N} f n - ∫₀^Y f| ≤ f 0`
  have hf_anti : AntitoneOn f (Ici 0) := fun x hx y _ hxy ↦ by
    simp only [hf_def]
    gcongr
  have hf_int (x y : ℝ) : IntervalIntegrable f volume x y :=
    (by fun_prop : Continuous f).intervalIntegrable x y
  have hsum := (hf_anti.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 le_rfl) :
    Icc (0 : ℝ) (0 + N) ⊆ Ici 0)).abs_sum_range_sub_integral_le
  have htail : ∫ y in (N : ℝ)..Y, f y ≤ f N := by
    have h := intervalIntegral.integral_mono_on hNY (hf_int N Y) intervalIntegrable_const
      fun y hy ↦ hf_anti (Nat.cast_nonneg N) ((Nat.cast_nonneg N).trans hy.1) hy.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    nlinarith [show 0 ≤ f N by positivity]
  have htail0 : 0 ≤ ∫ y in (N : ℝ)..Y, f y :=
    intervalIntegral.integral_nonneg hNY fun y _ ↦ by positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 N) (hf_int N Y)
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at hsum
  have harea : ∫ y in (0 : ℝ)..Y, f y = π * t / √d := integral_two_mul_sqrt_eq ha' hd ht
  -- the error terms `Y = 2 √(a / d) √t` and `f 0 = 2 √t / √a`
  have hY : Y = 2 * √(a / d) * √t := by
    rw [hY_def, show t / κ = a / d * t * 2 ^ 2 by rw [hκ_def]; field_simp; ring,
      Real.sqrt_mul (by positivity) (2 ^ 2), Real.sqrt_mul (by positivity) t,
      Real.sqrt_sq zero_le_two]
    ring
  have hf0 : f 0 = 2 * (1 / √a) * √t := by
    simp only [hf_def]
    rw [show (t - κ * 0 ^ 2) / a = t / a by ring, Real.sqrt_div' t ha'.le]
    ring
  have hfN : 0 ≤ f N := by positivity
  rw [show 2 * (√(a / d) + 1 / √a) * √t = Y + f 0 by rw [hY, hf0]; ring, ← harea, ← hsplit]
  rw [abs_le] at hrows hsum ⊢
  constructor <;> linarith

open Asymptotics Filter in
/-- **The nonaxial asymptotic.** For a positive definite integral form `q` of discriminant
`-d < 0`, `N_q(t) ∼ π t / √d` as `t → ∞`: the count is asymptotic to the area of the
half-ellipse `q ≤ t`, `y > 0`. -/
theorem isEquivalent_nonaxialCount (ha : 0 < q.a) {d : ℕ} (hd : 0 < d)
    (hdiscr : q.discrim = -d) :
    (fun t ↦ (q.nonaxialCount t : ℝ)) ~[atTop] fun t ↦ π * t / √d := by
  have hO : (fun t ↦ (q.nonaxialCount t : ℝ) - π * t / √d) =O[atTop] fun t ↦ √t :=
    IsBigO.of_bound (2 * (√(q.a / d) + 1 / √q.a)) <|
      (eventually_ge_atTop 0).mono fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
        exact abs_nonaxialCount_sub_le ha hd hdiscr ht
  have ho : (fun t : ℝ ↦ √t) =o[atTop] fun t ↦ t := by
    rw [isLittleO_iff_tendsto' ((eventually_gt_atTop 0).mono
      fun t ht h ↦ absurd h ht.ne')]
    simp only [Real.sqrt_div_self']
    exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hd' : π / √d ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have ho' : (fun t : ℝ ↦ √t) =o[atTop] fun t ↦ π * t / √d :=
    (ho.const_mul_right hd').congr_right fun t ↦ by ring
  exact IsLittleO.isEquivalent (hO.trans_isLittleO ho')

end BinaryQuadraticForm

end TauCeti
