/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.SpecialFunctions.Integrals.OneSubSqMulSqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.ParabolaMidpointSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# The integrated nonaxial lattice-point count of a reduced form

For an integral binary quadratic form `q = a x² + b x y + c y²` and a real `t`, the nonaxial count
`N_q(t)` is the number of lattice points `(m, n)` with `n ≥ 1` and `q(m, n) ≤ t`. For a reduced
form of discriminant `-d < 0` every such value is at least `c ≥ √d / 2`, and `N_q(t)` grows like
`π t / √d`, the area of the half-ellipse `q ≤ t, y > 0`. Oesterlé's integrated lattice-point
estimate compares the two after one integration:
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
    have hc0 : (0 : ℝ) ≤ q.c := by exact_mod_cast ha.le.trans hq.2.1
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
  have hdR : (d : ℝ) = 4 * q.a * q.c - q.b ^ 2 := by
    have h : (q.b ^ 2 - 4 * q.a * q.c : ℝ) = -d := by
      exact_mod_cast (show q.b ^ 2 - 4 * q.a * q.c = -(d : ℤ) by rw [← hdiscr, discrim_def]; rfl)
    linarith
  set a : ℝ := (q.a : ℝ)
  set κ : ℝ := d / (4 * a) with hκ_def
  have hκ : 0 < κ := by positivity
  rcases P.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp only [Finset.sum_empty]
    positivity
  -- the coordinates `(u, n)` in which `q(m, n) = a u² + κ n²`
  set x : ℤ × ℤ → ℝ := fun v ↦ v.1 + q.b * v.2 / (2 * a) with hx_def
  have heval : ∀ v : ℤ × ℤ, (q.eval v.1 v.2 : ℝ) = a * x v ^ 2 + κ * (v.2 : ℝ) ^ 2 := fun v ↦ by
    simp only [hx_def, hκ_def, eval_def, Int.cast_add, Int.cast_mul, Int.cast_pow, hdR]
    field_simp
    ring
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
    rw [show a * κ = d / 4 by rw [hκ_def]; field_simp, Real.sqrt_div' _ (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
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
    pos_of_nonneg_of_discrim_lt_zero ((abs_nonneg q.b).trans hq.1) (by rwa [← discrim_def])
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

end BinaryQuadraticForm

end TauCeti
