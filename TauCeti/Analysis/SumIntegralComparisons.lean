/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Darboux sums and decreasing integrable functions

A decreasing integrable function on a half-line is nonnegative
(`AntitoneOn.nonneg_of_integrableOn_Ioi`, and `Antitone.nonneg_of_integrableOn_Ioi_toNNReal` for a
function on `ℝ≥0`). The upper and lower uniform-mesh Darboux sums of a
decreasing function on the positive half-line converge exactly when it is integrable
(`AntitoneOn.summable_mul_natCast_iff`), and then they bracket its integral. Their difference is
exactly the mesh
size times the value at zero. Consequently both sums converge to the integral as the mesh
tends to zero through positive values, even on the unbounded interval and without continuity.
These estimates allow step-function approximations in convolution limit theorems.
On any nondecreasing grid, `AntitoneOn.sum_mul_sub_le_integral` and
`AntitoneOn.integral_le_sum_mul_sub` bracket the integral of a decreasing function
between the right and left endpoint sums.
Finite uniform-mesh sums also bracket the integral on `[0, δ * N]`, including zero mesh,
and their gap vanishes under refinement of a fixed interval. For a decreasing or increasing
function on `[x₀, x₀ + a]` with `a` a natural number, the sum of its values at the right
endpoints of the unit cells differs from its integral by at most `|f x₀ - f (x₀ + a)|`.
`AntitoneOn.sum_Ioc_le_integral` bounds the right-endpoint sum over `a < n ≤ b`
by the integral over `[a, b]` for a decreasing function and natural endpoints.
A decreasing integrable function on a half-line vanishes at infinity.
For an `ℝ≥0∞`-valued function decreasing on `(0, ∞)`, with no measurability or integrability
hypothesis, every uniform-mesh right-endpoint sum is at most the Lebesgue integral over `(0, ∞)`
(`AntitoneOn.tsum_ofReal_mul_le_setLIntegral_Ioi`).

For `f` nonnegative and decreasing on `[a, ∞)`, with `a` a natural number, the differences
`∑_{a < n ≤ N} f n - ∫_a^N f` decrease (`AntitoneOn.antitoneOn_sum_Ioc_sub_integral`), while
subtracting `∫_N^{N+1} f` from them gives an increasing sequence
(`AntitoneOn.monotoneOn_sum_Ioc_sub_integral_sub_integral`). They converge to a constant `C`,
the constant of the Maclaurin–Cauchy integral test
(`AntitoneOn.exists_tendsto_sum_Ioc_sub_integral`); for every real `x ≥ a`,
`∑_{a < n ≤ x} f n - ∫_a^x f` lies within `f x` of `C`
(`AntitoneOn.abs_sum_Ioc_natFloor_sub_integral_sub_le`). Decreasing functions on `[c, ∞)` are
interval integrable between any two points of `[c, ∞)` (`AntitoneOn.intervalIntegrable_of_le`).
Euler's constant `γ` and the first Stieltjes constant arise in this way from `f x = 1 / x` and
`f x = log x / x`, once the terms with `n ≤ a` and the integral over `[1, a]` are added back.

For `s > 1/2`, the integer samples of `((t + a)² + b²)^(-s)` are summable
(`TauCeti.summable_int_add_sq_add_sq_rpow_neg`), and for `b > 0` their sum differs from the
integral over the real line by at most `2 b^(-2s)`.

The proofs use Mathlib's integral test (`AntitoneOn.summable_of_integrableOn_Ioi_zero`,
`AntitoneOn.tsum_add_one_le_integral`, and `AntitoneOn.integral_le_tsum`) after dilation,
and the finite comparisons `AntitoneOn.sum_le_integral`, `AntitoneOn.integral_le_sum`,
`AntitoneOn.sum_le_integral_Ico` and `AntitoneOn.integral_le_sum_Ico`.
The `ℝ≥0∞`-valued comparison extends `sum_le_lintegral_Ioc_of_antitoneOn` in
`CKMA/Analysis/Inequalities/Basic.lean` of B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), from unit mesh and finite sums.
The half-line approximation is used in Feller, *An Introduction to Probability Theory and
Its Applications*, vol. II, second edition, Chapter XI, in the key renewal theorem.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace AntitoneOn

variable {f : ℝ → ℝ}

/-- A decreasing function on `[a, ∞)` that is integrable on `(a, ∞)` is nonnegative. -/
theorem nonneg_of_integrableOn_Ioi {a x : ℝ} (hf : AntitoneOn f (Ici a))
    (hi : IntegrableOn f (Ioi a)) (hx : a ≤ x) : 0 ≤ f x := by
  by_contra! h
  obtain ⟨y, hy, hlt⟩ := (memLp_one_iff_integrable.2
    (hi.mono_set (Ioi_subset_Ioi hx))).exists_mem_norm_lt_of_measure_eq_top one_ne_zero
      ENNReal.one_ne_top (s := Ioi x) (by simp) (neg_pos.2 h)
  rw [Real.norm_eq_abs] at hlt
  linarith [hf hx (hx.trans (le_of_lt hy)) (le_of_lt hy), neg_abs_le (f y)]

/-- A decreasing function on `ℝ≥0` that is integrable on `(0, ∞)` is nonnegative. -/
theorem _root_.Antitone.nonneg_of_integrableOn_Ioi_toNNReal {h : ℝ≥0 → ℝ} (hh : Antitone h)
    (hi : IntegrableOn (fun x : ℝ => h x.toNNReal) (Ioi 0)) (x : ℝ≥0) : 0 ≤ h x := by
  have hf : AntitoneOn (fun x : ℝ => h x.toNNReal) (Ici 0) :=
    fun _ _ _ _ hab => hh (Real.toNNReal_mono hab)
  simpa using hf.nonneg_of_integrableOn_Ioi hi x.coe_nonneg

/-- **Integral test with a mesh.** The samples of a decreasing function on `[0, ∞)` at the
multiples of a positive `δ`, including the value at zero, are summable exactly when the function
is integrable on the half-line. -/
theorem summable_mul_natCast_iff (hf : AntitoneOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => f (δ * n)) ↔ IntegrableOn f (Ioi 0) := by
  have hanti : AntitoneOn (fun x => f (δ * x)) (Ici 0) :=
    fun x hx y hy hxy => hf (mul_nonneg hδ.le hx) (mul_nonneg hδ.le hy)
      (mul_le_mul_of_nonneg_left hxy hδ.le)
  have hscale : IntegrableOn (fun x => f (δ * x)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
    simpa using integrableOn_Ioi_comp_mul_left_iff f 0 hδ
  rw [← hscale]
  refine ⟨fun hs => hanti.integrableOn_Ioi_zero_of_summable hs fun x hx => ?_, fun hi =>
    hanti.summable_of_integrableOn_Ioi_zero hi fun x hx =>
      hanti.nonneg_of_integrableOn_Ioi hi (le_of_lt hx)⟩
  -- The samples tend to zero, and they are eventually at most `f (δ * x)`.
  refine le_of_tendsto hs.tendsto_atTop_zero ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  exact hanti (le_of_lt hx) (Nat.cast_nonneg n) (Nat.ceil_le.1 hn)

/-- For a decreasing function that is not integrable on the half-line, the integral and the
uniform-mesh sums are all zero by convention. -/
private theorem integral_and_tsum_eq_zero_of_not_integrableOn (hf : AntitoneOn f (Ici 0))
    (hi : ¬ IntegrableOn f (Ioi 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in Ioi 0, f x = 0 ∧ ∑' n : ℕ, f (δ * n) = 0 ∧ ∑' n : ℕ, f (δ * (n + 1)) = 0 := by
  have hs := mt (hf.summable_mul_natCast_iff hδ).1 hi
  refine ⟨integral_undef hi, tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable ?_⟩
  simpa using mt (summable_nat_add_iff (f := fun n : ℕ => f (δ * n)) 1).1 hs

/-- Lower and upper uniform-mesh Darboux sums bracket the half-line integral. No continuity
is needed, and either sum may include values at discontinuities. If the function is not
integrable, the integral and both sums are zero by convention. -/
theorem mul_tsum_le_integral_le_mul_tsum (hf : AntitoneOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ) :
    δ * (∑' n : ℕ, f (δ * (n + 1))) ≤ ∫ x in Ioi 0, f x ∧
      (∫ x in Ioi 0, f x) ≤ δ * (∑' n : ℕ, f (δ * n)) := by
  by_cases hi : IntegrableOn f (Ioi 0)
  swap
  · obtain ⟨h₁, h₂, h₃⟩ := integral_and_tsum_eq_zero_of_not_integrableOn hf hi hδ
    simp [h₁, h₂, h₃]
  have hanti : AntitoneOn (fun x => f (δ * x)) (Ici 0) :=
    fun x hx y hy hxy => hf (mul_nonneg hδ.le hx) (mul_nonneg hδ.le hy)
      (mul_le_mul_of_nonneg_left hxy hδ.le)
  have hint : IntegrableOn (fun x => f (δ * x)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff f 0 hδ).2 (by simpa using hi)
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f (δ * x) :=
    fun x hx => hf.nonneg_of_integrableOn_Ioi hi (mul_pos hδ hx).le
  have hscale : δ * (∫ x in Ioi 0, f (δ * x)) = ∫ x in Ioi 0, f x := by
    simpa using integral_comp_mul_left_Ioi' f 0 hδ
  constructor
  · have h := mul_le_mul_of_nonneg_left (hanti.tsum_add_one_le_integral hint hnonneg) hδ.le
    simpa only [Nat.cast_add, Nat.cast_one, hscale] using h
  · have h := mul_le_mul_of_nonneg_left
      (hanti.integral_le_tsum ((hf.summable_mul_natCast_iff hδ).2 hi) hnonneg) hδ.le
    rwa [hscale] at h

/-- The error in the upper half-line Darboux sum is at most the mesh times the value at zero.
In particular this controls the infinite tail as well as the bounded part of the integral. -/
theorem abs_mul_tsum_sub_integral_le (hf : AntitoneOn f (Ici 0))
    (hi : IntegrableOn f (Ioi 0)) {δ : ℝ} (hδ : 0 < δ) :
    |δ * (∑' n : ℕ, f (δ * n)) - ∫ x in Ioi 0, f x| ≤ δ * f 0 := by
  obtain ⟨hl, hu⟩ := hf.mul_tsum_le_integral_le_mul_tsum hδ
  have hsum := ((hf.summable_mul_natCast_iff hδ).2 hi).tsum_eq_zero_add
  simp only [Nat.cast_zero, mul_zero, Nat.cast_add, Nat.cast_one] at hsum
  rw [abs_of_nonneg (sub_nonneg.mpr hu), hsum, mul_add]
  linarith

/-- Upper uniform-mesh Darboux sums of a decreasing function converge to its integral as the
mesh tends to zero from above. If the function is not integrable, all of them are zero by
convention. -/
theorem tendsto_mul_tsum_integral (hf : AntitoneOn f (Ici 0)) :
    Tendsto (fun δ : ℝ => δ * ∑' n : ℕ, f (δ * n)) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 0, f x)) := by
  by_cases hi : IntegrableOn f (Ioi 0)
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨h₁, h₂, -⟩ := integral_and_tsum_eq_zero_of_not_integrableOn hf hi hδ
    simp [h₁, h₂]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun δ : ℝ => δ * f 0)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simpa only [Real.norm_eq_abs] using hf.abs_mul_tsum_sub_integral_le hi hδ
  · have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul_const (f 0)

/-- Lower uniform-mesh Darboux sums have the same integral limit. This remains valid for
functions with jumps, including a jump at zero, and by convention for functions that are not
integrable. -/
theorem tendsto_mul_tsum_add_one_integral (hf : AntitoneOn f (Ici 0)) :
    Tendsto (fun δ : ℝ => δ * ∑' n : ℕ, f (δ * (n + 1))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 0, f x)) := by
  by_cases hi : IntegrableOn f (Ioi 0)
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨h₁, -, h₂⟩ := integral_and_tsum_eq_zero_of_not_integrableOn hf hi hδ
    simp [h₁, h₂]
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := hf.tendsto_mul_tsum_integral.sub (hid.mul_const (f 0))
  simp only [zero_mul, sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hsum := ((hf.summable_mul_natCast_iff hδ).2 hi).tsum_eq_zero_add
  simp only [Nat.cast_zero, mul_zero, Nat.cast_add, Nat.cast_one] at hsum
  rw [hsum, mul_add, add_sub_cancel_left]

/-- Finite uniform-mesh Darboux sums bracket the integral of a decreasing function.
The endpoints of the interval are zero and the mesh times the number of cells. -/
theorem mul_sum_le_integral_le_mul_sum {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ) (hf : AntitoneOn f (Icc 0 (δ * N))) :
    δ * (∑ k ∈ Finset.range N, f (δ * (k + 1))) ≤ ∫ x in 0..δ * N, f x ∧
      (∫ x in 0..δ * N, f x) ≤ δ * (∑ k ∈ Finset.range N, f (δ * k)) := by
  have hg : AntitoneOn (fun x => f (δ * x)) (Icc 0 (N : ℝ)) := by
    intro x hx y hy hxy
    exact hf ⟨mul_nonneg hδ hx.1, mul_le_mul_of_nonneg_left hx.2 hδ⟩
      ⟨mul_nonneg hδ hy.1, mul_le_mul_of_nonneg_left hy.2 hδ⟩
      (mul_le_mul_of_nonneg_left hxy hδ)
  have heq : δ * (∫ x in (0 : ℝ)..N, f (δ * x)) = ∫ x in 0..δ * N, f x := by
    simpa only [smul_eq_mul, mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := N) f δ
  have hg' : AntitoneOn (fun x => f (δ * x)) (Icc 0 (0 + (N : ℝ))) := by
    simpa only [zero_add] using hg
  constructor
  · have hl := mul_le_mul_of_nonneg_left (hg'.sum_le_integral (x₀ := 0) (a := N)) hδ
    simpa only [zero_add, Nat.cast_add, Nat.cast_one, heq] using hl
  · have hu := mul_le_mul_of_nonneg_left (hg'.integral_le_sum (x₀ := 0) (a := N)) hδ
    simpa only [zero_add, heq] using hu

/-- Uniform-mesh sums bracket a nonnegative multiple of the integral on `[0, A]`, and
their gap tends to zero as the mesh is refined. The function can have either sign. -/
theorem uniform_mesh_darboux_bounds {A : ℝ} (hf : AntitoneOn f (Icc 0 A))
    (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r) :
    let δ (n : ℕ) : ℝ := A / (n + 1)
    let p (n k : ℕ) : ℝ := δ n * k
    let L (n : ℕ) : ℝ := r * δ n * ∑ k ∈ Finset.range (n + 1), f (p n (k + 1))
    let U (n : ℕ) : ℝ := r * δ n * ∑ k ∈ Finset.range (n + 1), f (p n k)
    (∀ n, L n ≤ r * ∫ x in (0 : ℝ)..A, f x ∧
      r * (∫ x in (0 : ℝ)..A, f x) ≤ U n) ∧
      Tendsto (fun n => U n - L n) atTop (𝓝 0) := by
  intro δ p L U
  have hp0 (n : ℕ) : p n 0 = 0 := by simp [p]
  have hpN (n : ℕ) : p n (n + 1) = A := by
    dsimp [p, δ]
    simp only [Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ A (by positivity)
  constructor
  · intro n
    have hend : δ n * ↑(n + 1) = A := hpN n
    have hf' : AntitoneOn f (Icc 0 (δ n * ↑(n + 1))) := by rwa [hend]
    have hb : δ n * (∑ k ∈ Finset.range (n + 1), f (δ n * (k + 1))) ≤
        ∫ x in (0 : ℝ)..A, f x ∧
        (∫ x in (0 : ℝ)..A, f x) ≤ δ n * ∑ k ∈ Finset.range (n + 1), f (δ n * k) := by
      simpa only [hend] using hf'.mul_sum_le_integral_le_mul_sum (δ := δ n)
        (div_nonneg hA (by positivity) : 0 ≤ δ n) (n + 1)
    exact ⟨by simpa only [L, p, Nat.cast_add, Nat.cast_one, mul_assoc] using
      mul_le_mul_of_nonneg_left hb.1 hr,
      by simpa only [U, p, mul_assoc] using mul_le_mul_of_nonneg_left hb.2 hr⟩
  · have hgap (n : ℕ) : U n - L n = r * δ n * (f 0 - f A) := by
      have hs := Finset.sum_range_sub' (fun k => f (p n k)) (n + 1)
      simp only [hp0, hpN] at hs
      dsimp [U, L]
      rw [← mul_sub, ← Finset.sum_sub_distrib, hs]
    have hdlim : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ] using (tendsto_const_nhds (x := A)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [hgap, mul_zero, zero_mul] using (hdlim.const_mul r).mul_const (f 0 - f A)

/-- A decreasing function on `[a, ∞)` that is integrable on `(a, ∞)` vanishes at infinity, without
any continuity assumption. -/
theorem tendsto_zero_of_integrableOn_Ioi {a : ℝ} (hf : AntitoneOn f (Ici a))
    (hi : IntegrableOn f (Ioi a)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop a] with x hx
    exact hc.trans_le (hf.nonneg_of_integrableOn_Ioi hi hx)
  · obtain ⟨y, hy, hlt⟩ := (memLp_one_iff_integrable.2 hi).exists_mem_norm_lt_of_measure_eq_top
      one_ne_zero ENNReal.one_ne_top (s := Ioi a) (by simp) hb
    filter_upwards [eventually_ge_atTop y] with x hx
    exact (hf (le_of_lt hy) ((le_of_lt hy).trans hx) hx).trans_lt
      ((Real.le_norm_self _).trans_lt hlt)

/-- The sum of a decreasing function at the right endpoints of the unit cells of
`[x₀, x₀ + a]` differs from its integral by at most `f x₀ - f (x₀ + a)`. -/
theorem abs_sum_range_sub_integral_le {x₀ : ℝ} {a : ℕ} (hf : AntitoneOn f (Icc x₀ (x₀ + a))) :
    |∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) - ∫ x in x₀..x₀ + a, f x| ≤
      f x₀ - f (x₀ + a) := by
  have htel := Finset.sum_range_sub' (fun i : ℕ => f (x₀ + i)) a
  rw [Finset.sum_sub_distrib, Nat.cast_zero, add_zero] at htel
  rw [abs_le]
  constructor <;> linarith [hf.integral_le_sum, hf.sum_le_integral]

/-- For a decreasing function on `[a, b]` with natural endpoints `a ≤ b`, its sum at
the right endpoints of the unit intervals is at most its integral. -/
theorem sum_Ioc_le_integral {a b : ℕ} (hf : AntitoneOn f (Icc (a : ℝ) (b : ℝ)))
    (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc a b, f n) ≤ ∫ t in (a : ℝ)..(b : ℝ), f t := by
  have h := hf.sum_le_integral_Ico hab
  rwa [Finset.sum_Ico_add' (fun n : ℕ => f n) a b 1, Finset.Ico_add_one_add_one_eq_Ioc] at h

/-! ### Nonuniform grids -/

private theorem integral_mem_Icc_endpoint_sums {x : ℕ → ℝ} {n : ℕ}
    (hf : AntitoneOn f (Icc (x 0) (x n))) (hmono : ∀ k < n, x k ≤ x (k + 1)) :
    (∫ t in x 0..x n, f t) ∈ Icc
      (∑ k ∈ Finset.range n, f (x (k + 1)) * (x (k + 1) - x k))
      (∑ k ∈ Finset.range n, f (x k) * (x (k + 1) - x k)) := by
  have hm : MonotoneOn x (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic fun k _ _ hk ↦ hmono k hk
  have hcell (k : ℕ) (hk : k < n) : AntitoneOn f (Icc (x k) (x (k + 1))) :=
    hf.mono (Icc_subset_Icc (hm (Nat.zero_le n) hk.le (Nat.zero_le k)) (hm hk self_mem_Iic hk))
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (x k) (x (k + 1)) :=
    (show AntitoneOn f (uIcc (x k) (x (k + 1))) by
      rw [uIcc_of_le (hmono k hk)]
      exact hcell k hk).intervalIntegrable
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) hint]
  constructor <;> refine Finset.sum_le_sum fun k hk ↦ ?_ <;> replace hk := Finset.mem_range.1 hk
  · calc f (x (k + 1)) * (x (k + 1) - x k)
        = ∫ _ in x k..x (k + 1), f (x (k + 1)) := by simp [mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on (hmono k hk) (by simp) (hint k hk) fun t ht ↦
        hcell k hk ht (right_mem_Icc.2 (hmono k hk)) ht.2
  · calc (∫ t in x k..x (k + 1), f t)
        ≤ ∫ _ in x k..x (k + 1), f (x k) :=
          intervalIntegral.integral_mono_on (hmono k hk) (hint k hk) (by simp) fun t ht ↦
            hcell k hk (left_mem_Icc.2 (hmono k hk)) ht ht.1
      _ = _ := by simp [mul_comm]

/-- The right endpoint sum on a nondecreasing grid bounds the integral from below
when the function decreases between the first and last nodes. -/
theorem sum_mul_sub_le_integral {x : ℕ → ℝ} {n : ℕ} (hf : AntitoneOn f (Icc (x 0) (x n)))
    (hmono : ∀ k < n, x k ≤ x (k + 1)) :
    ∑ k ∈ Finset.range n, f (x (k + 1)) * (x (k + 1) - x k) ≤
      ∫ t in x 0..x n, f t :=
  (hf.integral_mem_Icc_endpoint_sums hmono).1

/-- The left endpoint sum on a nondecreasing grid bounds the integral from above
when the function decreases between the first and last nodes. -/
theorem integral_le_sum_mul_sub {x : ℕ → ℝ} {n : ℕ} (hf : AntitoneOn f (Icc (x 0) (x n)))
    (hmono : ∀ k < n, x k ≤ x (k + 1)) :
    (∫ t in x 0..x n, f t) ≤
      ∑ k ∈ Finset.range n, f (x k) * (x (k + 1) - x k) :=
  (hf.integral_mem_Icc_endpoint_sums hmono).2

/-! ### The integral-test constant -/

section IntegralTestConstant

variable {a : ℕ}

/-- A function decreasing on `[c, ∞)` is interval integrable between any two points of
`[c, ∞)`. -/
theorem intervalIntegrable_of_le {c u v : ℝ} (hf : AntitoneOn f (Ici c)) (hu : c ≤ u)
    (hv : c ≤ v) : IntervalIntegrable f volume u v :=
  (hf.mono fun _ (ht : _ ∈ uIcc u v) => (le_inf hu hv).trans ht.1).intervalIntegrable

/-- For `f` decreasing on `[a, ∞)`, the differences `∑_{a < n ≤ N} f n - ∫_a^N f` decrease
for natural `N ≥ a`. -/
theorem antitoneOn_sum_Ioc_sub_integral (hf : AntitoneOn f (Ici (a : ℝ))) :
    AntitoneOn (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t) (Ici a) := by
  intro N (hN : a ≤ N) M (hM : a ≤ M) hNM
  have hN' : (a : ℝ) ≤ N := Nat.cast_le.2 hN
  have hM' : (a : ℝ) ≤ M := Nat.cast_le.2 hM
  have hanti : AntitoneOn f (Icc (N : ℝ) (M : ℝ)) := hf.mono fun _ ht => hN'.trans ht.1
  have hsum := hanti.sum_Ioc_le_integral hNM
  simp only
  rw [← Finset.sum_Ioc_consecutive _ hN hNM, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le le_rfl hN') (hf.intervalIntegrable_of_le hN' hM')]
  linarith

/-- For `f` decreasing on `[a, ∞)`, the differences `∑_{a < n ≤ N} f n - ∫_a^N f - ∫_N^{N+1} f`
increase for natural `N ≥ a`: between `a ≤ N ≤ M`, the differences
`∑_{a < n ≤ N} f n - ∫_a^N f` decrease by at most `∫_N^{N+1} f - ∫_M^{M+1} f`. -/
theorem monotoneOn_sum_Ioc_sub_integral_sub_integral (hf : AntitoneOn f (Ici (a : ℝ))) :
    MonotoneOn (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - (∫ t in (a : ℝ)..N, f t) -
      ∫ t in (N : ℝ)..N + 1, f t) (Ici a) := by
  intro N (hN : a ≤ N) M (hM : a ≤ M) hNM
  have hN' : (a : ℝ) ≤ N := Nat.cast_le.2 hN
  have hM' : (a : ℝ) ≤ M := Nat.cast_le.2 hM
  -- the right-endpoint sum over `(N, M]` lies above `∫_{N+1}^{M+1} f`
  have hint : ∫ t in (N : ℝ) + 1..(M : ℝ) + 1, f t ≤ ∑ n ∈ Finset.Ioc N M, f n := by
    have h := (hf.mono fun t (ht : t ∈ Icc ((N + 1 : ℕ) : ℝ) (M + 1 : ℕ)) =>
      (Nat.cast_le.2 (hN.trans N.le_succ)).trans ht.1).integral_le_sum_Ico
      (Nat.add_le_add_right hNM 1)
    rw [Finset.Ico_add_one_add_one_eq_Ioc] at h
    exact_mod_cast h
  simp only
  rw [← Finset.sum_Ioc_consecutive _ hN hNM, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le le_rfl hN') (hf.intervalIntegrable_of_le hN' hM')]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le (v := (N : ℝ) + 1) hN' (by linarith))
    (hf.intervalIntegrable_of_le (v := (M : ℝ) + 1) (by linarith) (by linarith))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le hN' hM')
    (hf.intervalIntegrable_of_le (v := (M : ℝ) + 1) hM' (by linarith))
  linarith

/-- **The integral-test constant.** For `f` nonnegative and decreasing on `[a, ∞)`, with `a` a
natural number, the differences `∑_{a < n ≤ N} f n - ∫_a^N f` converge as `N → ∞`. -/
theorem exists_tendsto_sum_Ioc_sub_integral (hf : AntitoneOn f (Ici (a : ℝ)))
    (nonneg : ∀ x ∈ Ici (a : ℝ), 0 ≤ f x) :
    ∃ C, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t) atTop
      (𝓝 C) := by
  set e := fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t
  have hanti : Antitone fun k : ℕ => e (k + a) := antitone_nat_of_succ_le fun k =>
    hf.antitoneOn_sum_Ioc_sub_integral (Nat.le_add_left a k) (Nat.le_add_left a (k + 1))
      (by omega)
  have hbdd : BddBelow (range fun k : ℕ => e (k + a)) := by
    refine ⟨e a - ∫ t in (a : ℝ)..a + 1, f t, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h := hf.monotoneOn_sum_Ioc_sub_integral_sub_integral (le_refl a) (Nat.le_add_left a k)
      (Nat.le_add_left a k)
    have hk : (a : ℝ) ≤ (k + a : ℕ) := Nat.cast_le.2 (Nat.le_add_left a k)
    have h0 : 0 ≤ ∫ t in ((k + a : ℕ) : ℝ)..(k + a : ℕ) + 1, f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht => nonneg t (hk.trans ht.1)
    simp only [e] at h ⊢
    linarith
  exact ⟨_, (tendsto_add_atTop_iff_nat a).1 (tendsto_atTop_ciInf hanti hbdd)⟩

/-- For `f` decreasing on `[a, ∞)`, the differences `∑_{a < n ≤ N} f n - ∫_a^N f` decrease from
`N = a` on, so they all lie above their limit. -/
theorem le_sum_Ioc_sub_integral (hf : AntitoneOn f (Ici (a : ℝ))) {C : ℝ}
    (hC : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t) atTop (𝓝 C))
    {N : ℕ} (hN : a ≤ N) : C ≤ ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t :=
  le_of_tendsto hC <| eventually_atTop.2 ⟨N, fun _ hM =>
    hf.antitoneOn_sum_Ioc_sub_integral hN (hN.trans hM) hM⟩

/-- For `f` nonnegative and decreasing on `[a, ∞)`, each difference
`∑_{a < n ≤ N} f n - ∫_a^N f` with `N ≥ a` exceeds the limit `C` by at most `∫_N^{N+1} f`. -/
theorem sum_Ioc_sub_integral_le_add_integral (hf : AntitoneOn f (Ici (a : ℝ)))
    (nonneg : ∀ x ∈ Ici (a : ℝ), 0 ≤ f x) {C : ℝ}
    (hC : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t) atTop (𝓝 C))
    {N : ℕ} (hN : a ≤ N) :
    ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t ≤ C + ∫ t in (N : ℝ)..N + 1, f t := by
  rw [← sub_le_iff_le_add]
  refine ge_of_tendsto hC <| eventually_atTop.2 ⟨N, fun M hM => ?_⟩
  have h := hf.monotoneOn_sum_Ioc_sub_integral_sub_integral hN (hN.trans hM) hM
  have hM' : (a : ℝ) ≤ M := Nat.cast_le.2 (hN.trans hM)
  have h0 : 0 ≤ ∫ t in (M : ℝ)..M + 1, f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => nonneg t (hM'.trans ht.1)
  linarith

/-- **Sum–integral comparison with the integral-test constant.** Let `f` be nonnegative and
decreasing on `[a, ∞)`, with `a` a natural number, and let `C` be the limit of
`∑_{a < n ≤ N} f n - ∫_a^N f`. Then for every real `x ≥ a`,
`∑_{a < n ≤ x} f n = ∫_a^x f + C + O*(f x)`. -/
theorem abs_sum_Ioc_natFloor_sub_integral_sub_le (hf : AntitoneOn f (Ici (a : ℝ)))
    (nonneg : ∀ x ∈ Ici (a : ℝ), 0 ≤ f x) {C : ℝ}
    (hC : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ioc a N, f n - ∫ t in (a : ℝ)..N, f t) atTop (𝓝 C))
    {x : ℝ} (hx : a ≤ x) :
    |∑ n ∈ Finset.Ioc a ⌊x⌋₊, f n - (∫ t in (a : ℝ)..x, f t) - C| ≤ f x := by
  set N := ⌊x⌋₊
  have hN : a ≤ N := Nat.le_floor hx
  have hN' : (a : ℝ) ≤ N := Nat.cast_le.2 hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (a.cast_nonneg.trans hx)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le le_rfl hN') (hf.intervalIntegrable_of_le hN' hx)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le hN' hx)
    (hf.intervalIntegrable_of_le (v := (N : ℝ) + 1) hx (by linarith))
  have hup := hf.sum_Ioc_sub_integral_le_add_integral nonneg hC hN
  have hlow := hf.le_sum_Ioc_sub_integral hC (hN.trans N.le_succ)
  rw [Finset.sum_Ioc_succ_top hN] at hlow
  push_cast at hlow
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_of_le le_rfl hN')
    (hf.intervalIntegrable_of_le (v := (N : ℝ) + 1) hN' (by linarith))
  have hI₀ : 0 ≤ ∫ t in x..N + 1, f t :=
    intervalIntegral.integral_nonneg hxN.le fun t ht => nonneg t (hx.trans ht.1)
  have hI₁ : ∫ t in x..N + 1, f t ≤ f x :=
    calc ∫ t in x..N + 1, f t ≤ ∫ _ in x..N + 1, f x :=
          intervalIntegral.integral_mono_on hxN.le (hf.intervalIntegrable_of_le hx (by linarith))
            intervalIntegrable_const fun t ht => hf hx (hx.trans ht.1) ht.1
      _ = (N + 1 - x) * f x := by simp
      _ ≤ f x := by nlinarith [nonneg x hx]
  have hfN : f (N + 1) ≤ f x := hf hx (by simp only [mem_Ici]; linarith) hxN.le
  rw [abs_le]
  constructor <;> linarith

end IntegralTestConstant

open scoped ENNReal in
/-- A right-endpoint sum with mesh `h` of an `ℝ≥0∞`-valued function that is decreasing on
`(0, ∞)` is at most its integral over `(0, ∞)`:
`∑' n, h * ψ (h * (n + 1)) ≤ ∫⁻ x in Ioi 0, ψ x`. No measurability is needed, both sides may be
infinite, and for `h ≤ 0` the left-hand side is `0`. -/
theorem tsum_ofReal_mul_le_setLIntegral_Ioi {ψ : ℝ → ℝ≥0∞} (hψ : AntitoneOn ψ (Ioi 0)) (h : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal h * ψ (h * ((n : ℝ) + 1)) ≤ ∫⁻ x in Ioi 0, ψ x := by
  rcases le_or_gt h 0 with hh | hh
  · simp [ENNReal.ofReal_of_nonpos hh]
  have hmono : Monotone fun n : ℕ ↦ h * (n : ℝ) := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmn) hh.le
  have hsucc (n : ℕ) : h * ((Order.succ n : ℕ) : ℝ) = h * ((n : ℝ) + 1) := by
    rw [Nat.succ_eq_succ, Nat.cast_succ]
  calc ∑' n : ℕ, ENNReal.ofReal h * ψ (h * ((n : ℝ) + 1))
      ≤ ∑' n : ℕ, ∫⁻ x in Ioc (h * (n : ℝ)) (h * ((Order.succ n : ℕ) : ℝ)), ψ x := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [hsucc]
        calc ENNReal.ofReal h * ψ (h * ((n : ℝ) + 1))
            = ∫⁻ _ in Ioc (h * (n : ℝ)) (h * ((n : ℝ) + 1)), ψ (h * ((n : ℝ) + 1)) := by
              rw [setLIntegral_const, Real.volume_Ioc, mul_comm, mul_add, mul_one,
                add_sub_cancel_left]
          _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun x hx ↦
              hψ (lt_of_le_of_lt (by positivity) hx.1) (by positivity : 0 < h * ((n : ℝ) + 1)) hx.2
    _ = ∫⁻ x in ⋃ n : ℕ, Ioc (h * (n : ℝ)) (h * ((Order.succ n : ℕ) : ℝ)), ψ x :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Ioc)
          (Monotone.pairwise_disjoint_on_Ioc_succ hmono) _).symm
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun n x hx ↦
        lt_of_le_of_lt (by positivity : 0 ≤ h * (n : ℝ)) hx.1)

end AntitoneOn

/-- The sum of an increasing function at the right endpoints of the unit cells of
`[x₀, x₀ + a]` differs from its integral by at most `f (x₀ + a) - f x₀`. -/
theorem MonotoneOn.abs_sum_range_sub_integral_le {f : ℝ → ℝ} {x₀ : ℝ} {a : ℕ}
    (hf : MonotoneOn f (Icc x₀ (x₀ + a))) :
    |∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) - ∫ x in x₀..x₀ + a, f x| ≤
      f (x₀ + a) - f x₀ := by
  have h := hf.neg.abs_sum_range_sub_integral_le
  rwa [Finset.sum_neg_distrib, intervalIntegral.integral_neg, neg_sub_neg, abs_sub_comm,
    sub_neg_eq_add, neg_add_eq_sub] at h

/-- For `s > 1/2`, the integer samples `((n + a)² + b²)^(-s)` of the `s`-th power of the
translated Cauchy kernel are summable. At `b = 0` the summand at a zero `n = -a` is the junk value
`0 ^ (-s) = 0`. -/
theorem TauCeti.summable_int_add_sq_add_sq_rpow_neg (a b : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun n : ℤ ↦ (((n : ℝ) + a) ^ 2 + b ^ 2) ^ (-s) := by
  refine ((Real.summable_one_div_int_add_rpow a (2 * s)).2 (by linarith)).of_norm_bounded_eventually
    ?_
  -- away from the at most one zero of `n + a`, compare with `|n + a| ^ (-2s)`
  have hfin : {n : ℤ | (n : ℝ) + a = 0}.Finite :=
    Set.Subsingleton.finite fun n hn m hm ↦ by
      rw [Set.mem_ofPred_eq] at hn hm
      exact_mod_cast (show (n : ℝ) = m by linarith)
  filter_upwards [hfin.compl_mem_cofinite] with n hn
  have hpos : 0 < ((n : ℝ) + a) ^ 2 := pow_pos (abs_pos.2 hn) 2 |>.trans_eq (sq_abs _)
  rw [Real.norm_of_nonneg (by positivity)]
  calc (((n : ℝ) + a) ^ 2 + b ^ 2) ^ (-s) ≤ (((n : ℝ) + a) ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos (le_add_of_nonneg_right (sq_nonneg b)) (by linarith)
    _ = 1 / |(n : ℝ) + a| ^ (2 * s) := by
        rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
        simp [Real.rpow_neg (abs_nonneg _)]

open Real in
/-- For `s > 1/2`, the integer sum of the `s`-th power of the translated Cauchy kernel
`t ↦ ((t + a)² + b²)⁻¹` differs from its full-line integral by at most `2 b^(-2s)`. -/
theorem TauCeti.abs_tsum_int_add_sq_add_sq_rpow_neg_sub_integral_le (a : ℝ) {b s : ℝ}
    (hb : 0 < b) (hs : 1 / 2 < s) :
    |(∑' n : ℤ, (((n : ℝ) + a) ^ 2 + b ^ 2) ^ (-s)) - ∫ t : ℝ, ((t + a) ^ 2 + b ^ 2) ^ (-s)| ≤
      2 * b ^ (-2 * s) := by
  let φ : ℝ → ℝ := fun t ↦ ((t + a) ^ 2 + b ^ 2) ^ (-s)
  let k : ℤ := ⌊-a⌋
  have hφ_nn (t : ℝ) : 0 ≤ φ t := rpow_nonneg (by positivity) _
  have hφ_le (t : ℝ) : φ t ≤ b ^ (-2 * s) :=
    (rpow_le_rpow_of_nonpos (sq_pos_of_pos hb) (le_add_of_nonneg_left (sq_nonneg _))
      (by linarith)).trans_eq (by
        rw [← rpow_natCast b 2, ← rpow_mul hb.le]; congr 1; push_cast; ring)
  have hφ_int : Integrable φ :=
    (TauCeti.integrable_sq_add_sq_rpow hb.ne' hs).comp_add_right a
  -- Split the samples at the two integers bracketing the maximum at `-a`.
  let fR : ℝ → ℝ := fun u ↦ φ ((k : ℝ) + 1 + u)
  let fL : ℝ → ℝ := fun u ↦ φ ((k : ℝ) - u)
  have hfR_anti : AntitoneOn fR (Set.Ici 0) := fun u hu _ _ huv ↦
    rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [Set.mem_Ici.mp hu, Int.lt_floor_add_one (-a)]) (by linarith)
  have hfL_anti : AntitoneOn fL (Set.Ici 0) := fun u hu _ _ huv ↦
    rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [Set.mem_Ici.mp hu, Int.floor_le (-a)]) (by linarith)
  have hfR_int : IntegrableOn fR (Set.Ioi 0) := (hφ_int.comp_add_left ((k : ℝ) + 1)).integrableOn
  have hfL_int : IntegrableOn fL (Set.Ioi 0) := (hφ_int.comp_sub_left (k : ℝ)).integrableOn
  have hfR_sum := hfR_anti.summable_of_integrableOn_Ioi_zero hfR_int fun _ _ ↦ hφ_nn _
  have hfL_sum := hfL_anti.summable_of_integrableOn_Ioi_zero hfL_int fun _ _ ↦ hφ_nn _
  have hsum_split : ∑' n : ℤ, φ n = (∑' n : ℕ, fR n) + ∑' n : ℕ, fL n := by
    rw [← (Equiv.addLeft (k + 1)).tsum_eq]
    simpa [Equiv.addLeft, fR, fL, sub_eq_add_neg, add_assoc] using
      tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ φ ((k + 1 + n : ℤ) : ℝ))
        (by simpa [fR, add_assoc] using hfR_sum) (by simpa [fL, sub_eq_add_neg] using hfL_sum)
  -- The two half-line integrals leave only the unit interval containing the maximum.
  have hI_R : ∫ u in Set.Ioi (0 : ℝ), fR u = ∫ t in Set.Ioi ((k : ℝ) + 1), φ t := by
    simpa only [Set.image_const_add_Ioi, add_zero] using
      ((measurePreserving_add_left volume ((k : ℝ) + 1)).setIntegral_image_emb
        (measurableEmbedding_addLeft _) φ (Set.Ioi 0)).symm
  have hI_L : ∫ u in Set.Ioi (0 : ℝ), fL u = ∫ t in Set.Iio (k : ℝ), φ t := by
    simpa only [Set.image_const_sub_Ioi, sub_zero] using
      ((volume.measurePreserving_sub_left (k : ℝ)).setIntegral_image_emb
        (measurableEmbedding_subLeft _) φ (Set.Ioi 0)).symm
  have hI_split : ∫ t : ℝ, φ t = (∫ t in Set.Iio (k : ℝ), φ t) +
      (∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), φ t) + ∫ t in Set.Ioi ((k : ℝ) + 1), φ t := by
    rw [← setIntegral_union ((Set.Iio_disjoint_Ici le_rfl).mono_right Set.Icc_subset_Ici_self)
      measurableSet_Icc hφ_int.integrableOn hφ_int.integrableOn,
      Set.Iio_union_Icc_eq_Iic (by linarith),
      intervalIntegral.integral_Iic_add_Ioi hφ_int.integrableOn hφ_int.integrableOn]
  have hI_mid_nn : 0 ≤ ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), φ t :=
    setIntegral_nonneg measurableSet_Icc fun t _ ↦ hφ_nn t
  have hI_mid_le : ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), φ t ≤ b ^ (-2 * s) :=
    (setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (by simp))
      measurableSet_Icc fun t _ ↦ hφ_le t).trans_eq (by simp)
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hfR_anti.tsum_le_integral hfR_int fun _ _ ↦ hφ_nn _,
    hfR_anti.integral_le_tsum hfR_sum fun _ _ ↦ hφ_nn _,
    hfL_anti.tsum_le_integral hfL_int fun _ _ ↦ hφ_nn _,
    hfL_anti.integral_le_tsum hfL_sum fun _ _ ↦ hφ_nn _,
    hφ_le ((k : ℝ) + 1 + 0), hφ_le ((k : ℝ) - 0)]
