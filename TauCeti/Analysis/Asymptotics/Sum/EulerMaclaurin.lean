/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.NumberTheory.ZetaValues

/-!
# The Euler–Maclaurin summation formula

For integers `a ≤ n`, the Euler–Maclaurin formula expresses `∑_{j=a}^n f(j)` through the
integral `∫_a^n f`, the endpoint values of `f` and of its odd-order derivatives weighted by
Bernoulli numbers, and an exact remainder integral against the periodic Bernoulli function
`Bₖ({x})`, where `{x} = x - ⌊x⌋` is the fractional part, written
`bernoulliFun k (Int.fract x)`. The function `f` takes values in a real Banach space `E`, so
complex-valued `f` is included.

For the first-order formula, the endpoints may instead be real `0 ≤ a ≤ b`. The sum runs over
natural indices in `(⌊a⌋₊, ⌊b⌋₊]`, with endpoint terms
`B₁({a}) • f a - B₁({b}) • f b`, where `B₁({x}) = bernoulliFun 1 (Int.fract x)`.

The shifted formula samples `f` at the points `a + j + θ`, `0 ≤ j < M`, for real `a` and an offset
`θ ∈ [0, 1]`, or at `a + h (j + θ)` for a mesh `h > 0`. Its coefficients are the values `Bₛ(θ)` of
the Bernoulli polynomials, and its remainder is bounded uniformly in `θ`. The integer-endpoint
formula is the case `θ = 0`.

It is the basic tool for the asymptotics of sums `∑_{j<n} f(j)` as `n → ∞`, such as those of
`∑ j^α`, `∑ 1/j` and `∑ j log j`: the remainder integral is controlled by `f^{(k)}` alone.

## Main results

* `TauCeti.sum_Ioc_floor_eq_eulerMaclaurin_one`: the first-order formula for nonnegative real
  endpoints and a real Banach-valued function with pointwise derivative and integrable derivative.
  The finite sum is over the natural indices between the endpoint floors.
* `TauCeti.abs_bernoulliFun_one_fract_le`, `TauCeti.norm_bernoulliFun_one_fract_le` and
  `TauCeti.isBigO_bernoulliFun_one_fract`: the sawtooth `B₁({x}) = {x} - 1/2` is bounded by `1/2`,
  also viewed in `ℂ`, hence `O(1)` along every filter.
* `TauCeti.exists_norm_bernoulliFun_fract_le`: every periodic Bernoulli function `Bₖ({x})` is
  bounded.
* `TauCeti.continuous_bernoulliFun_fract`: for `k ≠ 1`, `Bₖ({x})` is continuous.
* `IntervalIntegrable.bernoulliFun_fract_smul`: the remainder integrands
  `Bₖ({x}) g(x)` are interval integrable whenever `g` is.
* `TauCeti.intervalIntegrable_bernoulliFun_fract`: `Bₖ({x})` is interval integrable.
* `TauCeti.integral_bernoulliFun_fract_add_intCast_eq_zero`: for `k ≠ 0`, the periodic Bernoulli
  function `Bₖ({x})` has integral zero over every interval of integer length.
* `TauCeti.sum_range_add_eq_eulerMaclaurin_of_hasDerivAt`: the shifted formula of any order
  `k ≥ 1`, for a family `g` with `g 0 = f`, each `g i` with `i < k` being continuous on
  `[a, a + M]` with derivative `g (i + 1)` on `(a, a + M)`, and `g k` interval integrable:
  `∑_{j<M} f(a + j + θ) = ∫_a^{a+M} f + ∑_{s=1}^k Bₛ(θ)/s! (g_{s-1}(a + M) - g_{s-1}(a))
    + (-1)^(k+1)/k! ∫_a^{a+M} Bₖ({x - (a + θ)}) g_k(x) dx`.
  `TauCeti.sum_range_add_eq_eulerMaclaurin` is the version for `f` of class `C^k` on `[a, a + M]`.
* `TauCeti.sum_range_add_mul_eq_eulerMaclaurin_of_hasDerivAt` and
  `TauCeti.sum_range_add_mul_eq_eulerMaclaurin`: the same two versions with mesh `h`.
* `TauCeti.norm_sum_range_add_sub_eulerMaclaurin_le_of_hasDerivAt` and
  `TauCeti.norm_sum_range_add_sub_eulerMaclaurin_le`: the remainder is at most
  `(sup_{[0, 1]} |Bₖ|)/k! ∫ ‖g_k‖`.
* `TauCeti.norm_sum_range_add_mul_sub_eulerMaclaurin_le_of_hasDerivAt` and
  `TauCeti.norm_sum_range_add_mul_sub_eulerMaclaurin_le`: the same bound for mesh `h`, with an
  additional factor `h^(k-1)`.
* `TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt`: the formula of any order `k ≥ 1`, for a
  family `g` with `g 0 = f` continuous on `[a, n]` up to order `k - 1`, each `g i` having
  derivative `g (i + 1)` on `(a, n)`, and `g k` interval integrable:
  `∑_{j=a}^n g₀(j) = ∫_a^n g₀ + (g₀(a) + g₀(n))/2 + ∑_{s=2}^k Bₛ/s! (g_{s-1}(n) - g_{s-1}(a))
    - (-1)^k/k! ∫_a^n Bₖ({x}) g_k(x) dx`.
* `TauCeti.sum_Icc_eq_eulerMaclaurin`: the even-order form of DLMF 2.10.1 for `f` of class
  `C^{2m}` on `[a, n]`, with derivatives taken within `[a, n]`, and remainder
  `∫_a^n (B_{2m} - B_{2m}({x}))/(2m)! f^{(2m)}(x) dx`.
* `TauCeti.exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq`: the mean value form of that
  remainder on `[0, N]`: the kernel `(B_{2k} - B_{2k}({x}))/(2k)!` has constant sign
  (`TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg`) and integral
  `B_{2k} N/(2k)!`, so the integral against a continuous `g` is `B_{2k}/(2k)! N g(z)` for some
  `z ∈ (0, N)`.

The proof of the shifted formula integrates by parts against `Bₖ({x - (a + θ)})` on each unit
interval `[a + j, a + j + 1]`, split at the sample point `a + j + θ`, using `Bₖ' = k Bₖ₋₁`
(`hasDerivAt_bernoulliFun`). The kernel `B₁({x - (a + θ)})` jumps by `-1` at the sample point, which
produces the sample `f(a + j + θ)`; for `k ≠ 1` the kernel is continuous there, as `Bₖ(1) = Bₖ(0)`.
The endpoint values are `Bₖ(1 - θ) = (-1)^k Bₖ(θ)` (`bernoulliFun_eval_one_sub`). The even-order
form also uses the vanishing of the odd Bernoulli numbers beyond `B₁` (`bernoulli_eq_zero_of_odd`).

The first-order real-endpoint proof rearranges Abel summation; continuous real duals lift the
scalar identity to Banach-valued functions.

## References

* [PNT+ real-endpoint Euler–Maclaurin proof]
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/5754873e8dae73f3b50f8f2b7a4f0b15d4df58aa/PrimeNumberTheoremAnd/EulerMaclaurin.lean),
  for the Abel-summation rearrangement.
* NIST *Digital Library of Mathematical Functions*, §2.10(i), formula 2.10.1.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §1.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §4.1, for the use of the shifted formula.
-/

public section

open Finset intervalIntegral MeasureTheory
open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The periodic Bernoulli function `Bₖ({x})`, where `{x} = x - ⌊x⌋`, is bounded: `Bₖ` is
continuous on the compact interval `[0, 1]`, which contains every fractional part. -/
theorem TauCeti.exists_norm_bernoulliFun_fract_le (k : ℕ) :
    ∃ M, ∀ x : ℝ, ‖bernoulliFun k (Int.fract x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  exact ⟨M, fun x => hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩

omit [CompleteSpace E] in
/-- The product of an interval integrable function with a translate `Bₖ({x - s})` of the periodic
Bernoulli function, where `{x} = x - ⌊x⌋`, is interval integrable, so the remainder integrals of
the shifted Euler–Maclaurin formula exist. -/
theorem IntervalIntegrable.bernoulliFun_fract_sub_smul {u : ℝ → E} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) (k : ℕ) (s : ℝ) :
    IntervalIntegrable (fun x => bernoulliFun k (Int.fract (x - s)) • u x) volume a b := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_bernoulliFun_fract_le k
  rw [intervalIntegrable_iff] at hu ⊢
  exact hu.bdd_smul C
    ((continuous_bernoulliFun k).measurable.comp
      (measurable_fract.comp (measurable_id.sub_const s))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC (x - s))

omit [CompleteSpace E] in
/-- The product of an interval integrable function with the periodic Bernoulli function
`Bₖ({x})`, where `{x} = x - ⌊x⌋`, is interval integrable, so the remainder integrals of the
Euler–Maclaurin formula exist. -/
theorem IntervalIntegrable.bernoulliFun_fract_smul {u : ℝ → E} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) (k : ℕ) :
    IntervalIntegrable (fun x => bernoulliFun k (Int.fract x) • u x) volume a b := by
  simpa only [sub_zero] using hu.bernoulliFun_fract_sub_smul k 0

namespace TauCeti

/-- The periodic Bernoulli function `Bₖ({x})`, where `{x} = x - ⌊x⌋`, is interval integrable on
every interval. -/
theorem intervalIntegrable_bernoulliFun_fract (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ bernoulliFun k (Int.fract x)) volume a b := by
  simpa only [smul_eq_mul, mul_one] using
    (intervalIntegrable_const (c := (1 : ℝ))).bernoulliFun_fract_smul k

/-- For `k ≠ 0`, the periodic Bernoulli function `Bₖ({x})` has integral zero over every interval
`[t, t + n]` of integer length: it is `1`-periodic with integral zero over `[0, 1]`. -/
theorem integral_bernoulliFun_fract_add_intCast_eq_zero {k : ℕ} (hk : k ≠ 0) (t : ℝ) (n : ℤ) :
    ∫ x in t..t + n, bernoulliFun k (Int.fract x) = 0 := by
  have hper : Function.Periodic (fun x : ℝ ↦ bernoulliFun k (Int.fract x)) 1 :=
    fun x ↦ congrArg (bernoulliFun k) (Int.fract_add_one x)
  have hone : ∫ x in t..t + 1, bernoulliFun k (Int.fract x) = 0 := by
    rw [hper.intervalIntegral_add_eq t 0, zero_add]
    calc ∫ x in (0 : ℝ)..1, bernoulliFun k (Int.fract x) = ∫ x in (0 : ℝ)..1, bernoulliFun k x :=
          integral_congr_uIoo fun x hx ↦ by
            rw [Set.uIoo_of_le zero_le_one] at hx
            exact congrArg (bernoulliFun k) (Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩)
      _ = 0 := integral_bernoulliFun_eq_zero hk
  simpa only [zsmul_eq_mul, mul_one, hone, mul_zero] using
    hper.intervalIntegral_add_zsmul_eq n t (intervalIntegrable_bernoulliFun_fract k)

/-- The sawtooth `B₁({x}) = {x} - 1/2`, the periodic Bernoulli function of order one, has absolute
value at most `1/2`. -/
theorem abs_bernoulliFun_one_fract_le (x : ℝ) : |bernoulliFun 1 (Int.fract x)| ≤ 1 / 2 := by
  rw [bernoulliFun_one, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

/-- The sawtooth `B₁({x})`, viewed in `ℂ`, has norm at most `1/2`. -/
theorem norm_bernoulliFun_one_fract_le (x : ℝ) : ‖(bernoulliFun 1 (Int.fract x) : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_bernoulliFun_one_fract_le x

/-- The sawtooth `B₁({x}) = {x} - 1/2` is bounded, so it is `O(1)` along every filter. -/
theorem isBigO_bernoulliFun_one_fract (l : Filter ℝ) :
    (fun x ↦ bernoulliFun 1 (Int.fract x)) =O[l] fun _ ↦ (1 : ℝ) :=
  Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using abs_bernoulliFun_one_fract_le x)

/-- The periodic Bernoulli function is bounded by the supremum of `|Bₖ|` over `[0, 1]`:
`|Bₖ({x})| ≤ sup_{v ∈ [0, 1]} |Bₖ(v)|`. -/
theorem abs_bernoulliFun_fract_le_iSup (k : ℕ) (x : ℝ) :
    |bernoulliFun k (Int.fract x)| ≤ ⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v| :=
  le_ciSup (f := fun v : Set.Icc (0 : ℝ) 1 ↦ |bernoulliFun k v|)
    (isCompact_range (by fun_prop)).bddAbove
    ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- For `k ≠ 1`, the periodic Bernoulli function `Bₖ({x})` is continuous, since `Bₖ(0) = Bₖ(1)`;
the sawtooth `B₁({x})` jumps at the integers. -/
theorem continuous_bernoulliFun_fract {k : ℕ} (hk : k ≠ 1) :
    Continuous fun x : ℝ ↦ bernoulliFun k (Int.fract x) :=
  ContinuousOn.comp_fract'' (continuous_bernoulliFun k).continuousOn
    (bernoulliFun_endpoints_eq_of_ne_one hk).symm

/-- One integration by parts against a shifted Bernoulli polynomial on `[c, d]`. -/
private theorem integral_bernoulliFun_sub_smul {u u' : ℝ → E} {c d : ℝ} (hcd : c ≤ d) (t : ℝ)
    (k : ℕ) (hu : ContinuousOn u (Set.Icc c d))
    (hderiv : ∀ x ∈ Set.Ioo c d, HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable u' volume c d) :
    ∫ x in c..d, bernoulliFun k (x - t) • u x =
      (k + 1 : ℝ)⁻¹ • (bernoulliFun (k + 1) (d - t) • u d - bernoulliFun (k + 1) (c - t) • u c -
        ∫ x in c..d, bernoulliFun (k + 1) (x - t) • u' x) := by
  have hB : ∀ x, HasDerivAt (fun x => (k + 1 : ℝ)⁻¹ * bernoulliFun (k + 1) (x - t))
      (bernoulliFun k (x - t)) x := fun x => by
    simpa [div_eq_inv_mul] using (antideriv_bernoulliFun k (x - t)).comp_sub_const x t
  have h := integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (by fun_prop)
    (by rwa [Set.uIcc_of_le hcd]) (fun x _ => hB x)
    (fun x hx => hderiv x (by rwa [min_eq_left hcd, max_eq_right hcd] at hx))
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hint
  simp only [mul_smul, intervalIntegral.integral_smul] at h
  rw [smul_sub, smul_sub, h]
  abel

omit [CompleteSpace E] in
/-- Between consecutive points of `s + ℤ` the periodic Bernoulli function `Bₖ({x - s})` is a
shifted Bernoulli polynomial. -/
private theorem integral_bernoulliFun_fract_smul_eq {u : ℝ → E} {c d t : ℝ} (hcd : c ≤ d) (s : ℝ)
    (k : ℕ) (n : ℤ) (hn : t = s + n) (hc : t ≤ c) (hd : d ≤ t + 1) :
    ∫ x in c..d, bernoulliFun k (Int.fract (x - s)) • u x =
      ∫ x in c..d, bernoulliFun k (x - t) • u x := by
  refine integral_congr_uIoo fun x hx => ?_
  rw [Set.uIoo_of_le hcd] at hx
  have : Int.fract (x - s) = x - t :=
    Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], n, by rw [hn]; ring⟩
  simp only [this]

/-- One integration by parts against the periodic kernel `Bₖ({x - (t + θ)})` on `[t, t + 1]`. The
kernel `B₁({x - (t + θ)})` jumps by `-1` at `t + θ`, which contributes the sample `u (t + θ)`; the
kernels of higher order are continuous. -/
private theorem integral_bernoulliFun_fract_sub_smul {u u' : ℝ → E} {t θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (hu : ContinuousOn u (Set.Icc t (t + 1)))
    (hderiv : ∀ x ∈ Set.Ioo t (t + 1), HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable u' volume t (t + 1)) :
    ∫ x in t..t + 1, bernoulliFun k (Int.fract (x - (t + θ))) • u x =
      (k + 1 : ℝ)⁻¹ • ((if k = 0 then u (t + θ) else 0) +
        ((-1) ^ (k + 1) * bernoulliFun (k + 1) θ) • (u (t + 1) - u t) -
        ∫ x in t..t + 1, bernoulliFun (k + 1) (Int.fract (x - (t + θ))) • u' x) := by
  obtain ⟨h0, h1⟩ := hθ
  have hl : t ≤ t + θ := by linarith
  have hr : t + θ ≤ t + 1 := by linarith
  have hsl : Set.Icc t (t + θ) ⊆ Set.Icc t (t + 1) := Set.Icc_subset_Icc_right hr
  have hsr : Set.Icc (t + θ) (t + 1) ⊆ Set.Icc t (t + 1) := Set.Icc_subset_Icc_left hl
  have huil : IntervalIntegrable u volume t (t + θ) := (hu.mono hsl).intervalIntegrable_of_Icc hl
  have huir : IntervalIntegrable u volume (t + θ) (t + 1) :=
    (hu.mono hsr).intervalIntegrable_of_Icc hr
  have hil : IntervalIntegrable u' volume t (t + θ) := hint.mono_set (by
    rwa [Set.uIcc_of_le hl, Set.uIcc_of_le (hl.trans hr)])
  have hir : IntervalIntegrable u' volume (t + θ) (t + 1) := hint.mono_set (by
    rwa [Set.uIcc_of_le hr, Set.uIcc_of_le (hl.trans hr)])
  -- Split at the sample point, where the fractional part jumps.
  have hsplit (j : ℕ) {v : ℝ → E} (hvl : IntervalIntegrable v volume t (t + θ))
      (hvr : IntervalIntegrable v volume (t + θ) (t + 1)) :
      ∫ x in t..t + 1, bernoulliFun j (Int.fract (x - (t + θ))) • v x =
        (∫ x in t..t + θ, bernoulliFun j (x - (t + θ - 1)) • v x) +
          ∫ x in t + θ..t + 1, bernoulliFun j (x - (t + θ)) • v x := by
    rw [← integral_bernoulliFun_fract_smul_eq hl (t + θ) j (-1) (by push_cast; ring)
        (by linarith) (by linarith),
      ← integral_bernoulliFun_fract_smul_eq hr (t + θ) j 0 (by simp) le_rfl (by linarith)]
    exact (integral_add_adjacent_intervals (hvl.bernoulliFun_fract_sub_smul j _)
      (hvr.bernoulliFun_fract_sub_smul j _)).symm
  have hl' := integral_bernoulliFun_sub_smul hl (t + θ - 1) k (hu.mono hsl)
    (fun x hx => hderiv x ⟨hx.1, hx.2.trans_le hr⟩) hil
  have hr' := integral_bernoulliFun_sub_smul hr (t + θ) k (hu.mono hsr)
    (fun x hx => hderiv x ⟨hl.trans_lt hx.1, hx.2⟩) hir
  -- The kernels at the outer endpoints `t` and `t + 1` are both `Bₖ₊₁(1 - θ) = (-1)^(k+1) Bₖ₊₁(θ)`;
  -- at the sample point they are `Bₖ₊₁(1)` from the left and `Bₖ₊₁(0)` from the right.
  have hreflect : bernoulliFun (k + 1) (1 - θ) = (-1) ^ (k + 1) * bernoulliFun (k + 1) θ :=
    bernoulliFun_eval_one_sub
  simp only [show t + θ - (t + θ - 1) = 1 by ring, show t - (t + θ - 1) = 1 - θ by ring,
    hreflect, bernoulliFun_eval_one] at hl'
  simp only [show t + 1 - (t + θ) = 1 - θ by ring, sub_self, hreflect] at hr'
  rw [hsplit k huil huir, hsplit (k + 1) hil hir, hl', hr']
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_add, ite_true]
    module
  · simp only [hk, Nat.add_eq_right, ite_false]
    module

/-- The shifted Euler–Maclaurin formula of order `k ≥ 1` on one unit interval `[t, t + 1]`. -/
private theorem apply_add_eq_eulerMaclaurin {g : ℕ → ℝ → E} {t θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc t (t + 1)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo t (t + 1), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume t (t + 1)) :
    g 0 (t + θ) = (∫ x in t..t + 1, g 0 x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s !) • (g (s - 1) (t + 1) - g (s - 1) t) +
      ((-1) ^ (k + 1) / k ! : ℝ) •
        ∫ x in t..t + 1, bernoulliFun k (Int.fract (x - (t + θ))) • g k x := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := integral_bernoulliFun_fract_sub_smul hθ 0 (hcont 0 one_pos) (hderiv 0 one_pos) hint
    simp only [bernoulliFun_zero, one_smul, zero_add, Nat.cast_zero, inv_one, ite_true] at h
    rw [h]
    simp only [Icc_self, sum_singleton, Nat.factorial_one, Nat.cast_one, Nat.sub_self,
      pow_one, one_add_one_eq_two, even_two, Even.neg_pow, one_pow]
    module
  | succ k hk ih =>
    have hgk : IntervalIntegrable (g k) volume t (t + 1) :=
      (hcont k (by omega)).intervalIntegrable_of_Icc (by linarith)
    have h := integral_bernoulliFun_fract_sub_smul hθ k (hcont k (by omega)) (hderiv k (by omega))
      hint
    rw [ite_eq_right (by omega), zero_add] at h
    rw [ih (fun i hi => hcont i (by omega)) (fun i hi => hderiv i (by omega)) hgk, h,
      sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    -- The remainder sign `(-1)^(k+1)` of order `k` meets the factor `(-1)^(k+1)` from
    -- `Bₖ₊₁(1 - θ) = (-1)^(k+1) Bₖ₊₁(θ)`; the two cancel, leaving the endpoint term `+Bₖ₊₁(θ)`.
    have hsq : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← mul_pow]; simp
    simp only [div_eq_mul_inv, mul_inv, pow_succ _ (k + 1)]
    push_cast
    linear_combination (norm := module)
      ((k ! : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ * bernoulliFun (k + 1) θ * hsq) • (g k (t + 1) - g k t)

/-- **Shifted Euler–Maclaurin formula** of order `k ≥ 1`, for the samples `a + j + θ` with
`0 ≤ j < M` and an offset `θ ∈ [0, 1]`. Let `g 0 = f` and suppose that, on `[a, a + M]` for real
`a`, each `g i` with `i < k` is continuous and has derivative `g (i + 1)` at every interior point,
and that `g k` is interval integrable. Then
`∑_{j<M} f(a + j + θ) = ∫_a^{a+M} f + ∑_{s=1}^k Bₛ(θ)/s! (g_{s-1}(a + M) - g_{s-1}(a))
  + (-1)^(k+1)/k! ∫_a^{a+M} Bₖ({x - (a + θ)}) g_k(x) dx`.
The offsets `θ = 0` and `θ = 1` sample at left and at right endpoints. -/
theorem sum_range_add_eq_eulerMaclaurin_of_hasDerivAt {g : ℕ → ℝ → E} {a θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc a (a + M)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo a (a + M), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a (a + M)) :
    ∑ j ∈ range M, g 0 (a + j + θ) = (∫ x in a..a + M, g 0 x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s !) • (g (s - 1) (a + M) - g (s - 1) a) +
      ((-1) ^ (k + 1) / k ! : ℝ) •
        ∫ x in a..a + M, bernoulliFun k (Int.fract (x - (a + θ))) • g k x := by
  have hM : a ≤ a + M := by simp
  have hle (j : ℕ) : a + j ≤ a + (j + 1 : ℕ) := by push_cast; linarith
  have hsub {j : ℕ} (hj : j < M) : Set.Icc (a + j) (a + (j + 1 : ℕ)) ⊆ Set.Icc a (a + M) :=
    Set.Icc_subset_Icc (by simp) (by gcongr; omega)
  have hmono {v : ℝ → E} (hv : IntervalIntegrable v volume a (a + M)) (j : ℕ) (hj : j < M) :
      IntervalIntegrable v volume (a + j) (a + (j + 1 : ℕ)) :=
    hv.mono_set (by rw [Set.uIcc_of_le (hle j), Set.uIcc_of_le hM]; exact hsub hj)
  have hunit (j : ℕ) (hj : j ∈ range M) := apply_add_eq_eulerMaclaurin (g := g) (t := a + j) hθ hk
    (fun i hi => (hcont i hi).mono (by simpa [add_assoc] using hsub (mem_range.1 hj)))
    (fun i hi x hx => hderiv i hi x (by
      have hj' : (j + 1 : ℝ) ≤ M := by exact_mod_cast mem_range.1 hj
      exact ⟨(by simp : a ≤ a + j).trans_lt hx.1, hx.2.trans_le (by linarith)⟩))
    (by simpa [add_assoc] using hmono hint j (mem_range.1 hj))
  -- The kernel does not depend on the unit interval.
  have hfract (j : ℕ) (x : ℝ) : Int.fract (x - (a + j + θ)) = Int.fract (x - (a + θ)) := by
    rw [show x - (a + j + θ) = x - (a + θ) - j by ring, Int.fract_sub_natCast]
  rw [sum_congr rfl hunit]
  simp only [hfract, sum_add_distrib, ← smul_sum]
  rw [sum_comm]
  simp only [← smul_sum, add_assoc a, ← Nat.cast_add_one]
  have htel (s : ℕ) := sum_range_sub (fun j : ℕ => g (s - 1) (a + j)) M
  have hadj {v : ℝ → E} (hv : IntervalIntegrable v volume a (a + M)) :=
    sum_integral_adjacent_intervals (a := fun j : ℕ => a + j) (hmono hv)
  simp only [Nat.cast_zero, add_zero] at htel hadj
  simp only [htel]
  rw [hadj ((hcont 0 hk).intervalIntegrable_of_Icc hM),
    hadj (hint.bernoulliFun_fract_sub_smul k _)]

/-- **Shifted Euler–Maclaurin formula with mesh `h > 0`**, for the samples `a + h (j + θ)` with
`0 ≤ j < M` and an offset `θ ∈ [0, 1]`. Under the hypotheses of
`TauCeti.sum_range_add_eq_eulerMaclaurin_of_hasDerivAt` on `[a, a + h M]`,
`∑_{j<M} f(a + h (j + θ)) = h⁻¹ ∫_a^{a+hM} f
  + ∑_{s=1}^k Bₛ(θ)/s! h^(s-1) (g_{s-1}(a + h M) - g_{s-1}(a))
  + (-1)^(k+1)/k! h^(k-1) ∫_a^{a+hM} Bₖ({(x - a)/h - θ}) g_k(x) dx`. -/
theorem sum_range_add_mul_eq_eulerMaclaurin_of_hasDerivAt {g : ℕ → ℝ → E} {a h θ : ℝ}
    (hh : 0 < h) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc a (a + h * M)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo a (a + h * M), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a (a + h * M)) :
    ∑ j ∈ range M, g 0 (a + h * (j + θ)) = h⁻¹ • (∫ x in a..a + h * M, g 0 x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s ! * h ^ (s - 1)) •
        (g (s - 1) (a + h * M) - g (s - 1) a) +
      ((-1) ^ (k + 1) / k ! * h ^ (k - 1)) •
        ∫ x in a..a + h * M, bernoulliFun k (Int.fract ((x - a) / h - θ)) • g k x := by
  have hmaps : Set.MapsTo (fun y => a + h * y) (Set.Icc 0 (0 + (M : ℝ))) (Set.Icc a (a + h * M)) :=
    fun y hy => ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hG := sum_range_add_eq_eulerMaclaurin_of_hasDerivAt (E := E) (a := 0) (M := M)
    (g := fun i y => h ^ i • g i (a + h * y)) hθ hk
    (fun i hi => ((hcont i hi).comp (by fun_prop) hmaps).const_smul _)
    (fun i hi y hy => by
      have hy' : a + h * y ∈ Set.Ioo a (a + h * M) :=
        ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      have hline : HasDerivAt (fun y => a + h * y) h y := by
        simpa using ((hasDerivAt_id y).const_mul h).const_add a
      have := ((hderiv i hi _ hy').scomp y hline).const_smul (h ^ i)
      rwa [smul_smul, ← pow_succ] at this)
    (by
      have := (hint.comp_add_left a).comp_mul_left (c := h)
      simpa [hh.ne'] using this.smul (h ^ k))
  have hcv (v : ℝ → E) : ∫ y in (0 : ℝ)..M, v (a + h * y) = h⁻¹ • ∫ x in a..a + h * M, v x := by
    simpa using integral_comp_add_mul (a := 0) (b := (M : ℝ)) v hh.ne' a
  have hker : ∫ y in (0 : ℝ)..M, bernoulliFun k (Int.fract (y - θ)) • h ^ k • g k (a + h * y) =
      h ^ (k - 1) • ∫ x in a..a + h * M, bernoulliFun k (Int.fract ((x - a) / h - θ)) • g k x := by
    have := hcv fun x => bernoulliFun k (Int.fract ((x - a) / h - θ)) • g k x
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne'] at this
    simp only [smul_comm _ (h ^ k)]
    rw [intervalIntegral.integral_smul, this, smul_smul, ← div_eq_mul_inv, ← pow_sub_one_mul
      (by omega : k ≠ 0) h, mul_div_cancel_right₀ _ hh.ne']
  simp only [zero_add, pow_zero, one_smul, mul_zero, add_zero, hcv (g 0), hker] at hG
  rw [hG, smul_smul]
  simp only [← smul_sub, smul_smul]

/-- **Remainder bound for the shifted Euler–Maclaurin formula with mesh `h > 0`.** The error of
order `k ≥ 1` in `TauCeti.sum_range_add_mul_eq_eulerMaclaurin_of_hasDerivAt` has norm at most
`(sup_{v ∈ [0, 1]} |Bₖ(v)|) / k! h^(k-1) ∫_a^{a+hM} ‖g_k‖`, uniformly in the offset `θ ∈ [0, 1]`. -/
theorem norm_sum_range_add_mul_sub_eulerMaclaurin_le_of_hasDerivAt {g : ℕ → ℝ → E} {a h θ : ℝ}
    (hh : 0 < h) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc a (a + h * M)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo a (a + h * M), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a (a + h * M)) :
    ‖∑ j ∈ range M, g 0 (a + h * (j + θ)) - (h⁻¹ • (∫ x in a..a + h * M, g 0 x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s ! * h ^ (s - 1)) •
        (g (s - 1) (a + h * M) - g (s - 1) a))‖ ≤
      (⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v|) / k ! * h ^ (k - 1) *
        ∫ x in a..a + h * M, ‖g k x‖ := by
  have hM : a ≤ a + h * M := le_add_of_nonneg_right (by positivity)
  rw [sum_range_add_mul_eq_eulerMaclaurin_of_hasDerivAt hh hθ hk hcont hderiv hint,
    add_sub_cancel_left, norm_smul]
  have hbound : ‖∫ x in a..a + h * M, bernoulliFun k (Int.fract ((x - a) / h - θ)) • g k x‖ ≤
      (⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v|) * ∫ x in a..a + h * M, ‖g k x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le hM (Filter.Eventually.of_forall fun x _ => ?_)
      (hint.norm.const_mul _)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact abs_bernoulliFun_fract_le_iSup k _
  have hc : ‖(-1 : ℝ) ^ (k + 1) / k ! * h ^ (k - 1)‖ = h ^ (k - 1) / k ! := by
    simp [abs_of_pos hh, div_mul_eq_mul_div]
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  ring

/-- **Remainder bound for the shifted Euler–Maclaurin formula**, for a family of successive
derivatives. The error of order `k ≥ 1` in
`TauCeti.sum_range_add_eq_eulerMaclaurin_of_hasDerivAt` has norm at most
`(sup_{v ∈ [0, 1]} |Bₖ(v)|) / k! ∫_a^{a+M} ‖g_k‖`, uniformly in the offset `θ ∈ [0, 1]`. -/
theorem norm_sum_range_add_sub_eulerMaclaurin_le_of_hasDerivAt {g : ℕ → ℝ → E} {a θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc a (a + M)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo a (a + M), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a (a + M)) :
    ‖∑ j ∈ range M, g 0 (a + j + θ) - ((∫ x in a..a + M, g 0 x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s !) • (g (s - 1) (a + M) - g (s - 1) a))‖ ≤
      (⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v|) / k ! * ∫ x in a..a + M, ‖g k x‖ := by
  rw [← one_mul (M : ℝ)] at hcont hderiv hint
  simpa only [one_mul, inv_one, one_smul, one_pow, mul_one, add_assoc] using
    norm_sum_range_add_mul_sub_eulerMaclaurin_le_of_hasDerivAt one_pos hθ hk hcont hderiv hint

/-- **Shifted Euler–Maclaurin formula** for a function `f` of class `C^k` on `[a, a + M]`, `k ≥ 1`,
with derivatives `f^{(i)}` taken within `[a, a + M]`: for every offset `θ ∈ [0, 1]`,
`∑_{j<M} f(a + j + θ) = ∫_a^{a+M} f + ∑_{s=1}^k Bₛ(θ)/s! (f^{(s-1)}(a + M) - f^{(s-1)}(a))
  + (-1)^(k+1)/k! ∫_a^{a+M} Bₖ({x - (a + θ)}) f^{(k)}(x) dx`. -/
theorem sum_range_add_eq_eulerMaclaurin {f : ℝ → E} {a θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {M k : ℕ} (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f (Set.Icc a (a + M))) :
    ∑ j ∈ range M, f (a + j + θ) = (∫ x in a..a + M, f x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s !) •
        (iteratedDerivWithin (s - 1) f (Set.Icc a (a + M)) (a + M) -
          iteratedDerivWithin (s - 1) f (Set.Icc a (a + M)) a) +
      ((-1) ^ (k + 1) / k ! : ℝ) • ∫ x in a..a + M,
        bernoulliFun k (Int.fract (x - (a + θ))) •
          iteratedDerivWithin k f (Set.Icc a (a + M)) x := by
  simpa only [iteratedDerivWithin_zero] using
    sum_range_add_eq_eulerMaclaurin_of_hasDerivAt hθ hk
      (g := fun i => iteratedDerivWithin i f (Set.Icc a (a + M)))
      (fun i hi => hf.continuousOn_iteratedDerivWithin_Icc (mod_cast hi.le))
      (fun i hi x hx => hf.hasDerivAt_iteratedDerivWithin (mod_cast hi) (Icc_mem_nhds hx.1 hx.2))
      (hf.intervalIntegrable_iteratedDerivWithin_Icc le_rfl (le_add_of_nonneg_right M.cast_nonneg))

/-- **Remainder bound for the shifted Euler–Maclaurin formula.** For `f` of class `C^k` on
`[a, a + M]`, `k ≥ 1`, the error of order `k` in `TauCeti.sum_range_add_eq_eulerMaclaurin` has norm
at most `(sup_{v ∈ [0, 1]} |Bₖ(v)|) / k! ∫_a^{a+M} ‖f^{(k)}‖`, uniformly in the offset
`θ ∈ [0, 1]`. -/
theorem norm_sum_range_add_sub_eulerMaclaurin_le {f : ℝ → E} {a θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Icc a (a + M))) :
    ‖∑ j ∈ range M, f (a + j + θ) - ((∫ x in a..a + M, f x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s !) •
        (iteratedDerivWithin (s - 1) f (Set.Icc a (a + M)) (a + M) -
          iteratedDerivWithin (s - 1) f (Set.Icc a (a + M)) a))‖ ≤
      (⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v|) / k ! *
        ∫ x in a..a + M, ‖iteratedDerivWithin k f (Set.Icc a (a + M)) x‖ := by
  simpa only [iteratedDerivWithin_zero] using
    norm_sum_range_add_sub_eulerMaclaurin_le_of_hasDerivAt hθ hk
      (g := fun i => iteratedDerivWithin i f (Set.Icc a (a + M)))
      (fun i hi => hf.continuousOn_iteratedDerivWithin_Icc (mod_cast hi.le))
      (fun i hi x hx => hf.hasDerivAt_iteratedDerivWithin (mod_cast hi) (Icc_mem_nhds hx.1 hx.2))
      (hf.intervalIntegrable_iteratedDerivWithin_Icc le_rfl (le_add_of_nonneg_right M.cast_nonneg))

/-- **Shifted Euler–Maclaurin formula with mesh `h > 0`** for a function `f` of class `C^k` on
`[a, a + h M]`, `k ≥ 1`, with derivatives `f^{(i)}` taken within `[a, a + h M]`: for every offset
`θ ∈ [0, 1]`,
`∑_{j<M} f(a + h (j + θ)) = h⁻¹ ∫_a^{a+hM} f
  + ∑_{s=1}^k Bₛ(θ)/s! h^(s-1) (f^{(s-1)}(a + h M) - f^{(s-1)}(a))
  + (-1)^(k+1)/k! h^(k-1) ∫_a^{a+hM} Bₖ({(x - a)/h - θ}) f^{(k)}(x) dx`. -/
theorem sum_range_add_mul_eq_eulerMaclaurin {f : ℝ → E} {a h θ : ℝ} (hh : 0 < h)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Icc a (a + h * M))) :
    ∑ j ∈ range M, f (a + h * (j + θ)) = h⁻¹ • (∫ x in a..a + h * M, f x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s ! * h ^ (s - 1)) •
        (iteratedDerivWithin (s - 1) f (Set.Icc a (a + h * M)) (a + h * M) -
          iteratedDerivWithin (s - 1) f (Set.Icc a (a + h * M)) a) +
      ((-1) ^ (k + 1) / k ! * h ^ (k - 1)) • ∫ x in a..a + h * M,
        bernoulliFun k (Int.fract ((x - a) / h - θ)) •
          iteratedDerivWithin k f (Set.Icc a (a + h * M)) x := by
  simpa only [iteratedDerivWithin_zero] using
    sum_range_add_mul_eq_eulerMaclaurin_of_hasDerivAt hh hθ hk
      (g := fun i => iteratedDerivWithin i f (Set.Icc a (a + h * M)))
      (fun i hi => hf.continuousOn_iteratedDerivWithin_Icc (mod_cast hi.le))
      (fun i hi x hx => hf.hasDerivAt_iteratedDerivWithin (mod_cast hi) (Icc_mem_nhds hx.1 hx.2))
      (hf.intervalIntegrable_iteratedDerivWithin_Icc le_rfl
        (le_add_of_nonneg_right (by positivity)))

/-- **Remainder bound for the shifted Euler–Maclaurin formula with mesh `h > 0`**, for `f` of class
`C^k` on `[a, a + h M]`, `k ≥ 1`. The error of order `k` in
`TauCeti.sum_range_add_mul_eq_eulerMaclaurin` has norm at most
`(sup_{v ∈ [0, 1]} |Bₖ(v)|) / k! h^(k-1) ∫_a^{a+hM} ‖f^{(k)}‖`, uniformly in the offset
`θ ∈ [0, 1]`. -/
theorem norm_sum_range_add_mul_sub_eulerMaclaurin_le {f : ℝ → E} {a h θ : ℝ} (hh : 0 < h)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {M k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Icc a (a + h * M))) :
    ‖∑ j ∈ range M, f (a + h * (j + θ)) - (h⁻¹ • (∫ x in a..a + h * M, f x) +
      ∑ s ∈ Icc 1 k, (bernoulliFun s θ / s ! * h ^ (s - 1)) •
        (iteratedDerivWithin (s - 1) f (Set.Icc a (a + h * M)) (a + h * M) -
          iteratedDerivWithin (s - 1) f (Set.Icc a (a + h * M)) a))‖ ≤
      (⨆ v : Set.Icc (0 : ℝ) 1, |bernoulliFun k v|) / k ! * h ^ (k - 1) *
        ∫ x in a..a + h * M, ‖iteratedDerivWithin k f (Set.Icc a (a + h * M)) x‖ := by
  simpa only [iteratedDerivWithin_zero] using
    norm_sum_range_add_mul_sub_eulerMaclaurin_le_of_hasDerivAt hh hθ hk
      (g := fun i => iteratedDerivWithin i f (Set.Icc a (a + h * M)))
      (fun i hi => hf.continuousOn_iteratedDerivWithin_Icc (mod_cast hi.le))
      (fun i hi x hx => hf.hasDerivAt_iteratedDerivWithin (mod_cast hi) (Icc_mem_nhds hx.1 hx.2))
      (hf.intervalIntegrable_iteratedDerivWithin_Icc le_rfl
        (le_add_of_nonneg_right (by positivity)))

/-- **Euler–Maclaurin formula** of order `k ≥ 1`. Let `g 0 = f` and suppose that, on `[a, n]`
for integers `a ≤ n`, each `g i` with `i < k` is continuous and has derivative `g (i + 1)` at
every interior point, and that `g k` is interval integrable. Then
`∑_{j=a}^n f(j) = ∫_a^n f + (f(a) + f(n))/2 + ∑_{s=2}^k Bₛ/s! (g_{s-1}(n) - g_{s-1}(a))
  - (-1)^k/k! ∫_a^n Bₖ({x}) g_k(x) dx`,
where `Bₖ({x})`, with `{x} = x - ⌊x⌋` the fractional part, is the periodic Bernoulli
function. -/
theorem sum_Icc_eq_eulerMaclaurin_of_hasDerivAt {g : ℕ → ℝ → E} {a n : ℤ} (han : a ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc (a : ℝ) n))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo (a : ℝ) n, HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a n) :
    ∑ j ∈ Icc a n, g 0 j = (∫ x in a..n, g 0 x) + (2 : ℝ)⁻¹ • (g 0 a + g 0 n) +
      ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) n - g (s - 1) a) -
      ((-1) ^ k / k ! : ℝ) • ∫ x in a..n, bernoulliFun k (Int.fract x) • g k x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = a + m := ⟨(n - a).toNat, by omega⟩
  push_cast at hcont hderiv hint ⊢
  -- The samples at offset `θ = 0` are all the summands but the last.
  have h := sum_range_add_eq_eulerMaclaurin_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one) hk
    hcont hderiv hint
  have hsum : ∑ j ∈ Icc a (a + m), g 0 j = ∑ j ∈ range m, g 0 (a + j + 0) + g 0 (a + m) := by
    rw [Int.Icc_eq_finset_map, sum_map, show (a + m + 1 - a).toNat = m + 1 by omega,
      sum_range_succ]
    simp
  rw [hsum, h, ← add_sum_Ioc_eq_sum_Icc hk, ← Icc_add_one_left_eq_Ioc, one_add_one_eq_two]
  simp only [add_zero, Int.fract_sub_intCast, bernoulliFun_eval_zero]
  simp only [bernoulli_one, Nat.factorial_one, pow_succ]
  push_cast
  module

/-- Reindex an Euler–Maclaurin Bernoulli sum over `s ∈ Icc 2 (2 * m)` to even indices
`j ∈ Icc 1 m`, discarding the odd-index terms via `bernoulli_eq_zero_of_odd`. -/
theorem sum_Icc_two_mul_bernoulli_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (m : ℕ) (v : ℕ → M) :
    ∑ s ∈ Icc 2 (2 * m), (bernoulli s / (s ! : ℝ) : ℝ) • v s =
      ∑ j ∈ Icc 1 m, (bernoulli (2 * j) / ((2 * j)! : ℝ) : ℝ) • v (2 * j) := by
  have hfilt :
      ∑ s ∈ Icc 2 (2 * m), (bernoulli s / (s ! : ℝ) : ℝ) • v s =
        ∑ s ∈ (Icc 2 (2 * m)).filter Even, (bernoulli s / (s ! : ℝ) : ℝ) • v s := by
    refine (Finset.sum_filter_of_ne fun s hs hne ↦ ?_).symm
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    apply hne
    rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, zero_div, zero_smul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs.2 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro j _
    rfl

/-- **Euler–Maclaurin formula** (DLMF 2.10.1). For integers `a ≤ n`, `m ≥ 1` and `f` of class
`C^{2m}` on `[a, n]`, with derivatives `f^{(i)}` taken within `[a, n]`,
`∑_{j=a}^n f(j) = ∫_a^n f + f(a)/2 + f(n)/2
  + ∑_{s=1}^{m-1} B_{2s}/(2s)! (f^{(2s-1)}(n) - f^{(2s-1)}(a))
  + ∫_a^n (B_{2m} - B_{2m}({x}))/(2m)! f^{(2m)}(x) dx`,
where `B_{2m}({x})`, with `{x} = x - ⌊x⌋` the fractional part, is the periodic Bernoulli
function. -/
theorem sum_Icc_eq_eulerMaclaurin {f : ℝ → E} {a n : ℤ} (han : a ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiffOn ℝ (2 * m : ℕ) f (Set.Icc (a : ℝ) n)) :
    ∑ j ∈ Icc a n, f j = (∫ x in a..n, f x) + (2 : ℝ)⁻¹ • f a + (2 : ℝ)⁻¹ • f n +
      ∑ s ∈ Ico 1 m, (bernoulli (2 * s) / (2 * s)! : ℝ) •
        (iteratedDerivWithin (2 * s - 1) f (Set.Icc a n) n -
          iteratedDerivWithin (2 * s - 1) f (Set.Icc a n) a) +
      ∫ x in a..n, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) / (2 * m)!) •
        iteratedDerivWithin (2 * m) f (Set.Icc a n) x := by
  set g : ℕ → ℝ → E := fun i => iteratedDerivWithin i f (Set.Icc a n) with hg
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hcont : ∀ i ≤ 2 * m, ContinuousOn (g i) (Set.Icc (a : ℝ) n) := fun i hi =>
    hf.continuousOn_iteratedDerivWithin_Icc (by exact_mod_cast hi)
  have hderiv : ∀ i < 2 * m, ∀ x ∈ Set.Ioo (a : ℝ) n, HasDerivAt (g i) (g (i + 1) x) x :=
    fun i hi x hx => hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hi)
      (Icc_mem_nhds hx.1 hx.2)
  have hint : ∀ i ≤ 2 * m, IntervalIntegrable (g i) volume a n := fun i hi =>
    hf.intervalIntegrable_iteratedDerivWithin_Icc (by exact_mod_cast hi) han'
  have hEM := sum_Icc_eq_eulerMaclaurin_of_hasDerivAt (g := g) han (k := 2 * m) (by omega)
    (fun i hi => hcont i hi.le) hderiv (hint _ le_rfl)
  -- The `s = m` term is absorbed into the remainder by
  -- `∫_a^n f^{(2m)} = f^{(2m-1)}(n) - f^{(2m-1)}(a)`.
  have hFTC : ∫ x in a..n, g (2 * m) x = g (2 * m - 1) n - g (2 * m - 1) a := by
    have h := integral_eq_sub_of_hasDerivAt_of_le han' (hcont (2 * m - 1) (by omega))
      (fun x hx => hderiv (2 * m - 1) (by omega) x hx) (hint (2 * m - 1 + 1) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at h
  rw [sum_Icc_two_mul_bernoulli_smul m (fun s ↦ g (s - 1) n - g (s - 1) a),
    ← Finset.Ico_add_one_right_eq_Icc 1 m, sum_Ico_succ_top hm] at hEM
  have hR : ∫ x in a..n, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) / (2 * m)!) •
        g (2 * m) x =
      (bernoulli (2 * m) / (2 * m)! : ℝ) • (∫ x in a..n, g (2 * m) x) -
        (1 / (2 * m)! : ℝ) • ∫ x in a..n, bernoulliFun (2 * m) (Int.fract x) • g (2 * m) x := by
    have h₁ : IntervalIntegrable (fun x => (bernoulli (2 * m) / (2 * m)! : ℝ) • g (2 * m) x)
        volume a n := (hint _ le_rfl).smul _
    have h₂ : IntervalIntegrable (fun x => (1 / (2 * m)! : ℝ) •
        bernoulliFun (2 * m) (Int.fract x) • g (2 * m) x) volume a n :=
      ((hint _ le_rfl).bernoulliFun_fract_smul _).smul _
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub h₁ h₂]
    exact integral_congr fun x _ => by module
  simp only [hg, iteratedDerivWithin_zero] at hEM hR hFTC ⊢
  rw [hEM, hR, hFTC, pow_mul, neg_one_sq, one_pow]
  module

/-- **Mean value form of the Euler–Maclaurin remainder.** For `k ≠ 0`, `0 < N` and `g` continuous
on `[0, N]`, the integral of `g` against the kernel `(B_{2k} - B_{2k}({x})) / (2k)!` over `[0, N]`
is `B_{2k} / (2k)! * N * g z` for some `z ∈ (0, N)`: the kernel has constant sign and integral
`B_{2k} N / (2k)!`. -/
theorem exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq {g : ℝ → ℝ} {k N : ℕ}
    (hk : k ≠ 0) (hN : 0 < N) (hg : ContinuousOn g (Set.Icc 0 (N : ℝ))) :
    ∃ z ∈ Set.Ioo (0 : ℝ) N,
      ∫ x in (0 : ℝ)..N,
          ((bernoulli (2 * k) : ℝ) - bernoulliFun (2 * k) (Int.fract x)) / (2 * k)! * g x =
        (bernoulli (2 * k) : ℝ) / (2 * k)! * N * g z := by
  set b : ℝ := (bernoulli (2 * k) : ℝ)
  set B : ℝ → ℝ := fun x ↦ bernoulliFun (2 * k) (Int.fract x)
  set q : ℝ := (-1) ^ (k + 1)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hI {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntervalIntegrable (fun x ↦ (b - B x) * u x) volume 0 N := by
    simpa only [sub_mul, B, smul_eq_mul] using
      (hu.const_mul b).sub (hu.bernoulliFun_fract_smul (2 * k))
  have hrestrict {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntegrableOn u (Set.Ioo 0 (N : ℝ)) := by
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hu.1
  have hW : IntervalIntegrable (fun x ↦ q * (b - B x)) volume 0 N := by
    simpa only [mul_one] using (hI (intervalIntegrable_const (c := (1 : ℝ)))).const_mul q
  have hWg : IntervalIntegrable (fun x ↦ g x * (q * (b - B x))) volume 0 N := by
    simpa only [mul_assoc, mul_comm (g _), mul_left_comm (g _)] using
      (hI (hg.intervalIntegrable_of_Icc hN'.le)).const_mul q
  obtain ⟨z, hz, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Ioo hN')
    measurableSet_Ioo (hg.mono Set.Ioo_subset_Icc_self) (hrestrict hW) (hrestrict hWg)
    fun x _ ↦ neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg k x
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hN'.le] at hmean
  have hweight : ∫ x in (0 : ℝ)..N, b - B x = N * b := by
    have hB := integral_bernoulliFun_fract_add_intCast_eq_zero (k := 2 * k) (by omega) 0 N
    rw [zero_add, Int.cast_natCast] at hB
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_bernoulliFun_fract (2 * k) 0 N),
      intervalIntegral.integral_const, hB, smul_eq_mul, sub_zero, sub_zero]
  have hraw : ∫ x in (0 : ℝ)..N, (b - B x) * g x = N * b * g z := by
    refine mul_left_cancel₀ (pow_ne_zero (k + 1) (neg_ne_zero.mpr one_ne_zero) : q ≠ 0) ?_
    simp only [mul_comm (g _), mul_assoc, intervalIntegral.integral_const_mul, hweight] at hmean
    simpa only [mul_assoc, mul_left_comm (g _), intervalIntegral.integral_const_mul] using hmean
  refine ⟨z, hz, ?_⟩
  calc _ = ((2 * k)! : ℝ)⁻¹ * ∫ x in (0 : ℝ)..N, (b - B x) * g x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = _ := by rw [hraw]; ring

/-- The scalar finite-remainder assembly used to test the vector identity by real duals. -/
private theorem sum_Ioc_floor_eq_eulerMaclaurin_one_real {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntervalIntegrable (deriv f) volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      bernoulliFun 1 (Int.fract a) * f a - bernoulliFun 1 (Int.fract b) * f b +
      (∫ t in a..b, f t) + ∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv f t := by
  have hB : IntervalIntegrable (fun t => bernoulliFun 1 (Int.fract t) * deriv f t)
      volume a b := by simpa only [smul_eq_mul] using hf_int.bernoulliFun_fract_smul 1
  have hD : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t :=
    fun t ht => (hf_diff t ((Set.uIcc_of_le hab) ▸ ht)).hasDerivAt
  have hparts := integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ Set.uIcc a b) => (hasDerivAt_id t).add_const (1 / 2 : ℝ))
    hD intervalIntegrable_const hf_int
  simp only [one_mul, id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * (⌊t⌋₊ + 1)) =
      (∫ t in a..b, (t + 1 / 2) * deriv f t) -
        ∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv f t := by
    rw [← integral_sub (hf_int.continuousOn_mul (by fun_prop)) hB]
    apply integral_congr
    intro t ht
    have ht0 : 0 ≤ t := ha.trans (((Set.uIcc_of_le hab) ▸ ht).1)
    simp only [bernoulliFun_one, Int.fract, ← Int.natCast_floor_eq_floor ht0]
    push_cast
    ring
  have hsum := sum_mul_eq_sub_sub_integral_mul (fun _ => (1 : ℝ)) ha hab hf_diff
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_int)
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  rw [← integral_of_le hab, hsplit, hparts] at hsum
  rw [bernoulliFun_one, bernoulliFun_one, Int.fract, Int.fract,
    ← Int.natCast_floor_eq_floor ha, ← Int.natCast_floor_eq_floor (ha.trans hab)]
  push_cast at hsum ⊢
  linarith

/-- First-order Euler–Maclaurin summation between nonnegative real endpoints.

The sum uses the half-open natural-index interval between the floors of the endpoints. Only
pointwise differentiability and integrability of the derivative are required; continuity of the
derivative is not assumed. The periodic Bernoulli function is `bernoulliFun 1 (Int.fract t)`.
-/
theorem sum_Ioc_floor_eq_eulerMaclaurin_one {f : ℝ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntervalIntegrable (deriv f) volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      bernoulliFun 1 (Int.fract a) • f a - bernoulliFun 1 (Int.fract b) • f b +
      (∫ t in a..b, f t) + ∫ t in a..b, bernoulliFun 1 (Int.fract t) • deriv f t := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro L
  have hD (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x => L (f x)) (L (deriv f t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hf_diff t ht).hasDerivAt
  have hiL : IntervalIntegrable (fun t => L (deriv f t)) volume a b :=
    ⟨L.integrable_comp hf_int.1, L.integrable_comp hf_int.2⟩
  have hiD : IntervalIntegrable (deriv (fun t => L (f t))) volume a b :=
    hiL.congr fun t ht => (hD t ((Set.uIcc_of_le hab) ▸ (Set.uIoc_subset_uIcc ht))).deriv.symm
  have hFcont : ContinuousOn f (Set.uIcc a b) := fun t ht =>
    (hf_diff t ((Set.uIcc_of_le hab) ▸ ht)).continuousAt.continuousWithinAt
  have hB := hf_int.bernoulliFun_fract_smul 1
  have hI : (∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv (fun x => L (f x)) t) =
      L (∫ t in a..b, bernoulliFun 1 (Int.fract t) • deriv f t) := by
    rw [← L.intervalIntegral_comp_comm hB]
    apply integral_congr
    intro t ht
    dsimp only
    rw [(hD t ((Set.uIcc_of_le hab) ▸ ht)).deriv, map_smul, smul_eq_mul]
  have h := sum_Ioc_floor_eq_eulerMaclaurin_one_real ha hab
    (fun t ht => (hD t ht).differentiableAt) hiD
  rw [hI, L.intervalIntegral_comp_comm hFcont.intervalIntegrable] at h
  simpa only [map_sum, map_add, map_sub, map_smul, smul_eq_mul] using h

end TauCeti
