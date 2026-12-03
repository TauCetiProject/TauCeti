/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.NumberTheory.Bernoulli.Polynomials

/-!
# Inversion of polylogarithms

This file relates `Li_n(z)` and `Li_n(1/z)` in every integer weight.

In nonpositive integer weight `n ≤ 0`, the polylogarithm `Li_n(z)` satisfies the rational
inversion relation
`polylog n z + (-1) ^ n * polylog n z⁻¹ = -1` when `n = 0` (`z ∉ {0, 1}`), and `= 0` when `n < 0`
(`z ≠ 1`).

In weight zero this is the elementary identity `z / (1 - z) + z⁻¹ / (1 - z⁻¹) = -1` for
`z ∉ {0, 1}`, matching the Bernoulli-polynomial inversion formula for `n ≥ 1` at `B_0 = 1`.
Because the Euler differential operator `z ↦ z * deriv · z` anticommutes with `z ↦ z⁻¹`
(`mul_deriv_polylog_neg_nat_comp_inv`) and kills the constant `-1`, induction on `-n` shows that
`polylog n z + (-1) ^ n * polylog n z⁻¹ = 0` in every strictly negative weight `n < 0` for all
`z ≠ 1` (including `z = 0`, where `0⁻¹ = 0` and `polylog n 0 = 0`).

In natural weight `n`, Bernoulli inversion holds for every `z ∉ [0, 1]`:
`Li_n(z) + (-1) ^ n * Li_n(1/z) = -(2πi) ^ n / n! * B_n(1/2 + Log(-z) / (2πi))`,
with Mathlib's principal logarithm and Bernoulli polynomials (`B_1(x) = x - 1/2`). Off `[0, ∞)`
it follows by induction on `n`: weight zero is the rational identity above (`B_0 = 1`), the Euler
recursion `z * Li_{n+1}'(z) = Li_n(z)` and `B_{n+1}' = (n + 1) B_n` show that both sides have the
same derivative in each positive weight, and the constant is fixed at `z = -1`, where the identity
reduces to the midpoint value `B_n(1/2) = (2^{1-n} - 1) B_n` and Euler's evaluation of `ζ(2k)`.
On the cut `(1, ∞)` every term is the limit from the lower half-plane, so the identity extends
there. On `(0, 1)` it fails in every positive weight `n ≥ 1`, since `Li_n(1/z)` takes its lower
boundary value on the cut while the right side corresponds to the upper one; in weight zero `Li_0`
is rational, with no cut, and the identity holds for all `z ∉ {0, 1}`.

## Main declarations

* `TauCeti.Polylog.polylog_zero_weight_add_inv`: `polylog 0 z + polylog 0 z⁻¹ = -1` for
  `z ≠ 0` and `z ≠ 1`.
* `TauCeti.Polylog.polylog_add_zpow_mul_inv_of_neg`: `polylog n z + (-1) ^ n * polylog n z⁻¹ = 0`
  for `n < 0` and `z ≠ 1`.
* `TauCeti.Polylog.polylog_inv_of_neg`: `polylog n z⁻¹ = -(-1) ^ n * polylog n z` for `n < 0`
  and `z ≠ 1`.
* `TauCeti.Polylog.polylog_inversion_of_nonpos`, `TauCeti.Polylog.polylog_inv_of_nonpos`: unified
  nonpositive-weight inversion formulas for `n ≤ 0`, `z ≠ 0`, and `z ≠ 1`.
* `TauCeti.Polylog.polylog_neg_one_inv`: weight `-1` is invariant under `z ↦ z⁻¹`.
* `TauCeti.Polylog.polylog_inversion`: Bernoulli inversion in every natural weight for `z ∉ [0, 1]`.
* `TauCeti.Polylog.polylog_inversion_of_neg_mem_slitPlane`: the same identity stated for
  `-z ∈ slitPlane`, that is `z ∉ [0, ∞)`.
* `TauCeti.Polylog.polylog_two_add_polylog_two_inv`: Zagier's weight-two form
  `Li_2(z) + Li_2(1/z) = -π² / 6 - Log(-z)² / 2`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762,
  Astérisque 216 (1993), §1.3, `(5)`, p. 51.
* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics,
  and Geometry II (2007), Part I, §2, p. 8.
-/

public section

namespace TauCeti.Polylog

/-- In weight zero, `polylog 0 z + polylog 0 z⁻¹ = -1` away from `0` and `1`. -/
theorem polylog_zero_weight_add_inv {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    polylog 0 z + polylog 0 z⁻¹ = -1 := by
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  simp only [polylog_zero_weight]
  field_simp
  ring

/-- Solved-for-`z⁻¹` form of weight-zero inversion away from `0` and `1`. -/
theorem polylog_zero_weight_inv {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    polylog 0 z⁻¹ = -1 - polylog 0 z := by
  linear_combination polylog_zero_weight_add_inv hz0 hz1

/-- Applying the Euler differential operator to `polylog (-r) w + (-1) ^ r * polylog (-r) w⁻¹ = c`
on `{w | w ≠ 0 ∧ w ≠ 1}` kills the constant `c` and flips the sign of the `w⁻¹` term, giving
`polylog (-(r + 1)) z + (-1) ^ (r + 1) * polylog (-(r + 1)) z⁻¹ = 0` for all `z ≠ 1`. -/
private theorem polylog_neg_nat_succ_add_pow_mul_inv_of_eq_const (r : ℕ) (c : ℂ)
    (h : ∀ {w : ℂ}, w ≠ 0 → w ≠ 1 →
      polylog (-(r : ℤ)) w + (-1 : ℂ) ^ r * polylog (-(r : ℤ)) w⁻¹ = c)
    {z : ℂ} (hz1 : z ≠ 1) :
    polylog (-((r + 1 : ℕ) : ℤ)) z + (-1 : ℂ) ^ (r + 1) * polylog (-((r + 1 : ℕ) : ℤ)) z⁻¹ = 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hU : IsOpen {w : ℂ | w ≠ 0 ∧ w ≠ 1} := isOpen_ne.inter isOpen_ne
    have heq :
        (fun w : ℂ => polylog (-(r : ℤ)) w + (-1 : ℂ) ^ r * polylog (-(r : ℤ)) w⁻¹) =ᶠ[nhds z]
          fun _ : ℂ => c :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨hz0, hz1⟩) fun _ hw => h hw.1 hw.2
    have hderiv := congrArg (z * ·) heq.deriv_eq
    have hdiff1 : DifferentiableAt ℂ (polylog (-(r : ℤ))) z :=
      (analyticAt_polylog_neg_nat r hz1).differentiableAt
    have hdiff2 : DifferentiableAt ℂ (fun w : ℂ => polylog (-(r : ℤ)) w⁻¹) z := by
      simpa only [Function.comp_def] using
        (analyticAt_polylog_neg_nat r (inv_ne_one.mpr hz1)).differentiableAt.comp z
          (differentiableAt_inv hz0)
    rw [deriv_const, mul_zero, deriv_fun_add hdiff1 (hdiff2.const_mul _),
      deriv_const_mul _ hdiff2] at hderiv
    have h1 := polylog_neg_nat_succ r z
    have h2 := mul_deriv_polylog_neg_nat_comp_inv r hz1
    linear_combination (norm := (rw [pow_succ]; ring)) h1 + hderiv - (-1 : ℂ) ^ r * h2

/-- In strictly negative weights `-(r + 1)`, `polylog (-(r + 1)) z + (-1) ^ (r + 1) *
polylog (-(r + 1)) z⁻¹ = 0` for every `z ≠ 1` (including `z = 0`). -/
private theorem polylog_neg_nat_succ_add_pow_mul_inv (r : ℕ) {z : ℂ} (hz1 : z ≠ 1) :
    polylog (-((r + 1 : ℕ) : ℤ)) z + (-1 : ℂ) ^ (r + 1) * polylog (-((r + 1 : ℕ) : ℤ)) z⁻¹ = 0 := by
  induction r generalizing z with
  | zero =>
    exact polylog_neg_nat_succ_add_pow_mul_inv_of_eq_const 0 (-1)
      (fun hw0 hw1 => by simpa using polylog_zero_weight_add_inv hw0 hw1) hz1
  | succ r ih =>
    exact polylog_neg_nat_succ_add_pow_mul_inv_of_eq_const (r + 1) 0 (fun _ hw1 => ih hw1) hz1

/-- In strictly negative integer weight `n < 0`, `polylog n z + (-1) ^ n * polylog n z⁻¹ = 0` for
every `z ≠ 1` (including `z = 0`). -/
theorem polylog_add_zpow_mul_inv_of_neg {n : ℤ} (hn : n < 0) {z : ℂ} (hz1 : z ≠ 1) :
    polylog n z + (-1 : ℂ) ^ n * polylog n z⁻¹ = 0 := by
  lift -n - 1 to ℕ using (by omega) with r hr
  obtain rfl : n = -((r + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  have hsign : (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (r + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hsign]
  exact polylog_neg_nat_succ_add_pow_mul_inv r hz1

/-- Solved-for-`z⁻¹` form of inversion in strictly negative weight `n < 0` away from `z = 1`. -/
theorem polylog_inv_of_neg {n : ℤ} (hn : n < 0) {z : ℂ} (hz1 : z ≠ 1) :
    polylog n z⁻¹ = -(-1 : ℂ) ^ n * polylog n z := by
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_zpow]
    norm_num
  have h := congrArg ((-1 : ℂ) ^ n * ·) (polylog_add_zpow_mul_inv_of_neg hn hz1)
  rw [mul_zero, mul_add, ← mul_assoc, hsq, one_mul] at h
  linear_combination h

/-- Inversion in nonpositive weight: for `n ≤ 0` and `z ∉ {0, 1}`, the combination
`polylog n z + (-1) ^ n * polylog n z⁻¹` is `-1` in weight zero and `0` below. -/
theorem polylog_inversion_of_nonpos (n : ℤ) (hn : n ≤ 0) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    polylog n z + (-1 : ℂ) ^ n * polylog n z⁻¹ = if n = 0 then -1 else 0 := by
  rcases hn.eq_or_lt with rfl | hn'
  · simpa using polylog_zero_weight_add_inv hz0 hz1
  · simp only [hn'.ne, ↓reduceIte]
    exact polylog_add_zpow_mul_inv_of_neg hn' hz1

/-- Solved-for-`z⁻¹` form of nonpositive-weight inversion away from `0` and `1`. -/
theorem polylog_inv_of_nonpos {n : ℤ} (hn : n ≤ 0) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    polylog n z⁻¹ = (if n = 0 then -1 else 0) - (-1 : ℂ) ^ n * polylog n z := by
  rcases hn.eq_or_lt with rfl | hn'
  · simpa using polylog_zero_weight_inv hz0 hz1
  · simp only [hn'.ne, ↓reduceIte, zero_sub, ← neg_mul]
    exact polylog_inv_of_neg hn' hz1

/-- Weight `-1` is invariant under `z ↦ z⁻¹`. -/
theorem polylog_neg_one_inv (z : ℂ) :
    polylog (-1) z⁻¹ = polylog (-1) z := by
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  · simpa using polylog_inv_of_neg (n := -1) (by omega) hz1

-- Weight-zero inversion at `z = 2`, `z = I`, and `z = -3` gives `-1`.
example : polylog 0 (2 : ℂ) + polylog 0 (2 : ℂ)⁻¹ = -1 ∧
    polylog 0 Complex.I + polylog 0 Complex.I⁻¹ = -1 ∧
    polylog 0 (-3 : ℂ) + polylog 0 (-3 : ℂ)⁻¹ = -1 :=
  ⟨polylog_zero_weight_add_inv (by norm_num) (by norm_num),
    polylog_zero_weight_add_inv Complex.I_ne_zero (by
      intro h
      have := congrArg Complex.im h
      norm_num at this),
    polylog_zero_weight_add_inv (by norm_num) (by norm_num)⟩

-- Neither `z ≠ 0` nor `z ≠ 1` can be omitted from `polylog_inversion_of_nonpos` in weight zero.
example : polylog 0 (0 : ℂ) + (-1 : ℂ) ^ (0 : ℤ) * polylog 0 (0 : ℂ)⁻¹ ≠ -1 ∧
    polylog 0 (1 : ℂ) + (-1 : ℂ) ^ (0 : ℤ) * polylog 0 (1 : ℂ)⁻¹ ≠ -1 := by
  norm_num [polylog_zero_weight]

section Bernoulli

open Complex Filter
open scoped Nat Real Topology

/-- Bernoulli inversion at `z = -1`, where `Log(-z) = 0`: both sides vanish in odd weight, and in
even weight `n = 2k` the evaluation `Bₙ(1/2) = (2^{1-n} - 1) Bₙ` and Euler's value of `ζ(2k)`
make the two sides agree. -/
private theorem polylog_inversion_neg_one {n : ℕ} (hn : n ≠ 0) :
    polylog n (-1) + (-1 : ℂ) ^ n * polylog n (-1)⁻¹ =
      -(2 * π * I) ^ n / (n ! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-(-1)) / (2 * π * I)) (Polynomial.bernoulli n) := by
  have harg : (1 / 2 : ℂ) + log (-(-1)) / (2 * π * I) = algebraMap ℚ ℂ 2⁻¹ := by simp
  rw [harg, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, inv_neg, inv_one]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · rw [← two_mul] at hn ⊢
    have hk : k ≠ 0 := by omega
    have hζ := polylog_neg_one_eq_mul_riemannZeta (n := ((2 * k : ℕ) : ℤ)) (by omega)
    have hcast : (((2 * k : ℕ) : ℤ) : ℂ) = 2 * (k : ℂ) := by push_cast; ring
    rw [hcast, riemannZeta_two_mul_nat hk] at hζ
    have hzpow : (2 : ℂ) ^ (1 - ((2 * k : ℕ) : ℤ)) = 2 / 2 ^ (2 * k) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
    have hpow : (2 : ℂ) ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hI : (2 * π * I : ℂ) ^ (2 * k) = (-1) ^ k * 2 ^ (2 * k) * (π : ℂ) ^ (2 * k) := by
      rw [mul_pow, mul_pow, pow_mul I, I_sq]
      ring
    rw [hzpow] at hζ
    rw [hζ, Even.neg_one_pow ⟨k, two_mul k⟩, bernoulli_eval_inv_two, hI]
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_one, eq_ratCast]
    rw [hpow]
    have hfact : ((2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℂ) ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
    ring
  · rw [hodd.neg_one_pow, bernoulli_eval_inv_two_eq_zero_of_odd hodd]
    simp

/-- Derivative of the Bernoulli side of inversion: off `[0, ∞)` its derivative in weight `n + 1`
is its weight-`n` value divided by `z`. -/
private theorem hasDerivAt_bernoulli_log_neg (n : ℕ) {z : ℂ} (hz : -z ∈ slitPlane) :
    HasDerivAt (fun w ↦ -(2 * π * I) ^ (n + 1) / ((n + 1)! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-w) / (2 * π * I)) (Polynomial.bernoulli (n + 1)))
      (-(2 * π * I) ^ n / (n ! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-z) / (2 * π * I)) (Polynomial.bernoulli n) / z) z := by
  have hz0 : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have hlog : HasDerivAt (fun w ↦ 1 / 2 + log (-w) / (2 * π * I)) (z⁻¹ / (2 * π * I)) z := by
    have h := (((hasDerivAt_log hz).comp z (hasDerivAt_neg z)).div_const (2 * π * I)).const_add
      (1 / 2 : ℂ)
    refine h.congr_deriv ?_
    rw [inv_neg]
    ring
  have h := ((Polynomial.hasDerivAt_aeval (Polynomial.bernoulli (n + 1)) _).comp z hlog).const_mul
    (-(2 * π * I) ^ (n + 1) / ((n + 1)! : ℂ))
  refine h.congr_deriv ?_
  rw [Polynomial.derivative_bernoulli_add_one, map_mul, map_add, map_natCast, map_one,
    Nat.factorial_succ]
  have hfact : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Derivative of the polylogarithm side of inversion: off `[0, ∞)` the Euler recursion at `z`
and at `z⁻¹` gives derivative `(Liₙ(z) + (-1)ⁿ Liₙ(z⁻¹)) / z` in weight `n + 1`. -/
private theorem hasDerivAt_polylog_add_neg_one_pow_mul_polylog_inv (n : ℕ) {z : ℂ}
    (hz : -z ∈ slitPlane) :
    HasDerivAt (fun w ↦ polylog (n + 1 : ℕ) w + (-1 : ℂ) ^ (n + 1) * polylog (n + 1 : ℕ) w⁻¹)
      ((polylog n z + (-1 : ℂ) ^ n * polylog n z⁻¹) / z) z := by
  have hz0 : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have h1 : 1 - z ∈ slitPlane := by
    simpa [sub_eq_add_neg] using ofReal_add_mem_slitPlane hz zero_le_one
  have h2 : 1 - z⁻¹ ∈ slitPlane := by
    rw [one_sub_inv_mem_slitPlane_iff]
    rintro ⟨t, ht, rfl⟩
    simp [mem_slitPlane_iff] at hz
    linarith [ht.1]
  have hw : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
  have hd1 := hasDerivAt_polylog ((n + 1 : ℕ) : ℤ) h1 hz0
  have hd2 := (hasDerivAt_polylog ((n + 1 : ℕ) : ℤ) h2 (inv_ne_zero hz0)).comp z
    (hasDerivAt_inv hz0)
  rw [hw] at hd1 hd2
  refine (hd1.add (hd2.const_mul ((-1 : ℂ) ^ (n + 1)))).congr_deriv ?_
  field_simp
  ring

/-- **Bernoulli inversion** off the closed positive real axis: for every natural weight `n` and
every `z ∉ [0, ∞)` (that is, `-z ∈ slitPlane`),
`Liₙ(z) + (-1)ⁿ Liₙ(1/z) = -(2πi)ⁿ / n! · Bₙ(1/2 + Log(-z) / (2πi))`.
In weight zero this is `Li₀(z) + Li₀(1/z) = -1`, since `B₀ = 1`. -/
theorem polylog_inversion_of_neg_mem_slitPlane (n : ℕ) {z : ℂ} (hz : -z ∈ slitPlane) :
    polylog n z + (-1 : ℂ) ^ n * polylog n z⁻¹ =
      -(2 * π * I) ^ n / (n ! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-z) / (2 * π * I)) (Polynomial.bernoulli n) := by
  induction n generalizing z with
  | zero =>
    have hz0 : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
    have hz1 : z ≠ 1 := by
      rintro rfl
      simp [mem_slitPlane_iff] at hz
      linarith
    simpa using polylog_zero_weight_add_inv hz0 hz1
  | succ n ih =>
    have hDo : IsOpen {w : ℂ | -w ∈ slitPlane} := isOpen_slitPlane.preimage continuous_neg
    have hDc : IsPreconnected {w : ℂ | -w ∈ slitPlane} := by
      have hstar : StarConvex ℝ (-1 : ℂ) {w : ℂ | -w ∈ slitPlane} := fun y hy a b ha hb hab ↦ by
        rw [Set.mem_ofPred_eq]
        convert starConvex_one_slitPlane hy ha hb hab using 1
        module
      exact (hstar.isPathConnected (by simp)).isConnected.isPreconnected
    refine hDo.eqOn_of_deriv_eq hDc
      (fun w hw ↦ (hasDerivAt_polylog_add_neg_one_pow_mul_polylog_inv n hw).differentiableAt
        |>.differentiableWithinAt)
      (fun w hw ↦ (hasDerivAt_bernoulli_log_neg n hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ ?_) (x := -1) (by simp) (polylog_inversion_neg_one n.succ_ne_zero) hz
    rw [(hasDerivAt_polylog_add_neg_one_pow_mul_polylog_inv n hw).deriv,
      (hasDerivAt_bernoulli_log_neg n hw).deriv, ih hw]

/-- **Bernoulli inversion** on the cut `(1, ∞)`: both sides are limits from the lower half-plane,
`Liₙ(x)` by the lower boundary convention and `Log(-x)` because the argument of a negative real
is `π`. -/
private theorem polylog_inversion_ofReal_of_one_lt (n : ℕ) {x : ℝ} (hx : 1 < x) :
    polylog n x + (-1 : ℂ) ^ n * polylog n (x : ℂ)⁻¹ =
      -(2 * π * I) ^ n / (n ! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-x) / (2 * π * I)) (Polynomial.bernoulli n) := by
  have hc : Tendsto (fun t : ℝ ↦ (x : ℂ) - t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcont : Continuous fun t : ℝ ↦ (x : ℂ) - t * I := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
  have hinv : (x : ℂ)⁻¹ = ((x⁻¹ : ℝ) : ℂ) := (ofReal_inv x).symm
  have h1 := tendsto_polylog_sub_mul_I_nhdsGT_zero n (Or.inl hx.ne')
  have h2 : Tendsto (fun t : ℝ ↦ polylog n ((x : ℂ) - t * I)⁻¹) (𝓝[>] 0)
      (𝓝 (polylog n (x : ℂ)⁻¹)) := by
    refine ((continuousAt_polylog (Or.inl ?_) (Or.inr (Or.inr ?_))).tendsto.comp
      ((continuousAt_inv₀ ?_).tendsto.comp hc))
    · rw [hinv, Ne, ofReal_eq_one, inv_eq_one]
      exact hx.ne'
    · rw [hinv, ofReal_re]
      exact inv_le_one_of_one_le₀ hx.le
    · exact ofReal_ne_zero.mpr (by positivity)
  have h3 : Tendsto (fun t : ℝ ↦ log (-((x : ℂ) - t * I))) (𝓝[>] 0) (𝓝 (log (-x))) := by
    refine (continuousWithinAt_log_of_re_neg_of_im_zero (by simp; linarith) (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto _).comp hc, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using le_of_lt ht
  have hG := (((Polynomial.continuous_aeval (Polynomial.bernoulli n)).tendsto _).comp
    ((h3.div_const (2 * π * I)).const_add (1 / 2))).const_mul (-(2 * π * I) ^ n / (n ! : ℂ))
  refine tendsto_nhds_unique_of_eventuallyEq (h1.add (h2.const_mul ((-1 : ℂ) ^ n))) hG ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine polylog_inversion_of_neg_mem_slitPlane n (mem_slitPlane_iff.mpr (Or.inr ?_))
  simpa using ht.ne'

/-- **Bernoulli inversion** of the principal polylogarithm: for every natural weight `n` and every
`z ∉ [0, 1]`,
`Liₙ(z) + (-1)ⁿ Liₙ(1/z) = -(2πi)ⁿ / n! · Bₙ(1/2 + Log(-z) / (2πi))`,
with Mathlib's principal logarithm and Bernoulli polynomials (`B₁(x) = x - 1/2`). On `(1, ∞)` both
sides are lower boundary values. In positive weight `n ≥ 1` the interval `[0, 1]` must be
excluded: on `(0, 1)` the left side uses the lower value of `Liₙ(1/z)` on the cut while the right
side corresponds to the upper one, and the identity fails there (in weight one at `z = 1/2`, for
instance). In weight zero it holds for all `z ∉ {0, 1}` (`polylog_zero_weight_add_inv`). -/
theorem polylog_inversion (n : ℕ) {z : ℂ} (hz : ¬(z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)) :
    polylog n z + (-1 : ℂ) ^ n * polylog n z⁻¹ =
      -(2 * π * I) ^ n / (n ! : ℂ) *
        Polynomial.aeval (1 / 2 + log (-z) / (2 * π * I)) (Polynomial.bernoulli n) := by
  by_cases h : -z ∈ slitPlane
  · exact polylog_inversion_of_neg_mem_slitPlane n h
  · have h' : 0 ≤ z.re ∧ z.im = 0 := by
      simpa [mem_slitPlane_iff] using h
    have hx : 1 < z.re := by
      by_contra hle
      exact hz ⟨h'.2, h'.1, not_lt.mp hle⟩
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h'.2])
    rw [hz']
    exact polylog_inversion_ofReal_of_one_lt n hx

/-- Weight-two inversion in Zagier's form: for `z ∉ [0, 1]`,
`Li₂(z) + Li₂(1/z) = -π²/6 - Log(-z)² / 2`. -/
theorem polylog_two_add_polylog_two_inv {z : ℂ} (hz : ¬(z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)) :
    polylog 2 z + polylog 2 z⁻¹ = -((π : ℂ) ^ 2 / 6) - log (-z) ^ 2 / 2 := by
  -- The second Bernoulli polynomial is `B₂ = X² - X + 1/6`.
  have hB2 : Polynomial.bernoulli 2 = .X ^ 2 - .X + .C 6⁻¹ := by
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.monomial_one_one_eq_X]
    ring
  have h := polylog_inversion 2 hz
  simp only [hB2, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_ratCast] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  linear_combination (norm := skip) h
  field_simp
  linear_combination 4 * (π : ℂ) ^ 2 * I_sq

-- The interval `[0, 1]` cannot be dropped from `polylog_inversion`: in weight one at `z = 1/2`
-- the left side is `log 2 + πi` while the right side is `log 2 - πi`.
example : polylog 1 (1 / 2 : ℂ) + (-1 : ℂ) ^ 1 * polylog 1 (1 / 2 : ℂ)⁻¹ ≠
    -(2 * π * I) ^ 1 / ((1 : ℕ)! : ℂ) *
      Polynomial.aeval (1 / 2 + log (-(1 / 2 : ℂ)) / (2 * π * I)) (Polynomial.bernoulli 1) := by
  have h1 : (1 - 1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h2 : (1 - (1 / 2 : ℂ)⁻¹ : ℂ) = (1 : ℝ) * (-1 : ℂ) := by norm_num
  have h3 : (-(1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) * (-1 : ℂ) := by norm_num
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [polylog_one, Polynomial.bernoulli_one, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, eq_ratCast]
  rw [h1, h2, h3, log_ofReal_mul (by norm_num) (by norm_num),
    log_ofReal_mul (by norm_num) (by norm_num), log_neg_one, ← ofReal_log (by norm_num)]
  intro h
  field_simp at h
  have := congrArg im h
  simp at this
  linarith [Real.pi_pos]

end Bernoulli

end TauCeti.Polylog
