/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Gaussian lattice sums

This file defines the Gaussian lattice sum
`Z(c, s) = ∑ n : ℤ, exp (-(n - c) ^ 2 / (2 * s ^ 2))`
and develops its elementary theory for a centre `c : ℝ` and a nonzero width `s : ℝ`.

The sum `Z(c, s)` is the normalizing constant of the discrete Gaussian law on `ℤ` with centre `c`
and width `s`, whose masses are `exp (-(n - c) ^ 2 / (2 * s ^ 2)) / Z(c, s)`. The moments of that
law are polynomially weighted lattice sums, and are obtained by differentiating `Z(c, s)` in the
centre `c`.

## Main declarations

* `Real.gaussianLatticeSum` — the Gaussian lattice sum `Z(c, s)`.
* `Real.hasSumUniformlyOn_gaussianLatticeSum` and
  `Real.hasSumLocallyUniformly_gaussianLatticeSum` — uniform convergence of the direct series on
  bounded sets of centres, and locally uniform convergence.
* `Real.hasSum_gaussianLatticeSum` and `Real.gaussianLatticeSum_pos` — convergence and positivity
  for `s ≠ 0`; `Real.gaussianLatticeSum_zero_right` records the totalized value `0` at `s = 0`.
* `Real.gaussianLatticeSum_zero_left_le` — the upper bound `Z(0, s) ≤ 1 + √(2π) |s|`; in the form
  `Real.sum_exp_neg_mul_int_sq_le`, every finite sum of the weights `exp (-t n²)`, `t > 0`, is at
  most `1 + √(π / t)`.
* `Real.summable_pow_mul_exp_neg_sub_sq` — convergence of the lattice sums with polynomial weights;
  `Real.summable_abs_pow_mul_exp_neg_sub_sq_div` is the absolute version for any positive
  denominator, as used for domination arguments.
* `Real.summable_exp_neg_mul_sq_sub_mul_abs` — summability of the shifted Gaussian
  `exp(−π(c (k + a)² − 2S|k + a|))` over `ℤ` for `c > 0`, as used for theta series with real
  characteristics.
* `Real.gaussianLatticeSum_add_intCast`, `Real.gaussianLatticeSum_periodic`,
  `Real.gaussianLatticeSum_neg_left` and `Real.gaussianLatticeSum_intCast_sub` — invariance under
  integer translations and reflections of the centre.
* `Real.gaussianLatticeSum_eq_jacobiTheta₂` — the expression
  `Z(c, s) = exp (-c ^ 2 / (2 * s ^ 2)) * Re (θ(-i c / (2π s ^ 2), i / (2π s ^ 2)))`
  through Mathlib's two-variable Jacobi theta function `jacobiTheta₂`.
* `Real.hasDerivAt_tsum_pow_mul_exp_neg_sub_sq` and `Real.hasDerivAt_gaussianLatticeSum` —
  termwise differentiation in the centre of the lattice sums with weight `n ^ k`.
* `Real.contDiff_gaussianLatticeSum` — analyticity in the centre, including width zero.
* `Real.contDiffAt_gaussianLatticeSum` and `Real.contDiffOn_gaussianLatticeSum` — joint real
  analyticity in the centre and width on `s ≠ 0`, so mixed parameter derivatives exist to every
  order.
* `Real.continuousAt_gaussianLatticeSum` and `Real.measurable_gaussianLatticeSum` — joint
  continuity on `s ≠ 0` and joint measurability.

`Real.summable_exp_neg_mul_sq_sub_mul_abs` is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), `DLMF/RiemannTheta/Basic/Convergence.lean`.

## References

* C. L. Canonne, G. Kamath and T. Steinke, *The Discrete Gaussian for Differential Privacy*,
  2020, arXiv:2004.00010.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Real

/-- The **Gaussian lattice sum** `Z(c, s) = ∑ n : ℤ, exp (-(n - c) ^ 2 / (2 * s ^ 2))` with centre
`c` and width `s`.

The series converges exactly when `s ≠ 0`; at `s = 0` every term is `1`, so the totalized sum is
`0` (see `Real.gaussianLatticeSum_zero_right`). -/
def gaussianLatticeSum (c s : ℝ) : ℝ :=
  ∑' n : ℤ, rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2))

theorem gaussianLatticeSum_def (c s : ℝ) :
    gaussianLatticeSum c s = ∑' n : ℤ, rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)) :=
  (rfl)

/-- Gaussian lattice sums with absolute polynomial weights converge, by comparison with the
bound used for the terms of `jacobiTheta₂`. -/
theorem summable_abs_pow_mul_exp_neg_sub_sq_div (k : ℕ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    Summable fun n : ℤ => |(n : ℝ)| ^ k * rexp (-((n : ℝ) - c) ^ 2 / b) := by
  have hT : 0 < (1 / b) / π := div_pos (one_div_pos.2 hb) pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound ((1 / b) * |c| / π) hT k).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  rw [Int.cast_abs]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have hnc : (n : ℝ) * c ≤ |(n : ℝ)| * |c| := (le_abs_self _).trans (abs_mul _ _).le
  have hπ : π ≠ 0 := pi_ne_zero
  rw [div_eq_mul_one_div]
  field_simp
  nlinarith [sq_nonneg c, one_div_pos.2 hb]

/-- The shifted Gaussian `k ↦ exp(−π(c (k + a)² − 2S|k + a|))` is summable over `ℤ` for every
`c > 0` and every real `S`: completing the square on each sign of `k + a` bounds it by a constant
times the sum of two Gaussians centred at `−a ± S / c`. -/
theorem summable_exp_neg_mul_sq_sub_mul_abs {c : ℝ} (hc : 0 < c) (S a : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) := by
  have hb : 0 < (π * c)⁻¹ := inv_pos.2 (mul_pos Real.pi_pos hc)
  have hsum (t : ℝ) : Summable fun k : ℤ ↦ Real.exp (-((k : ℝ) - t) ^ 2 / (π * c)⁻¹) := by
    simpa using summable_abs_pow_mul_exp_neg_sub_sq_div 0 t hb
  refine (((hsum (-a + S / c)).add (hsum (-a + -S / c))).mul_left
    (Real.exp (π * S ^ 2 / c))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  -- Completing the square: `s` is `S` or `-S`, according to the sign of `k + a`.
  have hsq (s : ℝ) (hs : S * |(k : ℝ) + a| = s * (k + a)) (hs2 : s ^ 2 = S ^ 2) :
      Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) =
        Real.exp (π * S ^ 2 / c) * Real.exp (-((k : ℝ) - (-a + s / c)) ^ 2 / (π * c)⁻¹) := by
    rw [← Real.exp_add, mul_assoc 2, hs, ← hs2]
    congr 1
    field_simp
    ring
  rcases le_total 0 ((k : ℝ) + a) with h | h
  · rw [hsq S (by rw [abs_of_nonneg h]) rfl]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [hsq (-S) (by rw [abs_of_nonpos h, mul_neg, neg_mul]) (neg_sq S)]
    gcongr
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Gaussian lattice sums with polynomial weights `n ^ k` converge for every nonzero width. -/
theorem summable_pow_mul_exp_neg_sub_sq (k : ℕ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Summable fun n : ℤ => (n : ℝ) ^ k * rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)) :=
  (summable_abs_pow_mul_exp_neg_sub_sq_div k c
    (mul_pos two_pos (sq_pos_of_ne_zero hs))).of_norm_bounded fun n => by
    rw [norm_mul, norm_pow, norm_eq_abs, norm_of_nonneg (exp_nonneg _)]

/-- For a nonzero width, the Gaussian lattice series converges to `gaussianLatticeSum c s`. -/
theorem hasSum_gaussianLatticeSum (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasSum (fun n : ℤ => rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2))) (gaussianLatticeSum c s) := by
  simpa [gaussianLatticeSum_def] using (summable_pow_mul_exp_neg_sub_sq 0 c hs).hasSum

/-- A wider Gaussian bounds lattice terms uniformly over centres within distance `R` of `c`. -/
private theorem exp_neg_sub_sq_le (n : ℤ) {c s x R : ℝ} (hs : s ≠ 0)
    (hx : |x - c| ≤ R) :
    rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)) ≤
      rexp (R ^ 2 / (2 * s ^ 2)) * rexp (-((n : ℝ) - c) ^ 2 / (4 * s ^ 2)) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hx2 : (x - c) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (x - c)) ((abs_nonneg _).trans hx)).mpr hx
  have hquad : ((n : ℝ) - c) ^ 2 ≤ 2 * ((n : ℝ) - x) ^ 2 + 2 * R ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 2 * x + c)]
  rw [← exp_add, exp_le_exp]
  calc
    -((n : ℝ) - x) ^ 2 / (2 * s ^ 2) =
        (-2 * ((n : ℝ) - x) ^ 2) / (4 * s ^ 2) := by ring
    _ ≤ (2 * R ^ 2 - ((n : ℝ) - c) ^ 2) / (4 * s ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos four_pos hs2).le
    _ = _ := by ring

/-- The direct Gaussian lattice series converges uniformly in the centre on every bounded set,
for each nonzero width. -/
theorem hasSumUniformlyOn_gaussianLatticeSum {s : ℝ} (hs : s ≠ 0)
    {S : Set ℝ} (hS : Bornology.IsBounded S) :
    HasSumUniformlyOn
      (fun n : ℤ => fun c : ℝ => rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)))
      (fun c => gaussianLatticeSum c s) S := by
  obtain ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  -- A wider Gaussian supplies a summable majorant for every centre in S.
  have hu : Summable fun n : ℤ =>
      rexp (R ^ 2 / (2 * s ^ 2)) * rexp (-(n : ℝ) ^ 2 / (4 * s ^ 2)) := by
    simpa using (summable_abs_pow_mul_exp_neg_sub_sq_div 0 0
      (mul_pos four_pos hs2)).mul_left (rexp (R ^ 2 / (2 * s ^ 2)))
  simp_rw [gaussianLatticeSum_def]
  refine .of_norm_le_summable hu fun n c hc => ?_
  rw [norm_of_nonneg (exp_nonneg _)]
  simpa only [sub_zero] using
    exp_neg_sub_sq_le n hs (c := 0) (by simpa only [sub_zero, norm_eq_abs] using hR c hc)

/-- The direct Gaussian lattice series converges locally uniformly in the centre for every
nonzero width. In particular, its partial sums converge uniformly on compact intervals. -/
theorem hasSumLocallyUniformly_gaussianLatticeSum {s : ℝ} (hs : s ≠ 0) :
    HasSumLocallyUniformly
      (fun n : ℤ => fun c : ℝ => rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)))
      (fun c => gaussianLatticeSum c s) := by
  exact hasSumLocallyUniformly_of_forall_compact fun _ hK =>
    hasSumUniformlyOn_gaussianLatticeSum hs hK.isBounded

/-- At width zero every term of the Gaussian lattice series is `1`, so the totalized sum is `0`. -/
@[simp]
theorem gaussianLatticeSum_zero_right (c : ℝ) : gaussianLatticeSum c 0 = 0 := by
  simp [gaussianLatticeSum_def]

/-- For a nonzero width the Gaussian lattice sum is positive. -/
theorem gaussianLatticeSum_pos (c : ℝ) {s : ℝ} (hs : s ≠ 0) : 0 < gaussianLatticeSum c s :=
  (hasSum_gaussianLatticeSum c hs).summable.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

/-- The centred Gaussian lattice sum exceeds its zero term by at most the Gaussian integral:
`Z(0, s) ≤ 1 + √(2π) |s|`. -/
theorem gaussianLatticeSum_zero_left_le (s : ℝ) :
    gaussianLatticeSum 0 s ≤ 1 + √(2 * π) * |s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨b, hbs⟩ : ∃ b : ℝ, b = 1 / (2 * s ^ 2) := ⟨_, rfl⟩
  have hb : 0 < b := hbs ▸ by positivity
  have hsum : HasSum (fun n : ℤ => rexp (-b * (n : ℝ) ^ 2)) (gaussianLatticeSum 0 s) := by
    convert hasSum_gaussianLatticeSum 0 hs using 1
    funext n
    rw [sub_zero, hbs]
    congr 1
    ring
  have heven : (fun n : ℤ => rexp (-b * (n : ℝ) ^ 2)).Even := fun n => by simp
  have hanti : AntitoneOn (fun x : ℝ => rexp (-b * x ^ 2)) (Ici 0) := fun x hx y _ hxy =>
    exp_le_exp.2 <| by
      simpa only [neg_mul, neg_le_neg_iff] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mem_Ici.1 hx) hxy 2) hb.le
  have hπb : π / b = 2 * π * s ^ 2 := by
    rw [hbs]
    field_simp
  have hint : ∫ x in Ioi (0 : ℝ), rexp (-b * x ^ 2) = √(2 * π) * |s| / 2 := by
    rw [integral_gaussian_Ioi, hπb, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have htail := AntitoneOn.tsum_add_one_le_integral hanti
    (integrable_exp_neg_mul_sq hb).integrableOn fun _ _ => (exp_pos _).le
  rw [hint] at htail
  rw [← hsum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum.summable,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => rexp (-b * ((n : ℤ) : ℝ) ^ 2))]
  push_cast at htail ⊢
  rw [two_nsmul, zero_pow two_ne_zero, mul_zero, exp_zero]
  linarith

/-- For `t > 0`, every finite sum of the Gaussian weights `exp (-t n²)` over integers `n` is at most
`1 + √(π / t)`. -/
theorem sum_exp_neg_mul_int_sq_le {t : ℝ} (ht : 0 < t) (s : Finset ℤ) :
    ∑ n ∈ s, rexp (-t * (n : ℝ) ^ 2) ≤ 1 + √(π / t) := by
  -- These are the terms of the centred lattice sum of width `σ = √(1 / (2t))`.
  set σ := √(1 / (2 * t))
  have hσ : 0 < σ := by positivity
  have hσsq : 2 * σ ^ 2 = 1 / t := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  calc
    _ = ∑ n ∈ s, rexp (-((n : ℝ) - 0) ^ 2 / (2 * σ ^ 2)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sub_zero, hσsq]
      congr 1
      field_simp
    _ ≤ gaussianLatticeSum 0 σ :=
      sum_le_hasSum _ (fun _ _ => (exp_pos _).le) (hasSum_gaussianLatticeSum 0 hσ.ne')
    _ ≤ 1 + √(2 * π) * |σ| := gaussianLatticeSum_zero_left_le _
    _ = 1 + √(π / t) := by
      rw [abs_of_pos hσ, ← Real.sqrt_mul (by positivity)]
      congr 2
      field_simp

/-- The Gaussian lattice sum depends on the width only through its square. -/
@[simp]
theorem gaussianLatticeSum_neg_right (c s : ℝ) :
    gaussianLatticeSum c (-s) = gaussianLatticeSum c s := by
  simp [gaussianLatticeSum_def]

/-- The Gaussian lattice sum is invariant under integer translations of the centre. -/
@[simp]
theorem gaussianLatticeSum_add_intCast (c : ℝ) (k : ℤ) (s : ℝ) :
    gaussianLatticeSum (c + k) s = gaussianLatticeSum c s := by
  rw [gaussianLatticeSum_def, gaussianLatticeSum_def, ← (Equiv.addRight k).tsum_eq]
  congr! 4
  simp only [Equiv.coe_addRight, Int.cast_add]
  ring

/-- The Gaussian lattice sum is `1`-periodic in the centre. -/
theorem gaussianLatticeSum_periodic (s : ℝ) :
    Function.Periodic (fun c => gaussianLatticeSum c s) 1 := fun c => by
  simpa using gaussianLatticeSum_add_intCast c 1 s

/-- The Gaussian lattice sum is even in the centre. -/
@[simp]
theorem gaussianLatticeSum_neg_left (c s : ℝ) :
    gaussianLatticeSum (-c) s = gaussianLatticeSum c s := by
  rw [gaussianLatticeSum_def, gaussianLatticeSum_def, ← (Equiv.neg ℤ).tsum_eq]
  congr! 4
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- The Gaussian lattice sum is invariant under the reflection `c ↦ k - c` for every integer
`k`. -/
@[simp]
theorem gaussianLatticeSum_intCast_sub (k : ℤ) (c s : ℝ) :
    gaussianLatticeSum (k - c) s = gaussianLatticeSum c s := by
  rw [sub_eq_neg_add, gaussianLatticeSum_add_intCast, gaussianLatticeSum_neg_left]

/-- The terms of `jacobiTheta₂` at `z = -i c / (2π s ^ 2)` and `τ = i / (2π s ^ 2)` are the
terms of the Gaussian lattice series, rescaled by `exp (c ^ 2 / (2 * s ^ 2))`. -/
private theorem jacobiTheta₂_term_eq (n : ℤ) (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    jacobiTheta₂_term n (-I * c / (2 * π * s ^ 2)) (I / (2 * π * s ^ 2)) =
      ((rexp (c ^ 2 / (2 * s ^ 2)) * rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  rw [← exp_add, ofReal_exp, jacobiTheta₂_term]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Theta-function expression of the Gaussian lattice sum**:
`Z(c, s) = exp (-c ^ 2 / (2 * s ^ 2)) * Re (θ(-i c / (2π s ^ 2), i / (2π s ^ 2)))`, where `θ` is
Mathlib's two-variable Jacobi theta function `jacobiTheta₂`.

At `s = 0` both sides vanish. -/
theorem gaussianLatticeSum_eq_jacobiTheta₂ (c s : ℝ) :
    gaussianLatticeSum c s = rexp (-c ^ 2 / (2 * s ^ 2)) *
      (jacobiTheta₂ (-I * c / (2 * π * s ^ 2)) (I / (2 * π * s ^ 2))).re := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [jacobiTheta₂_undef]
  have hθ : jacobiTheta₂ (-I * c / (2 * π * s ^ 2)) (I / (2 * π * s ^ 2)) =
      ((rexp (c ^ 2 / (2 * s ^ 2)) * gaussianLatticeSum c s : ℝ) : ℂ) := by
    rw [jacobiTheta₂, tsum_congr fun n => jacobiTheta₂_term_eq n c hs, ← ofReal_tsum,
      tsum_mul_left, gaussianLatticeSum_def]
  rw [hθ, ofReal_re, ← mul_assoc, ← exp_add]
  simp [neg_div]

/-- The derivative in the centre of a single term `n ^ k * exp (-(n - x) ^ 2 / (2 * s ^ 2))`. -/
private theorem hasDerivAt_pow_mul_exp_neg_sub_sq (k : ℕ) (n : ℤ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => (n : ℝ) ^ k * rexp (-((n : ℝ) - y) ^ 2 / (2 * s ^ 2)))
      ((n : ℝ) ^ k * (((n : ℝ) - x) / s ^ 2 * rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)))) x := by
  refine (((((hasDerivAt_id x).const_sub (n : ℝ)).pow 2).neg.div_const (2 * s ^ 2)).exp.const_mul
    ((n : ℝ) ^ k)).congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

/-- Near `c`, the termwise derivatives of the weighted lattice series are dominated by a
summable sequence independent of the point. -/
private theorem norm_deriv_pow_mul_exp_neg_sub_sq_le (k : ℕ) (n : ℤ) {c s x : ℝ} (hs : s ≠ 0)
    (hx : x ∈ Ioo (c - 1) (c + 1)) :
    ‖(n : ℝ) ^ k * (((n : ℝ) - x) / s ^ 2 * rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)))‖ ≤
      (|(n : ℝ)| ^ (k + 1) * rexp (-((n : ℝ) - c) ^ 2 / (4 * s ^ 2)) +
        (|c| + 1) * (|(n : ℝ)| ^ k * rexp (-((n : ℝ) - c) ^ 2 / (4 * s ^ 2)))) *
        (rexp (1 / (2 * s ^ 2)) / s ^ 2) := by
  have hxc : |x - c| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnx : |(n : ℝ) - x| ≤ |(n : ℝ)| + (|c| + 1) := by
    calc |(n : ℝ) - x| ≤ |(n : ℝ)| + |x| := abs_sub _ _
      _ ≤ |(n : ℝ)| + (|c| + 1) := by
        gcongr
        linarith [abs_sub_abs_le_abs_sub x c]
  have hexp : rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)) ≤
      rexp (1 / (2 * s ^ 2)) * rexp (-((n : ℝ) - c) ^ 2 / (4 * s ^ 2)) := by
    simpa only [one_pow] using exp_neg_sub_sq_le n hs hxc.le
  simp only [norm_mul, norm_div, norm_pow, norm_eq_abs, sq_abs, abs_exp]
  calc |(n : ℝ)| ^ k * (|(n : ℝ) - x| / s ^ 2 * rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)))
      ≤ |(n : ℝ)| ^ k * ((|(n : ℝ)| + (|c| + 1)) / s ^ 2 *
          (rexp (1 / (2 * s ^ 2)) * rexp (-((n : ℝ) - c) ^ 2 / (4 * s ^ 2)))) := by gcongr
    _ = _ := by ring

/-- **Termwise differentiation of weighted Gaussian lattice sums**: for every natural weight
exponent `k` and every width `s`, the derivative in the centre of
`x ↦ ∑ n : ℤ, n ^ k * exp (-(n - x) ^ 2 / (2 * s ^ 2))` is the sum of the termwise derivatives. At
width zero the function is constant and every termwise derivative is `0`. -/
theorem hasDerivAt_tsum_pow_mul_exp_neg_sub_sq (k : ℕ) (c : ℝ) (s : ℝ) :
    HasDerivAt (fun x => ∑' n : ℤ, (n : ℝ) ^ k * rexp (-((n : ℝ) - x) ^ 2 / (2 * s ^ 2)))
      (∑' n : ℤ, (n : ℝ) ^ k * (((n : ℝ) - c) / s ^ 2 *
        rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2)))) c := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const c (∑' n : ℤ, (n : ℝ) ^ k)
  have h4 : 0 < 4 * s ^ 2 := mul_pos four_pos (sq_pos_of_ne_zero hs)
  have hu := ((summable_abs_pow_mul_exp_neg_sub_sq_div (k + 1) c h4).add
    ((summable_abs_pow_mul_exp_neg_sub_sq_div k c h4).mul_left (|c| + 1))).mul_right
    (rexp (1 / (2 * s ^ 2)) / s ^ 2)
  have hc : c ∈ Ioo (c - 1) (c + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => hasDerivAt_pow_mul_exp_neg_sub_sq k n hs x)
    (fun n x hx => norm_deriv_pow_mul_exp_neg_sub_sq_le k n hs hx) hc
    (summable_pow_mul_exp_neg_sub_sq k c hs) hc

/-- The derivative of the Gaussian lattice sum in the centre, computed termwise. -/
theorem hasDerivAt_gaussianLatticeSum (c s : ℝ) :
    HasDerivAt (fun x => gaussianLatticeSum x s)
      (∑' n : ℤ, ((n : ℝ) - c) / s ^ 2 * rexp (-((n : ℝ) - c) ^ 2 / (2 * s ^ 2))) c := by
  simpa [gaussianLatticeSum_def] using hasDerivAt_tsum_pow_mul_exp_neg_sub_sq 0 c s

private theorem im_I_div_pos {s : ℝ} (hs : s ≠ 0) : 0 < (I / (2 * π * s ^ 2)).im := by
  have : (I / (2 * π * s ^ 2) : ℂ) = ((1 / (2 * π * s ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this, im_ofReal_mul, I_im, mul_one]
  have := sq_pos_of_ne_zero hs
  positivity

/-- The Gaussian lattice sum is analytic, in particular smooth, in the centre. -/
theorem contDiff_gaussianLatticeSum (s : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun c => gaussianLatticeSum c s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using contDiff_const
  simp_rw [gaussianLatticeSum_eq_jacobiTheta₂]
  have hθ : ContDiff ℝ n fun z => jacobiTheta₂ z (I / (2 * π * s ^ 2)) :=
    (Differentiable.contDiff fun z => differentiableAt_jacobiTheta₂_fst z
      (im_I_div_pos hs)).restrict_scalars ℝ
  have hz : ContDiff ℝ n fun c : ℝ => -I * c / (2 * π * s ^ 2) :=
    (contDiff_const.mul ofRealCLM.contDiff).div_const _
  exact (contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const _)).mul
    (reCLM.contDiff.comp (hθ.comp hz))

/-- The Gaussian lattice sum is jointly smooth in its centre and width at every nonzero width.
The order may also be `ω`, giving joint real analyticity. -/
theorem contDiffAt_gaussianLatticeSum (c : ℝ) {s : ℝ} (hs : s ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => gaussianLatticeSum p.1 p.2) (c, s) := by
  simp_rw [gaussianLatticeSum_eq_jacobiTheta₂]
  have hopen : IsOpen {q : ℂ × ℂ | 0 < q.2.im} :=
    isOpen_lt continuous_const (continuous_im.comp continuous_snd)
  have hθ : ContDiffAt ℝ n (fun q : ℂ × ℂ => jacobiTheta₂ q.1 q.2)
      (-I * c / (2 * π * s ^ 2), I / (2 * π * s ^ 2)) := by
    have hd : DifferentiableOn ℂ (fun q : ℂ × ℂ => jacobiTheta₂ q.1 q.2)
        {q | 0 < q.2.im} := fun q hq =>
      (hasFDerivAt_jacobiTheta₂ q.1 hq).differentiableAt.differentiableWithinAt
    exact ((hd.contDiffOn_of_finiteDimensional hopen).contDiffAt
      (hopen.mem_nhds (im_I_div_pos hs))).restrict_scalars ℝ
  have hden : ((2 * π * s ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hd : ContDiffAt ℝ n (fun p : ℝ × ℝ => ((2 * π * p.2 ^ 2 : ℝ) : ℂ)) (c, s) := by
    exact ofRealCLM.contDiff.contDiffAt.comp (c, s)
      (contDiffAt_const.mul (contDiffAt_snd.pow 2))
  have hφ : ContDiffAt ℝ n (fun p : ℝ × ℝ =>
      ((-I * p.1 / (2 * π * p.2 ^ 2), I / (2 * π * p.2 ^ 2)) : ℂ × ℂ)) (c, s) := by
    push_cast at hd hden
    simp only [div_eq_mul_inv]
    exact ((contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp (c, s) contDiffAt_fst)).mul
      (hd.inv hden)).prodMk (contDiffAt_const.mul (hd.inv hden))
  have hθφ := hθ.comp (c, s) hφ
  exact (((contDiffAt_fst.pow 2).neg.div (contDiffAt_const.mul (contDiffAt_snd.pow 2))
    (by positivity)).exp).mul (reCLM.contDiff.contDiffAt.comp (c, s) hθφ)

/-- The Gaussian lattice sum is jointly smooth and real analytic on the open set of
nonzero widths. -/
theorem contDiffOn_gaussianLatticeSum {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => gaussianLatticeSum p.1 p.2) {p | p.2 ≠ 0} :=
  fun p hp => (contDiffAt_gaussianLatticeSum p.1 hp).contDiffWithinAt

/-- The Gaussian lattice sum is jointly continuous in the centre and the width at every nonzero
width. -/
theorem continuousAt_gaussianLatticeSum (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => gaussianLatticeSum p.1 p.2) (c, s) :=
  (contDiffAt_gaussianLatticeSum c hs (n := 0)).continuousAt

/-- The Gaussian lattice sum is jointly measurable in the centre and the width. -/
theorem measurable_gaussianLatticeSum :
    Measurable fun p : ℝ × ℝ => gaussianLatticeSum p.1 p.2 :=
  Measurable.tsum fun n => by fun_prop

end Real
