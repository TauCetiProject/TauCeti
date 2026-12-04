/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Principal polylogarithms of integer weight

`TauCeti.Polylog.polylog` is the principal integer-weight polylogarithm. Weight zero is
`z / (1 - z)`, weight one is `-Complex.log (1 - z)`, and higher weights are defined by
logarithmic radial integrals. Negative weights are iterated Euler derivatives of weight zero.
The logarithm in the integral uses Mathlib's principal argument, so values on the real cut
select the lower boundary convention.

This file gives the defining identities, vanishing at zero, the nonpositive-weight Euler
recursion, the action of the Euler differential operator `z ↦ z * deriv · z` on nonpositive
weights composed with monomials `w ↦ c * w ^ k` and on finite sums of linear rescalings
`w ↦ c * w`, and analyticity of nonpositive weights away from their pole. The explicit
weight-minus-one formula and the value of weight one at 3 check the Euler operator and logarithm
conventions. A function with a pole of finite order at `1` is not continuous there, whatever value
it is assigned; this makes the Euler identities hold at the totalised pole `z = 1` too.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762,
  Astérisque 216 (1993), §1.1, (1)–(3), pp. 50–51.
* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics,
  and Geometry II (2007), Part I, introduction, p. 5.
-/

public section

namespace TauCeti.Polylog

/-- The principal polylogarithm in integer weight. For weights at least two, the
logarithmic radial integral collapses the iterated radial integrals. Nonpositive
weights are Euler derivatives of the rational function `z / (1 - z)`.
Values at poles are totalised and carry no regularity assertion. -/
noncomputable def polylog : ℤ → ℂ → ℂ
  | .ofNat 0, z => z / (1 - z)
  | .ofNat 1, z => -Complex.log (1 - z)
  | .ofNat (k + 2), z =>
      (Nat.factorial k : ℂ)⁻¹ * ∫ t : ℝ in 0..1,
        ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
  | .negSucc r, z =>
      ((fun (f : ℂ → ℂ) (w : ℂ) => w * deriv f w)^[r + 1])
        (fun w => w / (1 - w)) z

/-- The weight-zero normalization, including its totalised value at 1. -/
@[simp] theorem polylog_zero_weight (z : ℂ) : polylog 0 z = z / (1 - z) := by
  rfl

/-- Weight one uses Mathlib's principal logarithm. -/
@[simp] theorem polylog_one (z : ℂ) : polylog 1 z = -Complex.log (1 - z) := by
  rfl

/-- The defining logarithmic radial integral in positive weight at least two. -/
theorem polylog_nat_add_two (k : ℕ) (z : ℂ) :
    polylog (k + 2 : ℕ) z =
      (Nat.factorial k : ℂ)⁻¹ * ∫ t : ℝ in 0..1,
        ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ) := by
  rfl

/-- Nonpositive weights are iterated Euler derivatives of weight zero. -/
theorem polylog_neg_nat (r : ℕ) :
    polylog (-(r : ℤ)) =
      ((fun (f : ℂ → ℂ) (w : ℂ) => w * deriv f w)^[r])
        (fun w => w / (1 - w)) := by
  cases r with
  | zero => rfl
  | succ r => rfl

/-- The Euler recursion for nonpositive weights. It holds even at the totalised
pole because these weights are defined using the total derivative. -/
theorem polylog_neg_nat_succ (r : ℕ) (z : ℂ) :
    polylog (-((r + 1 : ℕ) : ℤ)) z = z * deriv (polylog (-(r : ℤ))) z := by
  rw [polylog_neg_nat, Function.iterate_succ_apply', ← polylog_neg_nat]

/-- Every integer-weight polylogarithm vanishes at zero. -/
@[simp] theorem polylog_zero (n : ℤ) : polylog n 0 = 0 := by
  cases n with
  | ofNat n =>
    rcases n with _ | _ | k
    · simp
    · simp
    · simp [polylog]
  | negSucc r =>
    simp [polylog, Function.iterate_succ_apply']

/-- Nonpositive weights are analytic away from 1, including across the
principal cut of the positive-weight functions. -/
theorem analyticAt_polylog_neg_nat (r : ℕ) {z : ℂ} (hz : z ≠ 1) :
    AnalyticAt ℂ (polylog (-(r : ℤ))) z := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, neg_zero]
    have hzero : polylog 0 = (fun w : ℂ => w / (1 - w)) :=
      funext polylog_zero_weight
    rw [hzero]
    have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have hconst : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
    exact hid.div (hconst.sub hid) (sub_ne_zero.mpr hz.symm)
  | succ r ih =>
    have h : polylog (-((r + 1 : ℕ) : ℤ)) =
        fun w => w * deriv (polylog (-(r : ℤ))) w :=
      funext (polylog_neg_nat_succ r)
    rw [h]
    exact analyticAt_id.mul ih.deriv

/-- Nonpositive weights are holomorphic on the complement of their sole pole. -/
theorem analyticOnNhd_polylog_neg_nat (r : ℕ) :
    AnalyticOnNhd ℂ (polylog (-(r : ℤ))) {z | z ≠ 1} := by
  intro z hz
  exact analyticAt_polylog_neg_nat r hz

/-- Under composition with an integer-exponent monomial `w ↦ c * w ^ k` away from the pole
`c * z ^ k = 1`, the Euler differential operator `z ↦ z * deriv · z` multiplies nonpositive-weight
polylogarithms by `k` and shifts the weight from `-r` to `-(r + 1)`. This holds at `z = 0` as well,
where both sides vanish. -/
theorem mul_deriv_polylog_neg_nat_comp_const_mul_zpow (r : ℕ) (k : ℤ) (c : ℂ) {z : ℂ}
    (hcz : c * z ^ k ≠ 1) :
    z * deriv (fun w => polylog (-(r : ℤ)) (c * w ^ k)) z =
      (k : ℂ) * polylog (-((r + 1 : ℕ) : ℤ)) (c * z ^ k) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_zpow k hk]
  · have hpoly : HasDerivAt (polylog (-(r : ℤ))) (deriv (polylog (-(r : ℤ))) (c * z ^ k))
        (c * z ^ k) :=
      (analyticAt_polylog_neg_nat r hcz).differentiableAt.hasDerivAt
    have hmon : HasDerivAt (fun w : ℂ => c * w ^ k) (c * ((k : ℂ) * z ^ (k - 1))) z :=
      (hasDerivAt_zpow k z (Or.inl hz)).const_mul c
    have hcomp : deriv (fun w => polylog (-(r : ℤ)) (c * w ^ k)) z =
        deriv (polylog (-(r : ℤ))) (c * z ^ k) * (c * ((k : ℂ) * z ^ (k - 1))) := by
      simpa only [Function.comp_def] using (hpoly.comp z hmon).deriv
    have hzpow : z * z ^ (k - 1) = z ^ k := by
      simpa using (zpow_one_add₀ hz (k - 1)).symm
    rw [hcomp, polylog_neg_nat_succ]
    calc
      z * (deriv (polylog (-(r : ℤ))) (c * z ^ k) * (c * ((k : ℂ) * z ^ (k - 1))))
          = (k : ℂ) * ((c * (z * z ^ (k - 1))) * deriv (polylog (-(r : ℤ))) (c * z ^ k)) := by
        ring
      _ = (k : ℂ) * (c * z ^ k * deriv (polylog (-(r : ℤ))) (c * z ^ k)) := by
        rw [hzpow]

/-- Natural-exponent specialization of `mul_deriv_polylog_neg_nat_comp_const_mul_zpow`. -/
theorem mul_deriv_polylog_neg_nat_comp_const_mul_pow (r m : ℕ) (c : ℂ) {z : ℂ}
    (hcz : c * z ^ m ≠ 1) :
    z * deriv (fun w => polylog (-(r : ℤ)) (c * w ^ m)) z =
      (m : ℂ) * polylog (-((r + 1 : ℕ) : ℤ)) (c * z ^ m) := by
  simpa using mul_deriv_polylog_neg_nat_comp_const_mul_zpow r m c (by simpa using hcz)

/-- The Euler differential operator commutes with linear rescaling `w ↦ c * w`. This holds even at
the totalised pole because `deriv` commutes unconditionally with scalar multiplication. -/
theorem mul_deriv_polylog_neg_nat_comp_const_mul (r : ℕ) (c z : ℂ) :
    z * deriv (fun w => polylog (-(r : ℤ)) (c * w)) z =
      polylog (-((r + 1 : ℕ) : ℤ)) (c * z) := by
  rw [deriv_comp_mul_left, smul_eq_mul, ← mul_assoc, mul_comm z c, ← polylog_neg_nat_succ]

/-- The Euler differential operator scales by `m` under `w ↦ w ^ m` away from `z ^ m = 1`. -/
theorem mul_deriv_polylog_neg_nat_comp_pow (r m : ℕ) {z : ℂ} (hz : z ^ m ≠ 1) :
    z * deriv (fun w => polylog (-(r : ℤ)) (w ^ m)) z =
      (m : ℂ) * polylog (-((r + 1 : ℕ) : ℤ)) (z ^ m) := by
  simpa using mul_deriv_polylog_neg_nat_comp_const_mul_pow r m 1 (by simpa using hz)

/-- The Euler differential operator lowers the weight of a finite sum of linearly rescaled
polylogarithms `∑ⱼ Li_{-r}(cⱼ w)` by one, wherever no `cⱼ z` is the pole `1`. -/
theorem mul_deriv_sum_polylog_neg_nat_comp_const_mul {ι : Type*} (r : ℕ) (s : Finset ι)
    (c : ι → ℂ) {z : ℂ} (hcz : ∀ j ∈ s, c j * z ≠ 1) :
    z * deriv (fun w => ∑ j ∈ s, polylog (-(r : ℤ)) (c j * w)) z =
      ∑ j ∈ s, polylog (-((r + 1 : ℕ) : ℤ)) (c j * z) := by
  have hdiff : ∀ j ∈ s, DifferentiableAt ℂ (fun w => polylog (-(r : ℤ)) (c j * w)) z :=
    fun j hj ↦ by
      simpa only [Function.comp_def] using
        (analyticAt_polylog_neg_nat r (hcz j hj)).differentiableAt.comp z
          (differentiableAt_id.const_mul (c j))
  rw [deriv_fun_sum hdiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_deriv_polylog_neg_nat_comp_const_mul r (c j) z

/-- The Euler differential operator anticommutes with `w ↦ w⁻¹`, including at `z = 0`, where both
sides vanish, and at the totalised pole `z = 1`, where `w ↦ w⁻¹` is a local involution fixing `1`,
so a function is differentiable at `1` exactly when its composite with `w ↦ w⁻¹` is. -/
theorem mul_deriv_polylog_neg_nat_comp_inv (r : ℕ) (z : ℂ) :
    z * deriv (fun w => polylog (-(r : ℤ)) w⁻¹) z =
      -polylog (-((r + 1 : ℕ) : ℤ)) z⁻¹ := by
  rcases eq_or_ne z 1 with rfl | hz
  · rw [inv_one, one_mul, polylog_neg_nat_succ, one_mul]
    by_cases hd : DifferentiableAt ℂ (polylog (-(r : ℤ))) 1
    · have hd' : HasDerivAt (polylog (-(r : ℤ))) (deriv (polylog (-(r : ℤ))) 1⁻¹) 1⁻¹ := by
        rw [inv_one]
        exact hd.hasDerivAt
      have := (hd'.comp 1 (hasDerivAt_inv one_ne_zero)).deriv
      simpa [Function.comp_def] using this
    · have hd' : ¬ DifferentiableAt ℂ (fun w => polylog (-(r : ℤ)) w⁻¹) 1 := fun h ↦ hd <| by
        have hinv : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) 1 := differentiableAt_inv one_ne_zero
        have h' : DifferentiableAt ℂ (fun w : ℂ => polylog (-(r : ℤ)) w⁻¹) (1 : ℂ)⁻¹ := by
          rwa [inv_one]
        simpa [Function.comp_def] using h'.comp (1 : ℂ) hinv
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
      simp
  · have hinv : (1 : ℂ) * z ^ (-1 : ℤ) ≠ 1 := by
      simpa [inv_ne_one] using hz
    simpa using mul_deriv_polylog_neg_nat_comp_const_mul_zpow r (-1) 1 hinv

/-- The derivative of weight zero away from its pole. -/
theorem hasDerivAt_polylog_zero_weight {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt (polylog 0) (1 / (1 - z) ^ 2) z := by
  have h := (hasDerivAt_id z).div
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)) (sub_ne_zero.mpr hz.symm)
  convert h using 1
  · ext w
    simp [polylog_zero_weight]
  · dsimp
    ring

open Filter Topology in
/-- A function with a pole of order `n + 1` at `1`, in the sense that `(1 - z) ^ (n + 1) * f z`
tends to a nonzero limit along punctured neighbourhoods, is not continuous at `1`, whatever value
it takes there. -/
theorem not_continuousAt_of_tendsto_one_sub_pow_mul {f : ℂ → ℂ} {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun z : ℂ => (1 - z) ^ (n + 1) * f z) (𝓝[≠] 1) (𝓝 c)) :
    ¬ ContinuousAt f 1 := by
  intro hf
  have hzero : Tendsto (fun z : ℂ => (1 - z) ^ (n + 1) * f z) (𝓝[≠] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ => (1 - z) ^ (n + 1) * f z) 1 :=
      ((continuous_const.sub continuous_id).pow (n + 1)).continuousAt.mul hf
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hc (tendsto_nhds_unique h hzero)

/-- The first Euler derivative has numerator `z`, not `1`. At the totalised pole `z = 1` both sides
vanish. -/
theorem polylog_neg_one {z : ℂ} :
    polylog (-1) z = z / (1 - z) ^ 2 := by
  have h : polylog (-1) z = z * deriv (polylog 0) z := polylog_neg_nat_succ 0 z
  rcases eq_or_ne z 1 with rfl | hz
  · have hnc : ¬ ContinuousAt (polylog 0) 1 := by
      refine not_continuousAt_of_tendsto_one_sub_pow_mul (n := 0) one_ne_zero ?_
      refine (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm (by simpa using hw))
      rw [id, polylog_zero_weight, zero_add, pow_one]
      field_simp
    rw [h, deriv_zero_of_not_differentiableAt (mt DifferentiableAt.continuousAt hnc)]
    simp
  · rw [h, (hasDerivAt_polylog_zero_weight hz).deriv]
    ring

/-- Weight one agrees with Mathlib's logarithm Taylor series on the open disc. -/
theorem hasSum_polylog_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / (k + 1)) (polylog 1 z) := by
  simpa using Complex.hasSum_taylorSeries_neg_log' hz

/-- The weight-zero value at one half checks its numerator normalization. -/
theorem polylog_zero_weight_half : polylog 0 (1 / 2) = 1 := by
  norm_num

/-- The first negative weight at one half agrees with its Euler derivative. -/
theorem polylog_neg_one_half : polylog (-1) (1 / 2) = 2 := by
  rw [polylog_neg_one]
  norm_num

/-- A signed rational value of the first negative weight. -/
theorem polylog_neg_one_neg_one : polylog (-1) (-1) = -(1 / 4) := by
  rw [polylog_neg_one]
  norm_num

/-- On the cut, weight one uses the lower boundary value: its imaginary part
at 3 is `-π`, not `π`. -/
theorem polylog_one_three :
    polylog 1 3 = -(Real.log 2 : ℂ) - Real.pi * Complex.I := by
  rw [polylog_one]
  have h : (1 - 3 : ℂ) = (2 : ℝ) * (-1 : ℂ) := by norm_num
  rw [h, Complex.log_ofReal_mul (by norm_num) (by norm_num), Complex.log_neg_one]
  ring

end TauCeti.Polylog
