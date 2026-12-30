/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Probability.Renewal.Sibuya
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Probability.Renewal.Integrated
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.RingTheory.Binomial

/-!
# Examples: renewal with infinite mean for the Sibuya laws

Worked values for gaps with generating function `1 - (1 - t) ^ α`, `0 < α < 1`, whose tail is
regularly varying with index `-α`. Write `U` for the renewal measure and `T` for the tail.

* At `α = 1/2`, the masses and the tail agree: `U({n}) = T(n) = (2n choose n) / 4 ^ n`, the
  probability that a simple random walk is at `0` at time `2 n`. The renewal function is
  `U([0, n]) = (2 n + 1) (2n choose n) / 4 ^ n`.
* The integrated renewal theorem gives `U([0, x]) T(x) → 2/π = 0.6366…` at `α = 1/2`; the product
  is `3/4`, `45/64` and `0.65195…` at `x = 1, 2, 10`. The Abelian estimate gives
  `(1 - F̂(s)) / T(1/s) → √π`.
* At `α = 3/4`, `n U({n}) T(n)` is `3/16` and `105/512` at `n = 1, 2`, and tends to
  `sin(3π/4)/π`.
* The limit has to be taken along the multiples of the greatest lattice span: doubling the gaps
  gives a law of greatest span `2` for which `n U({n}) T(n)` vanishes at odd `n` and has no limit.
* For a lattice law the renewal mass of short windows need not have the order `1 / (x T(x))`:
  here `U([n + 1/4, n + 3/4]) = 0` for every `n`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019).
-/

public section

open Filter MeasureTheory Measure Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.SibuyaRenewal

/-- The Sibuya gap law of parameter `α`, on `ℝ≥0`. -/
noncomputable abbrev gapLaw (α : ℝ) : Measure ℝ≥0 := (sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)

/-- The Sibuya gap law is a probability measure for `0 < α ≤ 1`. -/
theorem isProbabilityMeasure_gapLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (gapLaw α) :=
  (isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    (isProbabilityMeasure_sibuyaMeasure hα0 hα1)

/-! ### The case `α = 1/2` -/

/-- At `α = 1/2` the renewal masses are the normalized central binomial coefficients. -/
theorem renewalMeasure_gapLaw_half_real_singleton (n : ℕ) :
    (gapLaw 2⁻¹).renewalMeasure.real {(n : ℝ≥0)} = n.centralBinom / 4 ^ n := by
  rw [renewalMeasure_map_cast_sibuyaMeasure_real_singleton (by norm_num) (by norm_num),
    Ring.multichoose_inv_two]

/-- At `α = 1/2` the tail at `n` equals the renewal mass at `n`. -/
theorem tailFn_gapLaw_half (n : ℕ) : tailFn (gapLaw 2⁻¹) n = n.centralBinom / 4 ^ n := by
  rw [tailFn_map_cast_sibuyaMeasure (by norm_num) (by norm_num) n.cast_nonneg, Nat.floor_natCast,
    show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, Ring.multichoose_inv_two]

/-- At `α = 1/2` the renewal function is `U([0, n]) = (2 n + 1) (2n choose n) / 4 ^ n`. -/
theorem renewalMeasure_gapLaw_half_real_Iic (n : ℕ) :
    (gapLaw 2⁻¹).renewalMeasure.real (Iic (n : ℝ≥0)) =
      (2 * n + 1) * (n.centralBinom / 4 ^ n) := by
  have h := (Ring.add_one_nsmul_multichoose_add_one_eq_mul (2⁻¹ : ℝ) n).symm.trans
    (Ring.add_one_nsmul_multichoose_add_one (2⁻¹ : ℝ) n)
  rw [Ring.multichoose_inv_two] at h
  rw [renewalMeasure_map_cast_sibuyaMeasure_real_Iic (by norm_num) (by norm_num),
    Nat.floor_natCast, add_comm]
  linarith

-- `U([0, x]) T(x)` is `3/4` and `45/64` at `x = 1, 2`, and `0.65195…` at `x = 10`.
example : (gapLaw 2⁻¹).renewalMeasure.real (Iic ((1 : ℕ) : ℝ≥0)) *
    tailFn (gapLaw 2⁻¹) (1 : ℕ) = 3 / 4 := by
  rw [renewalMeasure_gapLaw_half_real_Iic, tailFn_gapLaw_half]
  norm_num [Nat.centralBinom, Nat.choose]

example : (gapLaw 2⁻¹).renewalMeasure.real (Iic ((2 : ℕ) : ℝ≥0)) *
    tailFn (gapLaw 2⁻¹) (2 : ℕ) = 45 / 64 := by
  rw [renewalMeasure_gapLaw_half_real_Iic, tailFn_gapLaw_half]
  norm_num [Nat.centralBinom, Nat.choose]

example : |(gapLaw 2⁻¹).renewalMeasure.real (Iic ((10 : ℕ) : ℝ≥0)) *
    tailFn (gapLaw 2⁻¹) (10 : ℕ) - 0.65195| < 0.00001 := by
  rw [renewalMeasure_gapLaw_half_real_Iic, tailFn_gapLaw_half, abs_lt]
  norm_num [Nat.centralBinom, Nat.choose]

-- The integrated renewal theorem: `U([0, x]) T(x) → 1 / (Γ(3/2) Γ(1/2)) = 2/π`.
example : Tendsto (fun x : ℝ≥0 ↦ (gapLaw 2⁻¹).renewalMeasure.real (Iic x) *
    tailFn (gapLaw 2⁻¹) x) atTop (𝓝 (2 / Real.pi)) := by
  have := isProbabilityMeasure_gapLaw (α := 2⁻¹) (by norm_num) (by norm_num)
  have h := tendsto_renewalMeasure_real_Iic_mul_tailFn (gapLaw 2⁻¹) (by norm_num)
    (isRegularlyVarying_tailFn_map_cast_sibuyaMeasure (by norm_num) (by norm_num))
  have hΓ : Real.Gamma 2⁻¹ = √Real.pi := by rw [← one_div, Real.Gamma_one_half_eq]
  rw [add_comm (1 : ℝ), Real.Gamma_add_one (by norm_num), show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num,
    hΓ, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le] at h
  simpa [div_eq_inv_mul, mul_comm] using h

-- The Abelian estimate: `(1 - F̂(s)) / T(1/s) → Γ(1/2) = √π`, where `1 - F̂(s) = √(1 - e ^ (-s))`.
example : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ (2⁻¹ : ℝ) / tailFn (gapLaw 2⁻¹) s⁻¹)
    (𝓝[>] 0) (𝓝 √Real.pi) := by
  have := isProbabilityMeasure_gapLaw (α := 2⁻¹) (by norm_num) (by norm_num)
  have h := tendsto_one_sub_laplaceTransform_div_tailFn (gapLaw 2⁻¹) (by norm_num)
    (isRegularlyVarying_tailFn_map_cast_sibuyaMeasure (by norm_num) (by norm_num))
  rw [show (1 - 2⁻¹ : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [laplaceTransform_map_cast_sibuyaMeasure (by norm_num) (by norm_num) hs.le, sub_sub_cancel]

/-! ### The case `α = 3/4` -/

-- `n U({n}) T(n)` is `3/16` at `n = 1` and `105/512` at `n = 2`.
example : (1 : ℕ) * (gapLaw (3 / 4)).renewalMeasure.real {((1 : ℕ) : ℝ≥0)} *
    tailFn (gapLaw (3 / 4)) (1 : ℕ) = 3 / 16 := by
  rw [renewalMeasure_map_cast_sibuyaMeasure_real_singleton (by norm_num) (by norm_num),
    tailFn_map_cast_sibuyaMeasure (by norm_num) (by norm_num) (Nat.cast_nonneg _),
    Nat.floor_natCast, Ring.multichoose_one_right, Ring.multichoose_one_right]
  norm_num

example : (2 : ℕ) * (gapLaw (3 / 4)).renewalMeasure.real {((2 : ℕ) : ℝ≥0)} *
    tailFn (gapLaw (3 / 4)) (2 : ℕ) = 105 / 512 := by
  rw [renewalMeasure_map_cast_sibuyaMeasure_real_singleton (by norm_num) (by norm_num),
    tailFn_map_cast_sibuyaMeasure (by norm_num) (by norm_num) (Nat.cast_nonneg _),
    Nat.floor_natCast]
  have h (r : ℝ) : Ring.multichoose r 2 = r * (r + 1) / 2 := by
    have := Ring.add_one_nsmul_multichoose_add_one r 1
    rw [nsmul_eq_mul, Ring.multichoose_one_right] at this
    push_cast at this
    linarith
  rw [h, h]
  norm_num

-- The limit is `sin(3π/4)/π`.
example : Tendsto (fun n : ℕ ↦ n * (gapLaw (3 / 4)).renewalMeasure.real {(n : ℝ≥0)} *
    tailFn (gapLaw (3 / 4)) n) atTop (𝓝 (Real.sin (Real.pi * (3 / 4)) / Real.pi)) :=
  tendsto_mul_renewalMeasure_map_cast_sibuyaMeasure_mul_tailFn (by norm_num) (by norm_num)

/-! ### The greatest span is needed -/

variable {α : ℝ}

/-- The law of twice a Sibuya gap. -/
noncomputable abbrev doubledLaw (α : ℝ) : Measure ℝ≥0 := (gapLaw α).map (2 * ·)

/-- The greatest lattice span of the doubled law is `2`. -/
theorem isGreatest_setOf_isLatticeSpan_doubledLaw (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGreatest {b | (doubledLaw α).IsLatticeSpan b} 2 := by
  have hcomp : doubledLaw α = (sibuyaMeasure α).map fun k : ℕ ↦ (2 * k : ℝ≥0) :=
    map_map (by fun_prop) (measurable_of_countable _)
  refine IsLatticeSpan.isGreatest_of_measure_singleton_pos ?_ ?_
  · rw [hcomp]
    exact isLatticeSpan_iff.2 ⟨two_pos, (ae_map_iff (measurable_of_countable _).aemeasurable
      (countable_range _).measurableSet).2 (.of_forall fun k ↦ ⟨k, mul_comm _ _⟩)⟩
  · have hpre : (fun k : ℕ ↦ (2 * k : ℝ≥0)) ⁻¹' {2} = {1} := by ext; simp
    rw [hcomp, map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
      sibuyaMeasure_singleton hα0 hα1]
    simpa using hα0

private theorem renewalMeasure_doubledLaw (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (doubledLaw α).renewalMeasure = (gapLaw α).renewalMeasure.map (2 * ·) := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  exact (map_renewalMeasure (gapLaw α) (AddMonoidHom.mulLeft 2) (measurable_const_mul 2)).symm

/-- The renewal mass of the doubled law at `2 n` is that of the Sibuya law at `n`. -/
theorem renewalMeasure_doubledLaw_real_even (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (doubledLaw α).renewalMeasure.real {((2 * n : ℕ) : ℝ≥0)} =
      (gapLaw α).renewalMeasure.real {(n : ℝ≥0)} := by
  rw [renewalMeasure_doubledLaw hα0 hα1, map_measureReal_apply (by fun_prop)
    (measurableSet_singleton _)]
  congr 1
  ext x
  simp

/-- The renewal measure of the doubled law vanishes at the odd integers. -/
theorem renewalMeasure_doubledLaw_real_odd (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (doubledLaw α).renewalMeasure.real {((2 * n + 1 : ℕ) : ℝ≥0)} = 0 := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  have hspan := (isGreatest_setOf_isLatticeSpan_doubledLaw hα0 hα1).1
  by_contra h
  obtain ⟨m, hm⟩ := hspan.renewalMeasure.exists_nat_mul_eq_of_measure_singleton_ne_zero
    (x := ((2 * n + 1 : ℕ) : ℝ≥0)) fun h0 ↦ h (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  have hm' : m * 2 = 2 * n + 1 := by exact_mod_cast hm
  omega

/-- The tail of the doubled law at `2 x` is that of the Sibuya law at `x`. -/
theorem tailFn_doubledLaw (α x : ℝ) : tailFn (doubledLaw α) (2 * x) = tailFn (gapLaw α) x := by
  rw [tailFn_def, tailFn_def, map_measureReal_apply (by fun_prop)
    (measurableSet_lt measurable_const measurable_coe_nnreal_real)]
  congr 1
  ext p
  simp

/-- For the doubled law, whose greatest span is `2`, the sequence `n U({n}) T(n)` has no limit: it
vanishes at odd `n` and tends to `2 sin(πα)/π > 0` along even `n`. -/
theorem not_exists_tendsto_mul_renewalMeasure_doubledLaw (hα0 : 0 < α) (hα1 : α < 1) :
    ¬∃ c, Tendsto (fun n : ℕ ↦ n * (doubledLaw α).renewalMeasure.real {(n : ℝ≥0)} *
      tailFn (doubledLaw α) n) atTop (𝓝 c) := by
  rintro ⟨c, hc⟩
  have hodd := hc.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have hc0 : c = 0 := tendsto_nhds_unique hodd (tendsto_const_nhds.congr fun n ↦ by
    rw [Function.comp_apply, renewalMeasure_doubledLaw_real_odd hα0 hα1.le, mul_zero, zero_mul])
  have heven := hc.comp (tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n)) tendsto_id)
  have hlim := (tendsto_mul_renewalMeasure_map_cast_sibuyaMeasure_mul_tailFn hα0 hα1).const_mul 2
  have hc2 := tendsto_nhds_unique heven (hlim.congr fun n ↦ by
    rw [Function.comp_apply, renewalMeasure_doubledLaw_real_even hα0 hα1.le, Nat.cast_mul,
      Nat.cast_ofNat, tailFn_doubledLaw]
    ring)
  have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have := div_pos hsin Real.pi_pos
  linarith

/-! ### Windows of fixed length miss a lattice law -/

/-- The renewal measure of the Sibuya law gives no mass to the windows `[n + 1/4, n + 3/4]`. -/
theorem renewalMeasure_gapLaw_Icc (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (gapLaw α).renewalMeasure (Icc (n + 1 / 4) (n + 3 / 4)) = 0 := by
  have hspan := (isGreatest_setOf_isLatticeSpan_map_cast_sibuyaMeasure hα0 hα1).1
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  refine measure_mono_null ?_ hspan.renewalMeasure.measure_compl_range
  rintro x ⟨hx1, hx2⟩ ⟨k, rfl⟩
  have h1 : (n : ℝ) + 1 / 4 ≤ k := by simpa using NNReal.coe_le_coe.2 hx1
  have h2 : (k : ℝ) ≤ n + 3 / 4 := by simpa using NNReal.coe_le_coe.2 hx2
  have h3 : n < k := by exact_mod_cast (by linarith : (n : ℝ) < k)
  have h4 : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < n + 1)
  omega

end TauCeti.Examples.SibuyaRenewal
