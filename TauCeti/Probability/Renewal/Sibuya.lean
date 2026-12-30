/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Sibuya.Basic
public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.RingTheory.Binomial

/-!
# Renewal theory of the Sibuya laws

The Sibuya law of parameter `α` has generating function `1 - (1 - t) ^ α`, so its renewal measure
`U` has generating function `(1 - t) ^ (-α)`: the renewal masses are the generalized binomial
coefficients `U({n}) = Ring.multichoose α n = Γ(n + α) / (n! Γ(α))`, and their partial sums are
`U([0, n]) = Ring.multichoose (1 + α) n`. These are the explicit test cases of renewal theory with
infinite mean. For `0 < α < 1` the tail `T(x) = P(X > x)` of the law is regularly varying with
index `-α`, and the strong renewal theorem holds by inspection: `n U({n}) T(n) → sin(πα)/π`. For
general gap laws this limit requires more than regular variation when `α ≤ 1/2`.

The masses are computed from the renewal equation: they satisfy the same recursion as
`Ring.multichoose α`, by the Chu–Vandermonde identity for the exponents `α` and `-α`.

## Main results

* `TauCeti.Probability.renewalMeasure_sibuyaMeasure_real_singleton` and
  `TauCeti.Probability.renewalMeasure_sibuyaMeasure_real_Iic`: the renewal masses and the renewal
  function, for the law on `ℕ`. The versions with `map_cast` are for its image in `ℝ≥0`.
* `TauCeti.Probability.isRegularlyVarying_tailFn_map_cast_sibuyaMeasure`: the tail is regularly
  varying with index `-α`.
* `TauCeti.Probability.laplaceTransform_map_cast_sibuyaMeasure`: the Laplace transform is
  `1 - (1 - e ^ (-s)) ^ α`.
* `TauCeti.Probability.isGreatest_setOf_isLatticeSpan_map_cast_sibuyaMeasure`: the greatest lattice
  span is `1`.
* `TauCeti.Probability.tendsto_mul_renewalMeasure_map_cast_sibuyaMeasure_mul_tailFn`: the strong
  renewal limit `n U({n}) T(n) → sin(πα)/π`.

## References

* A. Garsia and J. Lamperti, *A discrete renewal theorem with infinite mean*, Comment. Math. Helv.
  37 (1962), 221–234.
* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019).
-/

public section

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-! ### The renewal measure -/

/-- The renewal recursion for the coefficients of `(1 - t) ^ (-α)`: for `n ≥ 1`,
`∑_{j ≤ n} P(X = j) Ring.multichoose α (n - j) = Ring.multichoose α n`. -/
private theorem sum_sibuyaWeightReal_mul_multichoose (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ Finset.range (n + 1), sibuyaWeightReal α j * Ring.multichoose α (n - j) =
      Ring.multichoose α n := by
  have h := Ring.add_multichoose_eq n (Commute.all (-α) α)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [neg_add_cancel, Nat.succ_eq_add_one, Ring.multichoose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ Ring.multichoose (-α) i * Ring.multichoose α j,
    Finset.sum_range_succ'] at h
  rw [Nat.succ_eq_add_one, Finset.sum_range_succ']
  simp only [sibuyaWeightReal_of_ne_zero α (Nat.succ_ne_zero _), neg_mul, Finset.sum_neg_distrib,
    sibuyaWeightReal_zero, zero_mul, add_zero]
  simp only [Ring.multichoose_zero_right, one_mul, Nat.sub_zero] at h
  linarith

/-- The renewal measure of the Sibuya law of parameter `0 < α ≤ 1` has mass
`Ring.multichoose α n = α (α + 1) ⋯ (α + n - 1) / n!` at `n`. -/
theorem renewalMeasure_sibuyaMeasure_singleton (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (sibuyaMeasure α).renewalMeasure {n} = ENNReal.ofReal (Ring.multichoose α n) := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [renewalMeasure_eq_dirac_add_conv, _root_.add_apply, conv_apply_singleton_nat]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [dirac_apply' _ (measurableSet_singleton n), indicator_of_notMem (by simpa using hn.symm),
      zero_add, ← sum_sibuyaWeightReal_mul_multichoose α hn, ENNReal.ofReal_sum_of_nonneg
        fun j _ ↦ mul_nonneg (sibuyaWeightReal_nonneg hα0.le hα1 j)
          (Ring.multichoose_pos hα0 _).le]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sibuyaMeasure_singleton hα0 hα1,
      ENNReal.ofReal_mul (sibuyaWeightReal_nonneg hα0.le hα1 j)]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [ih _ (Nat.sub_lt (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hj0))]

/-- The real renewal masses of the Sibuya law: `U({n}) = Ring.multichoose α n`. -/
theorem renewalMeasure_sibuyaMeasure_real_singleton (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (sibuyaMeasure α).renewalMeasure.real {n} = Ring.multichoose α n := by
  rw [measureReal_def, renewalMeasure_sibuyaMeasure_singleton hα0 hα1,
    ENNReal.toReal_ofReal (Ring.multichoose_pos hα0 n).le]

/-- The renewal function of the Sibuya law: `U([0, n]) = Ring.multichoose (1 + α) n`. -/
theorem renewalMeasure_sibuyaMeasure_real_Iic (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    (sibuyaMeasure α).renewalMeasure.real (Iic n) = Ring.multichoose (1 + α) n := by
  have hIic : (Iic n : Set ℕ) = ↑(Finset.range (n + 1)) := by
    ext j
    simp
  rw [add_comm 1 α, ← Ring.sum_range_multichoose, measureReal_def, hIic, ← sum_measure_singleton,
    ENNReal.toReal_sum fun j _ ↦ by simp [renewalMeasure_sibuyaMeasure_singleton hα0 hα1]]
  exact Finset.sum_congr rfl fun j _ ↦ renewalMeasure_sibuyaMeasure_real_singleton hα0 hα1 j

/-! ### The gap law on `ℝ≥0` -/

/-- The renewal measure of the Sibuya gap law on `ℝ≥0` is the image of that of the law on `ℕ`. -/
private theorem renewalMeasure_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)).renewalMeasure =
      (sibuyaMeasure α).renewalMeasure.map ((↑) : ℕ → ℝ≥0) := by
  have := isProbabilityMeasure_sibuyaMeasure hα0 hα1
  exact (map_renewalMeasure _ (Nat.castAddMonoidHom ℝ≥0) (measurable_of_countable _)).symm

/-- The renewal masses of the Sibuya gap law on `ℝ≥0`:
`U({n}) = Ring.multichoose α n = Γ(n + α) / (n! Γ(α))`. -/
theorem renewalMeasure_map_cast_sibuyaMeasure_real_singleton (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)).renewalMeasure.real {(n : ℝ≥0)} =
      Ring.multichoose α n := by
  rw [renewalMeasure_map_cast_sibuyaMeasure hα0 hα1, map_measureReal_apply
    (measurable_of_countable _) (measurableSet_singleton _),
    ← renewalMeasure_sibuyaMeasure_real_singleton hα0 hα1]
  congr 1
  ext k
  simp

/-- The renewal function of the Sibuya gap law on `ℝ≥0`:
`U([0, x]) = Ring.multichoose (1 + α) ⌊x⌋₊`. -/
theorem renewalMeasure_map_cast_sibuyaMeasure_real_Iic (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ≥0) :
    ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)).renewalMeasure.real (Iic x) =
      Ring.multichoose (1 + α) ⌊x⌋₊ := by
  rw [renewalMeasure_map_cast_sibuyaMeasure hα0 hα1, map_measureReal_apply
    (measurable_of_countable _) measurableSet_Iic, ← renewalMeasure_sibuyaMeasure_real_Iic hα0 hα1]
  congr 1
  ext k
  simp [Nat.le_floor_iff]

/-- The tail of the Sibuya gap law at `x ≥ 0` is `Ring.multichoose (1 - α) ⌊x⌋₊`. -/
theorem tailFn_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) x = Ring.multichoose (1 - α) ⌊x⌋₊ := by
  rw [tailFn_def, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_lt measurable_const measurable_coe_nnreal_real),
    ← sibuyaMeasure_real_Ioi hα0 hα1]
  congr 1
  ext k
  simp [Nat.floor_lt hx]

/-- For `0 < α < 1` the tail of the Sibuya gap law is asymptotic to `x ^ (-α) / Γ(1 - α)`. -/
theorem tendsto_tailFn_map_cast_sibuyaMeasure_div_rpow (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x ↦ tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) x / x ^ (-α)) atTop
      (𝓝 (Real.Gamma (1 - α))⁻¹) := by
  have h1 := (tendsto_multichoose_div_rpow (1 - α)).comp (tendsto_nat_floor_atTop (α := ℝ))
  have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).rpow_const (p := -α) (.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  have h := h1.mul h2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hfl : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx
  rw [Function.comp_apply, tailFn_map_cast_sibuyaMeasure hα0 hα1.le (by linarith),
    sub_sub_cancel_left, Real.div_rpow hfl.le (by linarith), div_mul_div_cancel₀
      (Real.rpow_pos_of_pos hfl _).ne']

/-- For `0 < α < 1` the tail of the Sibuya gap law is regularly varying with index `-α`. -/
theorem isRegularlyVarying_tailFn_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α < 1) :
    IsRegularlyVarying (-α) (tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0))) :=
  (isRegularlyVarying_rpow (-α)).of_tendsto_div
    (tendsto_tailFn_map_cast_sibuyaMeasure_div_rpow hα0 hα1)
    (inv_pos.2 (Real.Gamma_pos_of_pos (sub_pos.2 hα1)))

/-- The Laplace transform of the Sibuya gap law is `1 - (1 - e ^ (-s)) ^ α` for `s ≥ 0`. -/
theorem laplaceTransform_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) s =
      1 - (1 - Real.exp (-s)) ^ α := by
  rw [laplaceTransform_apply, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop), ← pgf_sibuyaMeasure hα0 hα1 (t := Real.exp (-s))
      (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith)), pgf_def]
  simp only [NNReal.coe_natCast, id_eq, ← neg_mul, ← Real.exp_natCast_mul, mul_comm]

/-- The greatest lattice span of the Sibuya gap law is `1`: the law is carried by `ℕ` and charges
`1`. -/
theorem isGreatest_setOf_isLatticeSpan_map_cast_sibuyaMeasure (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGreatest {b | ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)).IsLatticeSpan b} 1 := by
  refine IsLatticeSpan.isGreatest_of_measure_singleton_pos
    (isLatticeSpan_iff.2 ⟨one_pos, ?_⟩) ?_
  · refine (ae_map_iff (measurable_of_countable _).aemeasurable
      (countable_range _).measurableSet).2 (.of_forall fun k ↦ ⟨k, by simp⟩)
  · have hpre : ((↑) : ℕ → ℝ≥0) ⁻¹' {1} = {1} := by ext; simp
    rw [map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
      sibuyaMeasure_singleton hα0 hα1]
    simpa using hα0

/-! ### The strong renewal limit -/

/-- **The strong renewal theorem for the Sibuya laws.** For every `0 < α < 1`, the renewal masses
`U({n})` and the tail `T(n)` of the Sibuya gap law satisfy `n U({n}) T(n) → sin(πα)/π`. -/
theorem tendsto_mul_renewalMeasure_map_cast_sibuyaMeasure_mul_tailFn (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ n *
        ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)).renewalMeasure.real {(n : ℝ≥0)} *
        tailFn ((sibuyaMeasure α).map ((↑) : ℕ → ℝ≥0)) n) atTop
      (𝓝 (Real.sin (Real.pi * α) / Real.pi)) := by
  have h := (tendsto_multichoose_div_rpow α).mul (tendsto_multichoose_div_rpow (1 - α))
  rw [← mul_inv, Real.Gamma_mul_Gamma_one_sub, inv_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [renewalMeasure_map_cast_sibuyaMeasure_real_singleton hα0 hα1.le,
    tailFn_map_cast_sibuyaMeasure hα0 hα1.le n.cast_nonneg, Nat.floor_natCast, div_mul_div_comm,
    ← Real.rpow_add hn', show α - 1 + (1 - α - 1) = -1 by ring, Real.rpow_neg_one, div_inv_eq_mul]
  ring

end Probability

end TauCeti
