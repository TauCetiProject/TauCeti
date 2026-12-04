/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted power means

The weighted power mean uses the geometric mean at exponent zero and the usual root of
weighted powers otherwise. For entries positive on nonzero-weight support and nonnegative
weights of total mass one, it is monotone in its real exponent, including negative and zero
exponents.
The comparison is strict exactly when two positive-weight entries differ. The mean is
continuous in its exponent; the derivative of the logarithm of the moment sum supplies
the limit at zero. It is monotone and positively homogeneous in the entries, lies between
the smallest and the largest entry of positive weight, and tends to these extremes as the
exponent tends to `-∞` and `∞`.

The strict comparison of positive exponents uses Mathlib's
`StrictConvexOn.map_sum_lt_iff_of_nonneg` for the strictly convex real-power function.
The comparison with exponent zero uses Mathlib's
`Real.geom_mean_lt_arith_mean_weighted_iff_of_nonneg`, the strict weighted AM–GM criterion.
The limit at `∞` squeezes the mean between `w j ^ r⁻¹ max x` and `(∑ w) ^ r⁻¹ max x`; the
limit at `-∞` follows through `TauCeti.powerMean_neg`. The squeeze is adapted from
`tendsto_weighted_sum_rpow_rpow_inv_atTop` in `DLMF/AlgebraicAnalytic/Algebra/Means.lean` of the
project `lean-DLMF` (https://github.com/bjbraams/lean-DLMF).

## Main results

* `TauCeti.powerMean_le_powerMean`: the comparison for all real exponents.
* `TauCeti.powerMean_lt_powerMean_iff`: the strictness criterion on the support of the weights.
* `TauCeti.powerMean_eq_powerMean_iff`: equality exactly for constant supported entries.
* `TauCeti.continuous_powerMean`: continuity across the geometric-mean case.
* `TauCeti.le_powerMean_of_forall_le`, `TauCeti.powerMean_le_of_forall_le`: internality.
* `TauCeti.powerMean_smul`: positive homogeneity in the entries.
* `TauCeti.tendsto_powerMean_atTop`, `TauCeti.tendsto_powerMean_atBot`,
  `TauCeti.tendsto_powerMean_atTop_atBot`: for nonnegative weights, not necessarily of total
  mass one, the limits at `±∞` are the largest and the smallest entry of nonzero weight.

## References

Hardy, Littlewood and Pólya, *Inequalities*, Theorem 16. NIST Digital Library of Mathematical
Functions, equations 1.2.23 and 1.2.24, for the limits at `±∞`.
-/

public section

open Finset Filter Topology

namespace TauCeti

variable {ι : Type*}

open Classical in
private noncomputable def supportData (w x : ι → ℝ) (i : ι) : ℝ :=
  if w i = 0 then 1 else x i

private theorem supportData_of_ne_zero (w x : ι → ℝ) (i : ι) (hi : w i ≠ 0) :
    supportData w x i = x i := by simp [supportData, hi]

private theorem supportData_property {w x : ι → ℝ} {P : ℝ → Prop} (h1 : P 1)
    (hx : ∀ i, w i ≠ 0 → P (x i)) (i : ι) : P (supportData w x i) := by
  classical
  by_cases hi : w i = 0
  · simpa [supportData, hi] using h1
  · simpa [supportData, hi] using hx i hi

variable [Fintype ι]

open Classical in
/-- The weighted power mean, with the geometric mean at exponent zero. -/
noncomputable def powerMean (w x : ι → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then ∏ i, x i ^ w i else (∑ i, w i * x i ^ r) ^ r⁻¹

/-- The defining formula for the power mean, including exponent zero. -/
theorem powerMean_def (w x : ι → ℝ) (r : ℝ) :
    powerMean w x r = if r = 0 then ∏ i, x i ^ w i else (∑ i, w i * x i ^ r) ^ r⁻¹ := by
  rw [powerMean]

/-- Changing entries at zero weights does not change the power mean. -/
theorem powerMean_congr {w x y : ι → ℝ} (hxy : ∀ i, w i ≠ 0 → x i = y i) (r : ℝ) :
    powerMean w x r = powerMean w y r := by
  simp only [powerMean_def]
  split
  · apply prod_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hxy i hi]
  · congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hxy i hi]

private theorem powerMean_supportData (w x : ι → ℝ) :
    powerMean w (supportData w x) = powerMean w x := by
  funext r
  exact powerMean_congr (fun i hi ↦ supportData_of_ne_zero w x i hi) r

private theorem sum_mul_supportData_rpow (w x : ι → ℝ) (r : ℝ) :
    (∑ i, w i * supportData w x i ^ r) = ∑ i, w i * x i ^ r := by
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [supportData_of_ne_zero w x i hi]

/-- The power mean at exponent zero is the weighted geometric mean. -/
@[simp] theorem powerMean_zero (w x : ι → ℝ) : powerMean w x 0 = ∏ i, x i ^ w i := by
  simp [powerMean]

/-- Formula for the power mean at a nonzero exponent. -/
theorem powerMean_of_ne_zero (w x : ι → ℝ) {r : ℝ} (hr : r ≠ 0) :
    powerMean w x r = (∑ i, w i * x i ^ r) ^ r⁻¹ := by
  simp [powerMean, hr]

/-- The power mean at exponent one is the weighted arithmetic mean. -/
@[simp] theorem powerMean_one (w x : ι → ℝ) : powerMean w x 1 = ∑ i, w i * x i := by
  simp [powerMean]

/-- The power mean at exponent minus one is the weighted harmonic mean. -/
@[simp] theorem powerMean_neg_one (w x : ι → ℝ) :
    powerMean w x (-1) = (∑ i, w i / x i)⁻¹ := by
  simp [powerMean, Real.rpow_neg_one, div_eq_mul_inv]

/-- A power mean is positive when the weights are nonnegative with positive total mass and
the entries at positive weights are positive. -/
theorem powerMean_pos {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hwpos : 0 < ∑ i, w i)
    (hx : ∀ i, 0 < w i → 0 < x i) (r : ℝ) : 0 < powerMean w x r := by
  by_cases hr : r = 0
  · subst r
    rw [powerMean_zero]
    apply prod_pos
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · exact Real.rpow_pos_of_pos (hx i (lt_of_le_of_ne (hw i) (Ne.symm hi))) _
  · rw [powerMean_of_ne_zero w x hr]
    exact Real.rpow_pos_of_pos
      (Real.sum_mul_rpow_pos univ (fun i _ ↦ hw i) hwpos (fun i _ ↦ hx i) r) _

/-- For nonnegative weights and supported entries, negating the exponent is equivalent to
inverting both entries and the resulting mean. -/
theorem powerMean_neg {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) (r : ℝ) :
    powerMean w x (-r) = (powerMean w (fun i ↦ (x i)⁻¹) r)⁻¹ := by
  by_cases hr : r = 0
  · subst r
    simp only [neg_zero, powerMean_zero, ← prod_inv_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · rw [Real.inv_rpow (hx i hi), inv_inv]
  · rw [powerMean_of_ne_zero w x (neg_ne_zero.mpr hr),
      powerMean_of_ne_zero _ _ hr, inv_neg]
    simp_rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.inv_rpow (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i)
      (fun i _ hi ↦ inv_nonneg.mpr (hx i hi.ne')) r) _

/-- The geometric mean commutes with taking a common real power when the supported entries
are nonnegative; signed weights are allowed. -/
theorem powerMean_zero_rpow (w : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) (s : ℝ) :
    powerMean w x 0 ^ s = powerMean w (fun i ↦ x i ^ s) 0 := by
  simp only [powerMean_zero]
  have hterm (i : ι) : 0 ≤ x i ^ w i := by
    by_cases hi : w i = 0
    · simp [hi]
    · exact Real.rpow_nonneg (hx i hi) _
  rw [← Real.finsetProd_rpow univ _ (fun i _ ↦ hterm i)]
  apply prod_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [← Real.rpow_mul (hx i hi), ← Real.rpow_mul (hx i hi), mul_comm]

/-- For nonnegative weights and supported entries, taking the nonzero defining power recovers
the weighted sum of powers. -/
theorem powerMean_rpow {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, w i ≠ 0 → 0 ≤ x i)
    {r : ℝ} (hr : r ≠ 0) : powerMean w x r ^ r = ∑ i, w i * x i ^ r := by
  rw [powerMean_of_ne_zero w x hr,
    ← Real.rpow_mul (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i)
      (fun i _ hi ↦ hx i hi.ne') r),
    inv_mul_cancel₀ hr, Real.rpow_one]


private theorem powerMean_rpow_lt_sum {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hne : ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    powerMean w x r ^ s < ∑ i, w i * x i ^ s := by
  let y := supportData w x
  have hy : ∀ i, 0 ≤ y i := supportData_property zero_le_one hx
  rw [← sum_mul_supportData_rpow w x s, ← powerMean_supportData w x]
  have hconv := strictConvexOn_rpow ((lt_div_iff₀ hr).mpr (by simpa using hrs))
  have hstrict := hconv.map_sum_lt_iff_of_nonneg (t := univ) (p := fun i ↦ y i ^ r)
      (fun i _ ↦ hw i) hw1 (fun i _ ↦ Real.rpow_nonneg (hy i) r)
  obtain ⟨i, j, hi, hj, hij⟩ := hne
  have hne' : y i ≠ y j := by
    simpa [y, supportData_of_ne_zero w x i hi.ne', supportData_of_ne_zero w x j hj.ne'] using hij
  have h := hstrict.mpr ⟨i, mem_univ i, j, mem_univ j, hi.ne', hj.ne',
    ((Real.rpow_left_injOn hr.ne').ne_iff (hy i) (hy j)).mpr hne'⟩
  simp only [smul_eq_mul] at h
  have hmean : 0 ≤ powerMean w y r := by
    rw [powerMean_of_ne_zero w y hr.ne']
    exact Real.rpow_nonneg
      (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i) (fun i _ _ ↦ hy i) r) _
  have hexp : r * (s / r) = s := by field_simp
  have heq : powerMean w y r ^ s = (∑ i, w i * y i ^ r) ^ (s / r) := by
    rw [← powerMean_rpow hw (fun i _ ↦ hy i) hr.ne', ← Real.rpow_mul hmean, hexp]
  rw [heq]
  convert h using 1
  apply sum_congr rfl
  intro i _
  rw [← Real.rpow_mul (hy i), hexp]

private theorem powerMean_zero_lt_of_pos {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {s : ℝ} (hs : 0 < s)
    (hne : ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) : powerMean w x 0 < powerMean w x s := by
  let y := supportData w x
  have hy : ∀ i, 0 ≤ y i := supportData_property zero_le_one hx
  rw [← powerMean_supportData w x]
  have hzero : 0 ≤ powerMean w y 0 := by
    rw [powerMean_zero]
    exact prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) _
  have hsmean : 0 ≤ powerMean w y s := by
    rw [powerMean_of_ne_zero w y hs.ne']
    exact Real.rpow_nonneg
      (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i) (fun i _ _ ↦ hy i) s) _
  apply (Real.rpow_lt_rpow_iff hzero hsmean hs).mp
  rw [powerMean_zero_rpow w (fun i _ ↦ hy i), powerMean_zero,
    powerMean_rpow hw (fun i _ ↦ hy i) hs.ne']
  apply (Real.geom_mean_lt_arith_mean_weighted_iff_of_nonneg univ w (fun i ↦ y i ^ s)
    (fun i _ ↦ hw i) hw1 (fun i _ ↦ Real.rpow_nonneg (hy i) s)).mpr
  obtain ⟨i, j, hi, hj, hij⟩ := hne
  have hne' : y i ≠ y j := by
    simpa [y, supportData_of_ne_zero w x i hi.ne', supportData_of_ne_zero w x j hj.ne'] using hij
  exact ⟨i, mem_univ i, j, mem_univ j, hi.ne', hj.ne',
    ((Real.rpow_left_injOn hs.ne').ne_iff (hy i) (hy j)).mpr hne'⟩

private theorem powerMean_lt_of_nonconstant {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, w i ≠ 0 → 0 < x i) {r s : ℝ} (hrs : r < s)
    (hne : ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) : powerMean w x r < powerMean w x s := by
  have hmass : 0 < ∑ i, w i := by rw [hw1]; exact zero_lt_one
  have hnonneg {y : ι → ℝ} (hy : ∀ i, w i ≠ 0 → 0 < y i)
      (hne : ∃ i j, 0 < w i ∧ 0 < w j ∧ y i ≠ y j)
      {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : powerMean w y a < powerMean w y b := by
    rcases ha.eq_or_lt with rfl | ha
    · exact powerMean_zero_lt_of_pos hw hw1 (fun i hi ↦ (hy i hi).le) hab hne
    · have hb := ha.trans hab
      apply (Real.rpow_lt_rpow_iff (powerMean_pos hw hmass (fun i hi ↦ hy i hi.ne') a).le
        (powerMean_pos hw hmass (fun i hi ↦ hy i hi.ne') b).le hb).mp
      rw [powerMean_rpow hw (fun i hi ↦ (hy i hi).le) hb.ne']
      exact powerMean_rpow_lt_sum hw hw1 (fun i hi ↦ (hy i hi).le) ha hab hne
  have hnonpos {a b : ℝ} (hab : a < b) (hb : b ≤ 0) :
      powerMean w x a < powerMean w x b := by
    have hxinv : ∀ i, w i ≠ 0 → 0 < (x i)⁻¹ := fun i hi ↦ inv_pos.mpr (hx i hi)
    have hneinv : ∃ i j, 0 < w i ∧ 0 < w j ∧ (x i)⁻¹ ≠ (x j)⁻¹ := by
      obtain ⟨i, j, hi, hj, hij⟩ := hne
      exact ⟨i, j, hi, hj, fun heq ↦ hij (inv_inj.mp heq)⟩
    have h := hnonneg hxinv hneinv (neg_nonneg.mpr hb) (neg_lt_neg hab)
    have hinv := (inv_lt_inv₀ (powerMean_pos hw hmass (fun i hi ↦ hxinv i hi.ne') (-a))
      (powerMean_pos hw hmass (fun i hi ↦ hxinv i hi.ne') (-b))).mpr h
    simpa only [← powerMean_neg hw (fun i hi ↦ (hx i hi).le), neg_neg] using hinv
  by_cases hr : 0 ≤ r
  · exact hnonneg hx hne hr hrs
  · by_cases hs : s ≤ 0
    · exact hnonpos hrs hs
    · exact (hnonpos (lt_of_not_ge hr) le_rfl).trans
        (hnonneg hx hne le_rfl (lt_of_not_ge hs))

/-- For weights of total mass one, if every nonzero-weight entry equals a nonnegative
constant, the power mean equals that constant. -/
theorem powerMean_eq_of_eq_on_support {w x : ι → ℝ} (hw1 : ∑ i, w i = 1) {c : ℝ}
    (hc : 0 ≤ c) (hx : ∀ i, w i ≠ 0 → x i = c) (r : ℝ) : powerMean w x r = c := by
  have hterm (i : ι) : x i ^ w i = c ^ w i := by
    by_cases hi : w i = 0
    · simp [hi]
    · rw [hx i hi]
  by_cases hr : r = 0
  · subst r
    rw [powerMean_zero]
    simp only [hterm]
    rcases hc.eq_or_lt with rfl | hc
    · have hex : ∃ i, w i ≠ 0 := by
        by_contra! hz
        have : ∑ i, w i = 0 := by simp [hz]
        linarith
      obtain ⟨i, hi⟩ := hex
      exact prod_eq_zero (mem_univ i) (Real.zero_rpow hi)
    · rw [← Real.rpow_sum_of_pos hc, hw1, Real.rpow_one]
  · rw [powerMean_of_ne_zero w x hr]
    have hsum : (∑ i, w i * x i ^ r) = c ^ r :=
      Real.arith_mean_weighted_of_constant univ w (fun i ↦ x i ^ r) (c ^ r) hw1
        (fun i _ hi ↦ by rw [hx i hi])
    rw [hsum, ← Real.rpow_mul hc, mul_inv_cancel₀ hr, Real.rpow_one]

private theorem powerMean_eq_of_not_nonconstant {w x : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 ≤ x i)
    (hconst : ¬ ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (r s : ℝ) :
    powerMean w x r = powerMean w x s := by
  push Not at hconst
  have hmass : 0 < ∑ i, w i := by rw [hw1]; exact zero_lt_one
  obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun i _ ↦ hw i)).mp hmass
  have hc (i : ι) (hi : w i ≠ 0) : x i = x j :=
    hconst i j (lt_of_le_of_ne (hw i) hi.symm) hj
  rw [powerMean_eq_of_eq_on_support hw1 (hx j hj) hc r,
    powerMean_eq_of_eq_on_support hw1 (hx j hj) hc s]

/-- The power-mean inequality is strict exactly when two positive-weight entries differ. -/
theorem powerMean_lt_powerMean_iff {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, w i ≠ 0 → 0 < x i) {r s : ℝ} (hrs : r < s) :
    powerMean w x r < powerMean w x s ↔ ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j := by
  refine ⟨?_, powerMean_lt_of_nonconstant hw hw1 hx hrs⟩
  intro hlt
  by_contra hconst
  exact hlt.ne (powerMean_eq_of_not_nonconstant hw hw1 (fun i hi ↦ (hx i hi.ne').le) hconst r s)

/-- **The power-mean inequality**, for arbitrary ordered real exponents. -/
theorem powerMean_le_powerMean {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) {r s : ℝ} (hrs : r ≤ s) : powerMean w x r ≤ powerMean w x s := by
  rcases hrs.eq_or_lt with rfl | hrs
  · exact le_rfl
  by_cases hne : ∃ i j, 0 < w i ∧ 0 < w j ∧ x i ≠ x j
  · exact (powerMean_lt_of_nonconstant hw hw1 hx hrs hne).le
  · exact (powerMean_eq_of_not_nonconstant hw hw1 (fun i hi ↦ (hx i hi.ne').le) hne r s).le

/-- For distinct ordered exponents, normalized nonnegative weights and positive supported entries,
the power means are equal exactly when the entries are constant on the nonzero-weight support. -/
theorem powerMean_eq_powerMean_iff {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hx : ∀ i, w i ≠ 0 → 0 < x i) {r s : ℝ} (hrs : r < s) :
    powerMean w x r = powerMean w x s ↔ ∀ i, w i ≠ 0 → ∀ j, w j ≠ 0 → x i = x j := by
  constructor
  · intro heq i hi j hj
    by_contra hne
    have hlt := (powerMean_lt_powerMean_iff hw hw1 hx hrs).mpr
      ⟨i, j, lt_of_le_of_ne (hw i) hi.symm, lt_of_le_of_ne (hw j) hj.symm, hne⟩
    exact hlt.ne heq
  · intro hconst
    apply powerMean_eq_of_not_nonconstant hw hw1 (fun i hi ↦ (hx i hi.ne').le)
    rintro ⟨i, j, hi, hj, hij⟩
    exact hij (hconst i hi.ne' j hj.ne')

/-- For entries positive on nonzero-weight support, the weighted geometric mean is the
exponential of the weighted logarithms. Signed weights are allowed. -/
theorem powerMean_zero_eq_exp (w : ι → ℝ) {x : ι → ℝ} (hx : ∀ i, w i ≠ 0 → 0 < x i) :
    powerMean w x 0 = Real.exp (∑ i, w i * Real.log (x i)) := by
  rw [powerMean_zero, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [Real.rpow_def_of_pos (hx i hi), mul_comm]

/-- For weights of total mass one and entries positive on nonzero-weight support, the power
mean is continuous at exponent zero. Signed weights are allowed. -/
theorem continuousAt_powerMean_zero {w x : ι → ℝ} (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) : ContinuousAt (powerMean w x) 0 := by
  let y := supportData w x
  have hy : ∀ i, 0 < y i := supportData_property zero_lt_one hx
  rw [← powerMean_supportData w x]
  have hsum : HasDerivAt (fun r : ℝ ↦ ∑ i, w i * y i ^ r)
      (∑ i, w i * Real.log (y i)) 0 := by
    simpa [Finset.sum_apply] using HasDerivAt.fun_sum (u := univ) (fun i _ ↦
      ((hasDerivAt_id (0 : ℝ)).const_rpow (hy i)).const_mul (w i))
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (∑ i, w i * y i ^ r))
      (∑ i, w i * Real.log (y i)) 0 := by
    simpa [hw1] using hsum.log (by simp [hw1])
  have hlim : Filter.Tendsto (fun r : ℝ ↦ r⁻¹ * Real.log (∑ i, w i * y i ^ r))
      (nhdsWithin 0 {0}ᶜ) (nhds (∑ i, w i * Real.log (y i))) := by
    simpa [smul_eq_mul, hw1] using hlog.tendsto_slope_zero
  have hpos : ∀ᶠ r in nhds (0 : ℝ), 0 < ∑ i, w i * y i ^ r :=
    hsum.continuousAt.tendsto.eventually (eventually_gt_nhds (by simp [hw1]))
  rw [continuousAt_iff_punctured_nhds, powerMean_zero_eq_exp w (fun i _ ↦ hy i)]
  apply (Real.continuous_exp.continuousAt.tendsto.comp hlim).congr'
  filter_upwards [self_mem_nhdsWithin, hpos.filter_mono nhdsWithin_le_nhds] with r hr hpr
  have hr0 : r ≠ 0 := Set.mem_compl_singleton_iff.mp hr
  rw [powerMean_of_ne_zero w y hr0, Real.rpow_def_of_pos hpr]
  simp only [Function.comp_apply, mul_comm]

/-- For normalized nonnegative weights and positive supported entries, the weighted power mean
is continuous in its exponent, including at zero. -/
theorem continuous_powerMean {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) : Continuous (powerMean w x) := by
  let y := supportData w x
  have hy : ∀ i, 0 < y i := supportData_property zero_lt_one hx
  rw [← powerMean_supportData w x]
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    exact continuousAt_powerMean_zero hw1 (fun i _ ↦ hy i)
  · have hsum : ContinuousAt (fun t : ℝ ↦ ∑ i, w i * y i ^ t) r := by
      apply tendsto_finsetSum
      intro i _
      exact (continuousAt_const.rpow continuousAt_id (Or.inl (hy i).ne')).const_mul (w i)
    have hcont := hsum.rpow (continuousAt_inv₀ hr)
      (Or.inl (Real.sum_mul_rpow_pos univ (fun i _ ↦ hw i)
        (by rw [hw1]; exact zero_lt_one) (fun i _ _ ↦ hy i) r).ne')
    apply hcont.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact powerMean_of_ne_zero w y ht

/-- For nonnegative weights, the power mean is monotone in the entries of nonzero weight. -/
theorem powerMean_le_powerMean_of_forall_le {w x y : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) (hxy : ∀ i, w i ≠ 0 → x i ≤ y i) (r : ℝ) :
    powerMean w x r ≤ powerMean w y r := by
  by_cases hsupp : ∃ j, w j ≠ 0
  swap
  · push Not at hsupp
    exact (powerMean_congr (fun i hi ↦ absurd (hsupp i) hi) r).le
  obtain ⟨j, hj⟩ := hsupp
  have hy (i : ι) (hi : w i ≠ 0) : 0 < y i := (hx i hi).trans_le (hxy i hi)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [powerMean_of_ne_zero w x hr.ne, powerMean_of_ne_zero w y hr.ne]
    have hmass : 0 < ∑ i, w i :=
      (lt_of_le_of_ne (hw j) (Ne.symm hj)).trans_le
        (single_le_sum (fun i _ ↦ hw i) (mem_univ j))
    refine Real.rpow_le_rpow_of_nonpos
      (Real.sum_mul_rpow_pos univ (fun i _ ↦ hw i) hmass (fun i _ hi ↦ hy i hi.ne') r)
      (sum_le_sum fun i _ ↦ ?_) (inv_nonpos.mpr hr.le)
    by_cases hi : w i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hx i hi) (hxy i hi) hr.le) (hw i)
  · rw [powerMean_zero, powerMean_zero]
    refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_ <;> by_cases hi : w i = 0
    · simp [hi]
    · exact Real.rpow_nonneg (hx i hi).le _
    · simp [hi]
    · exact Real.rpow_le_rpow (hx i hi).le (hxy i hi) (hw i)
  · rw [powerMean_of_ne_zero w x hr.ne', powerMean_of_ne_zero w y hr.ne']
    refine Real.rpow_le_rpow
      (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i) (fun i _ hi ↦ (hx i hi.ne').le) r)
      (sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hr.le)
    by_cases hi : w i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i hi).le (hxy i hi) hr.le) (hw i)

/-- A power mean with normalized nonnegative weights is at most every upper bound of the
entries of nonzero weight. -/
theorem powerMean_le_of_forall_le {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) {c : ℝ} (hc : ∀ i, w i ≠ 0 → x i ≤ c) (r : ℝ) :
    powerMean w x r ≤ c := by
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := w) (by simp [hw1])
  calc powerMean w x r ≤ powerMean w (fun _ ↦ c) r := powerMean_le_powerMean_of_forall_le hw hx hc r
    _ = c := powerMean_eq_of_eq_on_support hw1 ((hx j hj).le.trans (hc j hj)) (fun _ _ ↦ rfl) r

/-- A power mean with normalized nonnegative weights is at least every lower bound of the
entries of nonzero weight. -/
theorem le_powerMean_of_forall_le {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) {c : ℝ} (hc : ∀ i, w i ≠ 0 → c ≤ x i) (r : ℝ) :
    c ≤ powerMean w x r := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact hc0.trans (powerMean_pos hw (by simp [hw1]) (fun i hi ↦ hx i hi.ne') r).le
  · calc c = powerMean w (fun _ ↦ c) r :=
          (powerMean_eq_of_eq_on_support hw1 hc0.le (fun _ _ ↦ rfl) r).symm
      _ ≤ powerMean w x r := powerMean_le_powerMean_of_forall_le hw (fun _ _ ↦ hc0) hc r

/-- Power means with normalized nonnegative weights are positively homogeneous in the
entries. -/
theorem powerMean_smul {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    powerMean w (k • x) r = k * powerMean w x r := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hterm (i : ι) : (k • x) i ^ w i = k ^ w i * x i ^ w i := by
      by_cases hi : w i = 0
      · simp [hi]
      · exact Real.mul_rpow hk (hx i hi)
    rw [powerMean_zero, powerMean_zero, prod_congr rfl fun i _ ↦ hterm i, prod_mul_distrib,
      ← Real.rpow_sum_of_nonneg hk fun i _ ↦ hw i, hw1, Real.rpow_one]
  · have hterm (i : ι) : w i * (k • x) i ^ r = k ^ r * (w i * x i ^ r) := by
      by_cases hi : w i = 0
      · simp [hi]
      · rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hk (hx i hi), mul_left_comm]
    rw [powerMean_of_ne_zero _ _ hr, powerMean_of_ne_zero _ _ hr, sum_congr rfl fun i _ ↦ hterm i,
      ← mul_sum, Real.mul_rpow (Real.rpow_nonneg hk r)
        (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i) (fun i _ hi ↦ hx i hi.ne') r),
      Real.rpow_rpow_inv hk hr]

/-- At a positive exponent `r`, one entry of nonzero weight bounds the power mean from below
by `w j ^ r⁻¹ * x j`. -/
private theorem rpow_inv_mul_le_powerMean {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {j : ι} (hj : w j ≠ 0) {r : ℝ} (hr : 0 < r) :
    w j ^ r⁻¹ * x j ≤ powerMean w x r := by
  have hxj := hx j hj
  rw [powerMean_of_ne_zero w x hr.ne', ← Real.rpow_rpow_inv hxj hr.ne',
    ← Real.mul_rpow (hw j) (Real.rpow_nonneg hxj r)]
  refine Real.rpow_le_rpow (mul_nonneg (hw j) (Real.rpow_nonneg hxj r))
    (single_le_sum (f := fun i ↦ w i * x i ^ r) (fun i _ ↦ ?_) (mem_univ j))
    (inv_nonneg.mpr hr.le)
  by_cases hi : w i = 0
  · simp [hi]
  · exact mul_nonneg (hw i) (Real.rpow_nonneg (hx i hi) r)

/-- At a positive exponent `r`, the power mean is at most `(∑ i, w i) ^ r⁻¹ * c` for every
nonnegative upper bound `c` of the entries of nonzero weight. -/
private theorem powerMean_le_rpow_inv_mul {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {c : ℝ} (hc : ∀ i, w i ≠ 0 → x i ≤ c) (hc0 : 0 ≤ c) {r : ℝ}
    (hr : 0 < r) : powerMean w x r ≤ (∑ i, w i) ^ r⁻¹ * c := by
  rw [powerMean_of_ne_zero w x hr.ne']
  calc (∑ i, w i * x i ^ r) ^ r⁻¹ ≤ (∑ i, w i * c ^ r) ^ r⁻¹ := by
        refine Real.rpow_le_rpow
          (Real.sum_mul_rpow_nonneg univ (fun i _ ↦ hw i) (fun i _ hi ↦ hx i hi.ne') r)
          (sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hr.le)
        by_cases hi : w i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i hi) (hc i hi) hr.le) (hw i)
    _ = (∑ i, w i) ^ r⁻¹ * c := by
        rw [← sum_mul, Real.mul_rpow (sum_nonneg fun i _ ↦ hw i) (Real.rpow_nonneg hc0 r),
          Real.rpow_rpow_inv hc0 hr.ne']

/-- For nonnegative weights, not necessarily of total mass one, and entries nonnegative on the
support of the weights, the power mean tends to the largest entry of nonzero weight as the
exponent tends to `∞`. -/
theorem tendsto_powerMean_atTop {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 ≤ x i) {j : ι} (hj : w j ≠ 0) (hmax : ∀ i, w i ≠ 0 → x i ≤ x j) :
    Tendsto (powerMean w x) atTop (𝓝 (x j)) := by
  have hW : ∑ i, w i ≠ 0 := ((lt_of_le_of_ne (hw j) (Ne.symm hj)).trans_le
    (single_le_sum (fun i _ ↦ hw i) (mem_univ j))).ne'
  -- Both bounds have the form `c ^ r⁻¹ * x j` with `c ≠ 0`, which tends to `x j`.
  have hlim {c : ℝ} (hc : c ≠ 0) : Tendsto (fun r : ℝ ↦ c ^ r⁻¹ * x j) atTop (𝓝 (x j)) := by
    simpa using (Real.tendsto_const_rpow_inv_atTop hc).mul_const (x j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim hj) (hlim hW) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with r hr
  · exact rpow_inv_mul_le_powerMean hw hx hj hr
  · exact powerMean_le_rpow_inv_mul hw hx hmax (hx j hj) hr

/-- For nonnegative weights, not necessarily of total mass one, and entries positive on the
support of the weights, the power mean tends to the smallest entry of nonzero weight as the
exponent tends to `-∞`. -/
theorem tendsto_powerMean_atBot {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, w i ≠ 0 → 0 < x i) {j : ι} (hj : w j ≠ 0) (hmin : ∀ i, w i ≠ 0 → x j ≤ x i) :
    Tendsto (powerMean w x) atBot (𝓝 (x j)) := by
  have hinv := (tendsto_powerMean_atTop hw (fun i hi ↦ (inv_pos.mpr (hx i hi)).le) hj
    fun i hi ↦ (inv_le_inv₀ (hx i hi) (hx j hj)).mpr (hmin i hi)).comp tendsto_neg_atBot_atTop
  rw [← inv_inv (x j)]
  refine (hinv.inv₀ (inv_ne_zero (hx j hj).ne')).congr fun r ↦ ?_
  rw [Function.comp_apply, ← powerMean_neg hw fun i hi ↦ (hx i hi).le, neg_neg]

/-- For positive weights, not necessarily of total mass one, and positive entries, the power
mean tends to the largest entry as the exponent tends to `∞` and to the smallest entry as it
tends to `-∞`. -/
theorem tendsto_powerMean_atTop_atBot [Nonempty ι] {w x : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 < x i) :
    Tendsto (powerMean w x) atTop (𝓝 (univ.sup' univ_nonempty x)) ∧
      Tendsto (powerMean w x) atBot (𝓝 (univ.inf' univ_nonempty x)) := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty x
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty x
  rw [hj, hk]
  exact ⟨tendsto_powerMean_atTop (fun i ↦ (hw i).le) (fun i _ ↦ (hx i).le) (hw j).ne'
      fun i _ ↦ hj ▸ le_sup' x (mem_univ i),
    tendsto_powerMean_atBot (fun i ↦ (hw i).le) (fun i _ ↦ hx i) (hw k).ne'
      fun i _ ↦ hk ▸ inf'_le x (mem_univ i)⟩

end TauCeti
