/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import TauCeti.Analysis.Normed.Field.PartialFraction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Locally uniform trigonometric partial-fraction expansions

The partial-fraction expansions of `π cot (π z)` and of `-π tan (π z)` pair each pole with its
negative:

`π cot (π z) = 1 / z + ∑_{n ≥ 1} (1 / (z - n) + 1 / (z + n))` for `z ∉ ℤ`,

`-π tan (π z) = ∑_{n ≥ 0} (1 / (z - (n + 1/2)) + 1 / (z + (n + 1/2)))` for `z ∉ ℤ + 1/2`

(the first is DLMF, eq. 4.22.3, at the argument `π z`). Both pole families are nonzero and
inverse-square summable, so both paired series converge locally uniformly on all of `ℂ`
(`TauCeti.hasSumLocallyUniformly_one_div_sub_add_one_div_add`).

For the cotangent, this upgrades Mathlib's pointwise expansion `cot_series_rep'` to locally
uniform convergence on the integer complement (`TauCeti.hasSumLocallyUniformlyOn_cotTerm`). For
the tangent, the pointwise expansion off the half-integer multiples `(1/2) ℤ` is the odd-pole part
of the cotangent expansion at `2 z` (`TauCeti.hasSum_cotTerm_two_mul`), with
`cot (2 w) = (cot w - tan w) / 2`. At the integers, where the cotangent expansions do not apply,
both sides are continuous on the complement of `ℤ + 1/2` and agree on a dense subset, so the
expansion holds there too (`TauCeti.hasSum_neg_pi_mul_tan`).

For the cosecant, the paired poles of `π / sin (π z)` alternate in sign:

`π / sin (π z) = 1 / z + ∑_{n ≥ 1} (-1)^n (1 / (z - n) + 1 / (z + n))` for `z ∉ ℤ`.

The pole at zero is separate. The remaining pairs converge absolutely and locally uniformly on the
integer complement. Differentiating the cotangent expansion gives the squared cosecant expansion
`π² / sin² (π z) = ∑_{n ∈ ℤ} 1 / (z - n)²`, with the same convergence and domain.

## Main results

* `TauCeti.hasSumLocallyUniformlyOn_cotTerm`: the cotangent expansion converges locally uniformly
  on `ℂ \ ℤ`.
* `TauCeti.hasSumLocallyUniformlyOn_neg_pi_mul_tan`, `TauCeti.hasSum_neg_pi_mul_tan`: the
  half-integer expansion of `-π tan (π z)`, locally uniformly on `ℂ \ (ℤ + 1/2)` and pointwise.

* `TauCeti.hasSumLocallyUniformlyOn_alternating_cotTerm`, `TauCeti.pi_div_sin_eq_one_div_add_tsum`:
  the paired expansion of `π / sin (π z)`, locally uniformly on `ℂ \ ℤ` and pointwise.
* `TauCeti.hasSumLocallyUniformlyOn_pi_sq_div_sin_sq`, `TauCeti.pi_sq_div_sin_sq_eq_tsum`:
  the integer-indexed expansion of `π² / sin² (π z)`, locally uniformly on `ℂ \ ℤ` and pointwise.
* `TauCeti.hasSum_one_div_sub_sq_add_one_div_add_sq`: the squared cosecant expansion with
  the zero pole removed and the remaining poles paired.
* `TauCeti.hasSum_one_div_sub_sq_add_one_div_add_sq_real`: the paired expansion at real
  arguments, including the removable value at zero.
* `TauCeti.hasSum_two_mul_div_sq_add_two_pi_mul_sq`,
  `TauCeti.hasSum_two_mul_div_sq_add_two_pi_mul_sq_real`: the expansion
  `1 / (e^z - 1) = 1 / z - 1 / 2 + ∑_{n ≥ 1} 2 z / (z² + (2πn)²)` for `e^z ≠ 1`, which is the
  cotangent expansion at `z / (2πi)`, and its form at real arguments.

## References

* [NIST DLMF, §4.22](https://dlmf.nist.gov/4.22).
* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`lemma_abadeuleulmit1` and `lemma_abadeulmit2`][PNT-cosecant], the cosecant expansions.

[PNT-cosecant]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L3649-L4228
-/

public section

open Complex Filter Set
open scoped Real

namespace TauCeti

private theorem cotTerm_poles :
    (∀ᶠ n : ℕ in cofinite, (n : ℂ) + 1 ≠ 0) ∧
      Summable (fun n : ℕ ↦ (‖(n : ℂ) + 1‖ ^ 2)⁻¹) := by
  refine ⟨.of_forall fun n ↦ by exact_mod_cast n.succ_ne_zero, ?_⟩
  have hnorm (n : ℕ) : ‖(n : ℂ) + 1‖ = n + 1 := by exact_mod_cast norm_natCast (n + 1)
  simpa only [hnorm, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)

/-- **The cotangent expansion converges locally uniformly.** The paired series
`∑_{n ≥ 0} (1 / (z - (n + 1)) + 1 / (z + (n + 1)))` of Mathlib's `cot_series_rep'` converges to
`π cot (π z) - 1 / z` locally uniformly on `ℂ \ ℤ`. -/
theorem hasSumLocallyUniformlyOn_cotTerm :
    HasSumLocallyUniformlyOn (fun n z ↦ cotTerm z n) (fun z ↦ π * cot (π * z) - 1 / z)
      integerComplement := by
  have h := hasSumLocallyUniformly_one_div_sub_add_one_div_add cotTerm_poles.1 cotTerm_poles.2
  exact h.hasSumLocallyUniformlyOn.congr_right fun z hz ↦ (cot_series_rep' hz).symm

/-- The half-integer expansion of `-π tan (π z)` at the points `z` with `2 z ∉ ℤ`: it is twice the
odd-pole part of the cotangent expansion at `2 z`. -/
private theorem hasSum_neg_pi_mul_tan_of_two_mul_mem {z : ℂ} (hz : 2 * z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ 1 / (z - (n + 1 / 2)) + 1 / (z + (n + 1 / 2))) (-(π * tan (π * z))) := by
  have hsin : sin (π * z) ≠ 0 ∧ cos (π * z) ≠ 0 := by
    have h := sin_pi_mul_ne_zero hz
    rw [show (π : ℂ) * (2 * z) = 2 * (π * z) by ring, sin_two_mul] at h
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
  convert (hasSum_cotTerm_two_mul hz).mul_left 2 using 1
  · ext n
    have e₁ : 2 * z - (((2 * n : ℕ) : ℂ) + 1) = 2 * (z - (n + 1 / 2)) := by push_cast; ring
    have e₂ : 2 * z + (((2 * n : ℕ) : ℂ) + 1) = 2 * (z + (n + 1 / 2)) := by push_cast; ring
    simp only [cotTerm, e₁, e₂, one_div, mul_inv]
    ring
  · rw [show (π : ℂ) * (2 * z) = 2 * (π * z) by ring, show 2 * z / 2 = z by ring,
      cot_eq_cos_div_sin, cot_eq_cos_div_sin, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul]
    field_simp [hsin.1, hsin.2]
    linear_combination -sin_sq_add_cos_sq (π * z)

/-- **The half-integer expansion of the tangent converges locally uniformly.** The paired series
`∑_{n ≥ 0} (1 / (z - (n + 1/2)) + 1 / (z + (n + 1/2)))` converges to `-π tan (π z)` locally
uniformly on `ℂ \ (ℤ + 1/2)`. -/
theorem hasSumLocallyUniformlyOn_neg_pi_mul_tan :
    HasSumLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ 1 / (z - (n + 1 / 2)) + 1 / (z + (n + 1 / 2)))
      (fun z ↦ -(π * tan (π * z))) {z | ∀ k : ℤ, z ≠ k + 1 / 2} := by
  set U : Set ℂ := {z | ∀ k : ℤ, z ≠ k + 1 / 2}
  have hnorm (n : ℕ) : ‖(n : ℂ) + 1 / 2‖ = n + 1 / 2 := by
    rw [show (n : ℂ) + 1 / 2 = ((n + 1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have ha : ∀ᶠ n : ℕ in cofinite, (n : ℂ) + 1 / 2 ≠ 0 :=
    .of_forall fun n ↦ norm_pos_iff.mp (by rw [hnorm]; positivity)
  have hs : Summable fun n : ℕ ↦ (‖(n : ℂ) + 1 / 2‖ ^ 2)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 4)
    rw [hnorm, ← div_eq_mul_inv, ← one_div, Nat.cast_add, Nat.cast_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := (hasSumLocallyUniformly_one_div_sub_add_one_div_add ha hs).hasSumLocallyUniformlyOn
    (s := U)
  refine h.congr_right ?_
  -- The sum and `-π tan (π z)` are continuous on `U` and agree off `(1/2) ℤ`, a dense set.
  have hterm (n : ℕ) : ContinuousOn
      (fun z : ℂ ↦ 1 / (z - ((n : ℂ) + 1 / 2)) + 1 / (z + ((n : ℂ) + 1 / 2))) U := by
    refine ContinuousOn.add ?_ ?_ <;>
      refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
    · exact sub_ne_zero.mpr (by exact_mod_cast hz n)
    · have := hz (-(n : ℤ) - 1)
      push_cast at this
      exact fun h ↦ this (by linear_combination h)
  have hsum : ContinuousOn
      (fun z ↦ ∑' n : ℕ, (1 / (z - ((n : ℂ) + 1 / 2)) + 1 / (z + ((n : ℂ) + 1 / 2)))) U :=
    (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h).continuousOn
      (Frequently.of_forall fun s ↦ continuousOn_finsetSum s fun n _ ↦ hterm n)
  have htan : ContinuousOn (fun z : ℂ ↦ -(π * tan (π * z))) U := by
    refine fun z hz ↦ (ContinuousAt.continuousWithinAt ?_)
    refine (continuous_const.continuousAt.mul
      ((continuousAt_tan.mpr fun hc ↦ ?_).comp (by fun_prop))).neg
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hc
    exact hz k (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hk))
  set D : Set ℂ := (range fun k : ℤ ↦ (k : ℂ) / 2)ᶜ
  have hDU : D ⊆ U := fun z hz k hk ↦ hz ⟨2 * k + 1, by push_cast; linear_combination -hk⟩
  have hD : Dense D := (countable_range _).dense_compl ℝ
  refine EqOn.of_subset_closure (fun z hz ↦ ?_) hsum htan hDU (by simp [hD.closure_eq])
  exact (hasSum_neg_pi_mul_tan_of_two_mul_mem
    (mem_integerComplement_iff.mpr fun ⟨k, hk⟩ ↦ hz ⟨k, by linear_combination hk / 2⟩)).tsum_eq

/-- **The half-integer expansion of the tangent.** For every `z ∉ ℤ + 1/2`, including the
integers,
`-π tan (π z) = ∑_{n ≥ 0} (1 / (z - (n + 1/2)) + 1 / (z + (n + 1/2)))`. -/
theorem hasSum_neg_pi_mul_tan {z : ℂ} (hz : ∀ k : ℤ, z ≠ k + 1 / 2) :
    HasSum (fun n : ℕ ↦ 1 / (z - (n + 1 / 2)) + 1 / (z + (n + 1 / 2))) (-(π * tan (π * z))) :=
  hasSumLocallyUniformlyOn_neg_pi_mul_tan.hasSum hz

/-! ### Cosecant expansions -/

private theorem hasSum_alternating_cotTerm {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * cotTerm z n) (π / sin (π * z) - 1 / z) := by
  have hz₂ : z / 2 ∈ integerComplement := by
    rintro ⟨k, hk⟩
    exact hz ⟨2 * k, by push_cast; rw [hk]; ring⟩
  have hOdd := (hasSum_cotTerm_two_mul hz).neg
  have hEven := (hasSumLocallyUniformlyOn_cotTerm.hasSum hz₂).div_const 2
  have hOdd' : HasSum (fun k : ℕ ↦ (-1) ^ (2 * k + 1) * cotTerm z (2 * k))
      (-(π * cot (π * z) - π / 2 * cot (π * (z / 2)))) := by
    refine hOdd.congr_fun fun k ↦ ?_
    have hk : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hk.neg_one_pow, neg_one_mul]
  have hEven' : HasSum (fun k : ℕ ↦ (-1) ^ (2 * k + 1 + 1) * cotTerm z (2 * k + 1))
      ((π * cot (π * (z / 2)) - 1 / (z / 2)) / 2) := by
    refine hEven.congr_fun fun k ↦ ?_
    have hk : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [cotTerm_div_two, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
      hk.neg_one_pow, one_mul]
  have h := hOdd'.even_add_odd (f := fun n ↦ (-1) ^ (n + 1) * cotTerm z n) hEven'
  suffices hh : (π / sin (π * z) - 1 / z : ℂ) =
      -(π * cot (π * z) - π / 2 * cot (π * (z / 2))) +
        (π * cot (π * (z / 2)) - 1 / (z / 2)) / 2 by rw [hh]; exact h
  set w : ℂ := π * (z / 2)
  have hdouble : (π : ℂ) * z = 2 * w := by dsimp [w]; ring
  have hpole : (1 / (z / 2)) / 2 = 1 / z := by field_simp [integerComplement.ne_zero hz]
  rw [hdouble, div_eq_mul_one_div, one_div_sin_two_mul]
  linear_combination hpole

/-- The nonzero poles of the cosecant pair with alternating signs, locally uniformly off `ℤ`. -/
theorem hasSumLocallyUniformlyOn_alternating_cotTerm :
    HasSumLocallyUniformlyOn (fun (n : ℕ) z ↦ (-1) ^ (n + 1) * cotTerm z n)
      (fun z ↦ π / sin (π * z) - 1 / z) integerComplement := by
  have hLocal := hasSumLocallyUniformly_mul_one_div_sub_add_one_div_add cotTerm_poles.1
    cotTerm_poles.2 (c := fun n ↦ (-1) ^ (n + 1)) (fun _ ↦ by simp)
  exact hLocal.hasSumLocallyUniformlyOn.congr_right fun z hz ↦
    (hasSum_alternating_cotTerm hz).tsum_eq

/-- The paired partial-fraction expansion of `π / sin (π z)` at a noninteger `z`. -/
theorem pi_div_sin_eq_one_div_add_tsum {z : ℂ} (hz : z ∈ integerComplement) :
    π / sin (π * z) = 1 / z + ∑' n : ℕ, (-1) ^ (n + 1) * cotTerm z n := by
  rw [(hasSumLocallyUniformlyOn_alternating_cotTerm.hasSum hz).tsum_eq]
  ring

/-- The derivative of the paired cotangent summand away from its two poles. -/
theorem hasDerivAt_cotTerm (n : ℕ) {z : ℂ} (hsub : z - (n + 1) ≠ 0)
    (hadd : z + (n + 1) ≠ 0) :
    HasDerivAt (fun w ↦ cotTerm w n)
      (-(1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)) z := by
  have h := (((hasDerivAt_id z).sub_const ((n : ℂ) + 1)).inv hsub).add
    (((hasDerivAt_id z).add_const ((n : ℂ) + 1)).inv hadd)
  simpa only [cotTerm, one_div, neg_div, neg_add, Pi.inv_apply, Pi.add_def, id_eq] using h

private theorem pi_mul_cot_sub_inv_hasDerivAt {z : ℂ} (hz : z ∈ integerComplement) :
    HasDerivAt (fun w : ℂ ↦ π * cot (π * w) - 1 / w)
      (-π ^ 2 / sin (π * z) ^ 2 + 1 / z ^ 2) z := by
  have hcot := (Complex.hasDerivAt_cot_pi_mul (sin_pi_mul_ne_zero hz)).const_mul (π : ℂ)
  have hinv := hasDerivAt_inv (integerComplement.ne_zero hz)
  convert hcot.sub hinv using 1
  · simp only [one_div, Pi.sub_def]
  · ring

/-- The series of squared reciprocals with poles at the integers converges locally uniformly
on `ℂ`, using the totalized values at the poles. -/
theorem hasSumLocallyUniformly_one_div_sub_intCast_sq :
    HasSumLocallyUniformly (fun (n : ℤ) (z : ℂ) ↦ 1 / (z - (n : ℂ)) ^ 2)
      (fun z ↦ ∑' n : ℤ, 1 / (z - (n : ℂ)) ^ 2) := by
  refine hasSumLocallyUniformly_one_div_sub_sq ((eventually_cofinite_ne 0).mono fun n hn ↦ ?_) ?_
  · exact Int.cast_ne_zero.mpr hn
  · simpa only [one_div, Complex.norm_intCast, sq_abs] using
      Real.summable_one_div_int_pow.mpr one_lt_two

/-- Regroup the series of integer-pole inverse squares into the zero term and pairs of opposite
nonzero poles. -/
theorem tsum_one_div_sub_intCast_sq_eq_add_tsum (z : ℂ) :
    (∑' n : ℤ, 1 / (z - (n : ℂ)) ^ 2) =
      1 / z ^ 2 + (∑' n : ℕ, (1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)) := by
  let f : ℤ → ℂ := fun n ↦ 1 / (z - (n : ℂ)) ^ 2
  have h : HasSum f (∑' n : ℤ, f n) := hasSumLocallyUniformly_one_div_sub_intCast_sq.hasSum
  have hPairs : HasSum (fun n : ℕ ↦ f ↑(n + 1) + f (-↑(n + 1))) ((∑' n : ℤ, f n) - f 0) := by
    simpa [sub_eq_add_neg] using (hasSum_nat_add_iff' 1).2 h.nat_add_neg
  have heq := sub_eq_iff_eq_add.mp hPairs.tsum_eq.symm
  rw [add_comm _ (f 0)] at heq
  simpa only [f, Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one,
    Nat.cast_add, Nat.cast_one, sub_zero, sub_neg_eq_add] using heq

/-- The squared cosecant expansion at a noninteger, with the zero pole removed and the
remaining poles paired at opposite integers. -/
theorem hasSum_one_div_sub_sq_add_one_div_add_sq {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ 1 / (z - (n + 1)) ^ 2 + 1 / (z + (n + 1)) ^ 2)
      (π ^ 2 / sin (π * z) ^ 2 - 1 / z ^ 2) := by
  have hTerm (n : ℕ) {w : ℂ} (hw : w ∈ integerComplement) :
      HasDerivAt (fun u ↦ cotTerm u n)
        (-(1 / (w - (n + 1)) ^ 2 + 1 / (w + (n + 1)) ^ 2)) w := by
    refine hasDerivAt_cotTerm n ?_ ?_
    · simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, sub_eq_add_neg] using
        integerComplement_add_ne_zero hw (-((n : ℤ) + 1))
    · simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
        integerComplement_add_ne_zero hw ((n : ℤ) + 1)
  have hOpen : IsOpen integerComplement := isOpen_compl_range_intCast
  have hDiff := hasSumLocallyUniformlyOn_cotTerm.deriv hOpen fun n z hz ↦
    (hTerm n hz).differentiableAt.differentiableWithinAt
  have h := (hDiff.hasSum hz).neg
  have hDeriv : (π ^ 2 / sin (π * z) ^ 2 - 1 / z ^ 2 : ℂ) =
      -deriv (fun w : ℂ ↦ π * cot (π * w) - 1 / w) z := by
    rw [(pi_mul_cot_sub_inv_hasDerivAt hz).deriv]
    ring
  rw [hDeriv]
  refine h.congr_fun fun n ↦ ?_
  rw [(hTerm n hz).deriv, neg_neg]

/-- The real squared cosecant expansion with the zero pole removed and opposite poles paired.
At zero the paired reciprocal squares sum to `π² / 3`. -/
theorem hasSum_one_div_sub_sq_add_one_div_add_sq_real {t : ℝ}
    (ht : t = 0 ∨ (t : ℂ) ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 - t) ^ 2 + 1 / ((n : ℝ) + 1 + t) ^ 2)
      (if t = 0 then π ^ 2 / 3 else π ^ 2 / Real.sin (π * t) ^ 2 - 1 / t ^ 2) := by
  by_cases h0 : t = 0
  · subst t
    have h := hasSum_one_div_add_one_sq
    convert h.add h using 1
    · funext n
      simp
    · rw [ite_eq_left rfl]
      ring
  · have hc := hasSum_one_div_sub_sq_add_one_div_add_sq (ht.resolve_left h0)
    have he (n : ℕ) : ((t : ℂ) - (n + 1)) ^ 2 = (((n : ℂ) + 1) - (t : ℂ)) ^ 2 := by
      ring
    have h := Complex.hasSum_re (hc.congr_fun fun n ↦ by rw [he])
    simpa only [ite_eq_right h0, ← ofReal_natCast, ← ofReal_one, ← ofReal_add,
      ← ofReal_sub, ← ofReal_mul, ← ofReal_div, ← ofReal_pow, ← ofReal_sin, ofReal_re, add_comm t]
      using h

/-- The squared cosecant expansion converges locally uniformly off the integers. -/
theorem hasSumLocallyUniformlyOn_pi_sq_div_sin_sq :
    HasSumLocallyUniformlyOn (fun (n : ℤ) (z : ℂ) ↦ 1 / (z - (n : ℂ)) ^ 2)
      (fun z ↦ π ^ 2 / sin (π * z) ^ 2) integerComplement := by
  refine hasSumLocallyUniformly_one_div_sub_intCast_sq.hasSumLocallyUniformlyOn.congr_right ?_
  intro z hz
  dsimp only
  rw [tsum_one_div_sub_intCast_sq_eq_add_tsum,
    (hasSum_one_div_sub_sq_add_one_div_add_sq hz).tsum_eq]
  ring

/-- The integer-indexed partial-fraction expansion of `π² / sin² (π z)`. -/
theorem pi_sq_div_sin_sq_eq_tsum {z : ℂ} (hz : z ∈ integerComplement) :
    π ^ 2 / sin (π * z) ^ 2 = ∑' n : ℤ, 1 / (z - (n : ℂ)) ^ 2 :=
  (hasSumLocallyUniformlyOn_pi_sq_div_sin_sq.hasSum hz).tsum_eq.symm

/-- **The partial-fraction expansion of `1 / (e^z - 1)`**: for `e^z ≠ 1`,
`1 / (e^z - 1) = 1 / z - 1 / 2 + ∑_{n ≥ 1} 2 z / (z² + (2πn)²)`. -/
theorem hasSum_two_mul_div_sq_add_two_pi_mul_sq {z : ℂ} (hz : exp z ≠ 1) :
    HasSum (fun n : ℕ ↦ 2 * z / (z ^ 2 + (2 * π * (n + 1)) ^ 2))
      (1 / (exp z - 1) - 1 / z + 1 / 2) := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hx : z / (2 * π * I) ∈ integerComplement := by
    rintro ⟨n, hn⟩
    exact hz (exp_eq_one_iff.2 ⟨n, by rw [hn, div_mul_cancel₀ _ hπ]⟩)
  have hexp : exp (2 * π * I * (z / (2 * π * I))) = exp z := by rw [mul_div_cancel₀ _ hπ]
  have hz1 : exp z - 1 ≠ 0 := sub_ne_zero.2 hz
  have hz1' : 1 - exp z ≠ 0 := sub_ne_zero.2 hz.symm
  convert (hasSumLocallyUniformlyOn_cotTerm.hasSum hx).mul_left (2 * π * I)⁻¹ using 1
  · funext n
    have hsq : z ^ 2 + (2 * π * (n + 1)) ^ 2 =
        (z - 2 * π * I * (n + 1)) * (z + 2 * π * I * (n + 1)) := by
      linear_combination (2 * π * (n + 1) : ℂ) ^ 2 * I_sq
    have hsub : z - 2 * π * I * (n + 1) ≠ 0 := fun h ↦ hz (exp_eq_one_iff.2
      ⟨n + 1, by push_cast; linear_combination h⟩)
    have hadd : z + 2 * π * I * (n + 1) ≠ 0 := fun h ↦ hz (exp_eq_one_iff.2
      ⟨-(n + 1), by push_cast; linear_combination h⟩)
    have h₁ : z / (2 * π * I) - (n + 1) = (z - 2 * π * I * (n + 1)) / (2 * π * I) := by
      field_simp
    have h₂ : z / (2 * π * I) + (n + 1) = (z + 2 * π * I * (n + 1)) / (2 * π * I) := by
      field_simp
    rw [cotTerm, h₁, h₂, hsq, one_div_div, one_div_div]
    field_simp
    ring
  · rw [cot_pi_eq_exp_ratio, hexp]
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- The partial-fraction expansion of `1 / (e^t - 1)` at real `t ≠ 0`:
`1 / (e^t - 1) = 1 / t - 1 / 2 + ∑_{n ≥ 1} 2 t / (t² + (2πn)²)`. -/
theorem hasSum_two_mul_div_sq_add_two_pi_mul_sq_real {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ ↦ 2 * t / (t ^ 2 + (2 * π * (n + 1)) ^ 2))
      (1 / (Real.exp t - 1) - 1 / t + 1 / 2) := by
  rw [← hasSum_ofReal]
  convert hasSum_two_mul_div_sq_add_two_pi_mul_sq (z := t)
    (by exact_mod_cast (Real.exp_eq_one_iff t).not.2 ht) using 1
  · simp
  · simp

end TauCeti
