/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Cramer
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# Atoms of sums of independent draws under Cramér's condition

Let `P` be a probability law, or any finite measure, on a real inner product space that satisfies
Cramér's condition `‖charFun P t‖ ≤ c < 1` for `‖t‖ ≥ R`. The sum of `n` independent draws from `P`
then charges every affine hyperplane `{y | ⟪y, u⟫ = a}`, `u ≠ 0`, with mass at most `cⁿ`, so the
largest atom of the sample mean is exponentially small in `n`, unless the space is zero.

The proof projects on the direction `u`. The law of `⟪y, u⟫` has characteristic function
`s ↦ charFun P (s • u)`, that of the sum of `n` independent copies is its `n`-th power, which is at
most `cⁿ` in modulus for all large `s`, and a bound on the characteristic function near infinity
bounds the atoms, because the averages `T⁻¹ ∫₀ᵀ exp(-ias) φ(s) ds` converge to the mass of `{a}`
(`TauCeti.measureReal_singleton_le_of_eventually_norm_charFun_le`). No smoothing and no Fourier
inversion are needed.

## Main results

* `MeasureTheory.Measure.measureReal_inner_eq_le_of_eventually_norm_charFun_le`: a bound on the
  characteristic function along a ray bounds the mass of the orthogonal affine hyperplanes.
* `MeasureTheory.Measure.measureReal_pi_inner_sum_eq_le_pow`: the mass that the sum of `n`
  independent draws gives to such a hyperplane is at most the `n`-th power of that bound.
* `MeasureTheory.Measure.SatisfiesCramerCondition.exists_pos_measureReal_pi_inner_sum_eq_le`:
  under Cramér's condition this mass is exponentially small, uniformly over the hyperplanes.
* `MeasureTheory.Measure.SatisfiesCramerCondition.exists_pos_iSup_measureReal_pi_mean_eq_le`:
  under Cramér's condition the largest atom of the sample mean is exponentially small.

## References

* P. Hall, *The Bootstrap and Edgeworth Expansion*, Springer, 1992, Theorem 2.3, p. 57 (proved on
  pp. 67–68 by smoothing and Fourier inversion).
-/

public section

open Filter
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {P : Measure E} {u : E} {c : ℝ}

/-- The characteristic function of the law of `⟪y, u⟫` is that of `P` along the line `ℝ u`. -/
private theorem charFun_map_inner_apply (P : Measure E) (u : E) (s : ℝ) :
    charFun (P.map fun y ↦ ⟪y, u⟫) s = charFun P (s • u) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_smul_right, Complex.ofReal_mul]

/-- The characteristic function of the sum of independent real draws from a finite measure is a
power of the characteristic function of that measure. -/
private theorem charFun_map_sum_pi_real (Q : Measure ℝ) [IsFiniteMeasure Q] {ι : Type*} [Fintype ι]
    (s : ℝ) : charFun ((Measure.pi fun _ : ι ↦ Q).map fun p ↦ ∑ i, p i) s =
      charFun Q s ^ Fintype.card ι := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  exact integral_fintype_prod_eq_pow fun x : ℝ ↦ Complex.exp (s * x * Complex.I)

/-- If `‖charFun P (s • u)‖ ≤ c` for all large real `s`, then the finite measure `P` gives each of
the hyperplanes `{y | ⟪y, u⟫ = a}` mass at most `c`. -/
theorem measureReal_inner_eq_le_of_eventually_norm_charFun_le [IsFiniteMeasure P]
    (h : ∀ᶠ s : ℝ in atTop, ‖charFun P (s • u)‖ ≤ c) (a : ℝ) :
    P.real {y | ⟪y, u⟫ = a} ≤ c := by
  have hm : Measurable fun y : E ↦ ⟪y, u⟫ := by fun_prop
  have hle := TauCeti.measureReal_singleton_le_of_eventually_norm_charFun_le
    (P.map fun y ↦ ⟪y, u⟫) (by simpa only [charFun_map_inner_apply] using h) a
  rwa [map_measureReal_apply hm (measurableSet_singleton a)] at hle

/-- If `‖charFun P (s • u)‖ ≤ c` for all large real `s`, then the sum of independent draws
`x i`, `i ∈ ι`, from `P` satisfies `⟪∑ i, x i, u⟫ = a` with probability at most `c ^ card ι`.
The total mass of `P` need not be `1`. -/
theorem measureReal_pi_inner_sum_eq_le_pow [IsFiniteMeasure P]
    (h : ∀ᶠ s : ℝ in atTop, ‖charFun P (s • u)‖ ≤ c) {ι : Type*} [Fintype ι] (a : ℝ) :
    (Measure.pi fun _ : ι ↦ P).real {x | ⟪∑ i, x i, u⟫ = a} ≤ c ^ Fintype.card ι := by
  have hm : Measurable fun y : E ↦ ⟪y, u⟫ := by fun_prop
  have hsum : Measurable fun p : ι → ℝ ↦ ∑ i, p i := by fun_prop
  -- The event is an atom of the sum of independent draws from the law of `⟪y, u⟫`.
  have hset : (Measure.pi fun _ : ι ↦ P).real {x | ⟪∑ i, x i, u⟫ = a} =
      ((Measure.pi fun _ : ι ↦ P.map fun y ↦ ⟪y, u⟫).map fun p ↦ ∑ i, p i).real {a} := by
    rw [← pi_map_pi fun _ ↦ hm.aemeasurable, map_map hsum (by fun_prop),
      map_measureReal_apply (by fun_prop) (measurableSet_singleton a)]
    congr 1 with x
    simp [sum_inner]
  rw [hset]
  refine TauCeti.measureReal_singleton_le_of_eventually_norm_charFun_le _ (h.mono fun s hs ↦ ?_) a
  rw [charFun_map_sum_pi_real, norm_pow, charFun_map_inner_apply]
  gcongr

/-- **Hyperplanes under Cramér's condition.** If the finite measure `P` satisfies Cramér's
condition, then for some `ε > 0` the sum of `n` independent draws from `P` lies in any given affine
hyperplane `{y | ⟪y, u⟫ = a}`, `u ≠ 0`, with probability at most `exp (-ε n)`. -/
theorem SatisfiesCramerCondition.exists_pos_measureReal_pi_inner_sum_eq_le
    [IsFiniteMeasure P] (hP : P.SatisfiesCramerCondition) :
    ∃ ε > 0, ∀ u : E, u ≠ 0 → ∀ (a : ℝ) (n : ℕ),
      (Measure.pi fun _ : Fin n ↦ P).real {x | ⟪∑ i, x i, u⟫ = a} ≤ Real.exp (-ε * n) := by
  obtain ⟨c, hc, R, hR⟩ := (satisfiesCramerCondition_def P).1 hP
  -- Replace `c` by a positive constant.
  have hc0 : 0 < max c (1 / 2) := lt_max_of_lt_right (by norm_num)
  refine ⟨-Real.log (max c (1 / 2)), neg_pos.2 (Real.log_neg hc0 (max_lt hc (by norm_num))),
    fun u hu a n ↦ ?_⟩
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h : ∀ᶠ s : ℝ in atTop, ‖charFun P (s • u)‖ ≤ max c (1 / 2) := by
    filter_upwards [eventually_ge_atTop (R / ‖u‖)] with s hs
    refine (hR _ ?_).trans (le_max_left _ _)
    rw [norm_smul]
    exact ((div_le_iff₀ hu0).1 hs).trans (by gcongr; exact le_abs_self s)
  refine (measureReal_pi_inner_sum_eq_le_pow h a).trans_eq ?_
  rw [Fintype.card_fin, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hc0]

/-- **Atoms under Cramér's condition** (Hall, Theorem 2.3). If a finite measure `P` on a nonzero
real inner product space satisfies Cramér's condition, then for some `ε > 0` the largest atom of
the mean of `n` independent draws from `P` is at most `exp (-ε n)`, for every `n`. -/
theorem SatisfiesCramerCondition.exists_pos_iSup_measureReal_pi_mean_eq_le [Nontrivial E]
    [IsFiniteMeasure P] (hP : P.SatisfiesCramerCondition) :
    ∃ ε > 0, ∀ n : ℕ,
      ⨆ y : E, (Measure.pi fun _ : Fin n ↦ P).real {x | (n : ℝ)⁻¹ • ∑ i, x i = y} ≤
        Real.exp (-ε * n) := by
  obtain ⟨ε, hε, h⟩ := hP.exists_pos_measureReal_pi_inner_sum_eq_le
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨ε, hε, fun n ↦ ciSup_le fun y ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine (measureReal_mono fun x _ ↦ ?_).trans (h u hu 0 0)
    simp
  refine (measureReal_mono fun x hx ↦ ?_).trans (h u hu (n * ⟪y, u⟫) n)
  rw [Set.mem_ofPred_eq] at hx ⊢
  rw [← hx, real_inner_smul_left, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

end MeasureTheory.Measure
