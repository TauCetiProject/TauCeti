/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import Mathlib.Analysis.PSeries
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Brownian motion in dimension at least three is transient

Almost every path of a Brownian motion in a real inner-product space of finite dimension at least
three tends to infinity: `‖W t‖ → ∞` as `t → ∞`.

The proof looks at three coordinates only, whose paths are independent. For one coordinate `B`, the
probability that `|B|` is at most `R` at some time in `[n, n + 1]` is at most a constant times
`n ^ (-5 / 12)`: up to an event of probability `2 / n` the path moves by at most `√(2 log n)` in
this interval, and `B n` lies in an interval of length `2 (R + √(2 log n))` with probability at
most a constant times `√(log n) / √n`. The product of three such bounds is summable, so by the
Borel–Cantelli lemma the three coordinates are almost surely not all small at the same time, from
some time on. With two coordinates the bounds are not summable, and planar Brownian motion is not
transient.

## Main results

* `TauCeti.Probability.IsBrownian.ae_tendsto_norm_atTop`: in dimension at least three, almost surely
  `‖W t‖ → ∞`.
* `TauCeti.Probability.IsBrownianVector.ae_tendsto_cocompact`: the same for a family of at least
  three independent real Brownian motions, whose vector of values leaves every compact set.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 3.20.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A set of paths `f` which contains every continuous path with `|f| ≤ R` at some time in
`[n, n + 1]`: the value at time `n` is at most `R + √(2 log n)` in absolute value, or the path moves
by more than `√(2 log n)` from there to one of countably many times in `[n, n + 1]`. -/
private def nearZero (R : ℝ) (n : ℕ) : Set (ℝ≥0 → ℝ) :=
  {f | |f n| ≤ R + √(2 * log n)} ∪
    {f | ∃ k, √(2 * log n) < |f (n + denseSeq (Iic (1 : ℝ≥0)) k) - f n|}

/-- The set `nearZero R n` is measurable for the product σ-algebra on the space of paths. -/
private theorem measurableSet_nearZero (R : ℝ) (n : ℕ) : MeasurableSet (nearZero R n) := by
  refine (measurableSet_le (by fun_prop) (by fun_prop)).union ?_
  simp only [ofPred_exists]
  exact .iUnion fun k ↦ measurableSet_lt (by fun_prop) (by fun_prop)

/-- A continuous path with `|f| ≤ R` at some time in `[n, n + 1]` belongs to `nearZero R n`. -/
private theorem mem_nearZero {R : ℝ} {n : ℕ} {f : ℝ≥0 → ℝ} (hf : Continuous f) {s : ℝ≥0}
    (hs : s ≤ 1) (h : |f (n + s)| ≤ R) : f ∈ nearZero R n := by
  by_contra hn
  simp only [nearZero, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hn
  have hcl : IsClosed {u : Iic (1 : ℝ≥0) | |f (n + u) - f n| ≤ √(2 * log n)} :=
    isClosed_le (by fun_prop) continuous_const
  have := (denseRange_denseSeq (Iic (1 : ℝ≥0))).induction_on (p := fun u ↦
    |f (n + u) - f n| ≤ √(2 * log n)) ⟨s, hs⟩ hcl hn.2
  have h3 : |f n| ≤ |f (n + s)| + |f (n + s) - f n| := by
    simpa only [norm_eq_abs] using norm_le_norm_add_norm_sub (f (n + s)) (f n)
  linarith [hn.1]

/-- For `0 ≤ R` and `2 ≤ n`, the path of a real Brownian motion belongs to `nearZero R n` with
probability at most `(R + 6) n ^ (-5 / 12)`. -/
private theorem measure_nearZero_le {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {R : ℝ}
    (hR : 0 ≤ R) {n : ℕ} (hn : 2 ≤ n) :
    P ((fun ω t ↦ B t ω) ⁻¹' nearZero R n) ≤
      ENNReal.ofReal ((R + 6) * (n : ℝ) ^ (-(5 / 12) : ℝ)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog : 0 < log n := log_pos hn1
  set m := √(2 * log n) with hm
  have hm0 : 0 < m := by positivity
  have hexp : exp (-m ^ 2 / (2 * (1 : ℝ≥0))) = (n : ℝ)⁻¹ := by
    rw [hm, sq_sqrt (by positivity), NNReal.coe_one, mul_one, neg_div,
      mul_div_cancel_left₀ _ two_ne_zero, exp_neg, exp_log hn0]
  -- the position at time `n`: the Gaussian density is at most `1 / √(2 π n)`
  have h1 : P {ω | |B n ω| ≤ R + m} ≤ ENNReal.ofReal (√(2 / (π * n)) * (R + m)) := by
    simpa using (hB.hasLaw_eval n).measure_abs_sub_le_le_of_gaussianReal
      (by simpa using (by lia : n ≠ 0)) 0 (R + m)
  -- the movement after time `n`: the maximal inequality for the motion restarted at time `n`
  have h2 : P {ω | ∃ k, m < |B (n + denseSeq (Iic (1 : ℝ≥0)) k) ω - B n ω|} ≤
      ENNReal.ofReal (2 * (n : ℝ)⁻¹) := by
    rw [← hexp]
    refine (measure_mono ?_).trans
      ((hB.shift n).measure_exists_le_abs_ge_le_ofReal_exp 1 hm0.le)
    exact fun ω ⟨k, hk⟩ ↦ ⟨_, (denseSeq (Iic (1 : ℝ≥0)) k).property, hk.le⟩
  have hlogle : m ≤ 4 * (n : ℝ) ^ (1 / 12 : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := log_le_rpow_div hn0.le (ε := 1 / 6) (by norm_num)
    rw [mul_pow, ← rpow_mul_natCast hn0.le]
    norm_num at this ⊢
    nlinarith [rpow_nonneg hn0.le (1 / 6 : ℝ)]
  have hroot : √(2 / (π * n)) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [rpow_neg hn0.le, ← sqrt_eq_rpow, ← sqrt_inv]
    refine sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    field_simp
    exact two_le_pi
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (n : ℝ) ^ (-(5 / 12) : ℝ) :=
    rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
  have e2 : (n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) = (n : ℝ) ^ (-(5 / 12) : ℝ) := by
    rw [← rpow_add hn0]; norm_num
  have e3 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(5 / 12) : ℝ) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
  calc √(2 / (π * n)) * (R + m) + 2 * (n : ℝ)⁻¹
      ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) * (R + 4 * (n : ℝ) ^ (1 / 12 : ℝ)) + 2 * (n : ℝ)⁻¹ := by gcongr
    _ = R * (n : ℝ) ^ (-(1 / 2) : ℝ) + 4 * (n : ℝ) ^ (-(5 / 12) : ℝ) + 2 * (n : ℝ)⁻¹ := by
      rw [← e2]; ring
    _ ≤ R * (n : ℝ) ^ (-(5 / 12) : ℝ) + 4 * (n : ℝ) ^ (-(5 / 12) : ℝ) +
        2 * (n : ℝ) ^ (-(5 / 12) : ℝ) := by gcongr
    _ = _ := by ring

/-- Almost surely, for every `R`, from some time on at least one coordinate of a Brownian motion in
three dimensions is larger than `R` in absolute value. -/
private theorem ae_forall_eventually_exists_lt_abs {B : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianVector B P) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, ∀ᶠ t in atTop, ∃ i, R < |B i t ω| := by
  have key (R : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉
      ⋂ i, (fun ω t ↦ B i t ω) ⁻¹' nearZero R n := by
    refine TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
      (b := fun n ↦ ENNReal.ofReal ((R + 6) ^ 3 * (n : ℝ) ^ (-(5 / 4) : ℝ)))
      ((summable_nat_rpow.2 (by norm_num)).mul_left _).tsum_ofReal_lt_top ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hB.iIndepFun.meas_iInter fun i ↦ ⟨_, measurableSet_nearZero _ _, rfl⟩]
    refine (Finset.prod_le_pow_card _ _ _ fun i _ ↦
      measure_nearZero_le (hB.isBrownianReal i) R.cast_nonneg hn).trans ?_
    rw [Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      ← rpow_mul_natCast (by positivity)]
    norm_num
  filter_upwards [ae_all_iff.2 key, ae_all_iff.2 hB.ae_continuous] with ω hω hc R
  obtain ⟨M, hM⟩ := exists_nat_ge R
  filter_upwards [tendsto_nat_floor_atTop.eventually (hω M)] with t ht
  by_contra! hall
  refine ht (mem_iInter.2 fun i ↦ mem_nearZero (hc i) (s := t - ⌊t⌋₊) ?_ ?_)
  · exact (Nat.self_tsub_floor_lt_one t).le
  · rw [Nat.floor_add_self_tsub_floor zero_le]
    exact (hall i).trans hM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Brownian motion in finite dimension at least three is transient**: almost surely `‖W t‖` tends
to infinity as `t → ∞`. -/
theorem IsBrownian.ae_tendsto_norm_atTop {W : ℝ≥0 → Ω → E} (hW : IsBrownian W P)
    (hd : 3 ≤ Module.finrank ℝ E) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖W t ω‖) atTop atTop := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (three_pos.trans_le hd)
  have hv : Orthonormal ℝ fun i : Fin 3 ↦ stdOrthonormalBasis ℝ E (Fin.castLE hd i) :=
    (stdOrthonormalBasis ℝ E).orthonormal.comp _ (Fin.castLE_injective hd)
  filter_upwards [ae_forall_eventually_exists_lt_abs (hW.isBrownianVector_of_orthonormal hv)]
    with ω hω
  refine tendsto_atTop.2 fun R ↦ (hω R).mono fun t ⟨i, hi⟩ ↦ hi.le.trans ?_
  simpa [hv.norm_eq_one i] using abs_real_inner_le_norm (stdOrthonormalBasis ℝ E (Fin.castLE hd i))
    (W t ω)

/-- Let `B` be a family of at least three independent real Brownian motions. Almost surely the
vector `(B i t)ᵢ` leaves every compact set of `ι → ℝ` as `t → ∞`. The index type `ι` may be
infinite. -/
theorem IsBrownianVector.ae_tendsto_cocompact {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianVector B P) (hι : 3 ≤ ENat.card ι) :
    ∀ᵐ ω ∂P, Tendsto (fun t i ↦ B i t ω) atTop (cocompact (ι → ℝ)) := by
  obtain ⟨g, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set ι)) (n := 3) (by simpa using hι)
  filter_upwards [ae_forall_eventually_exists_lt_abs (hB.precomp g.injective)] with ω hω
  -- it is enough that the three coordinates leave every compact set of `Fin 3 → ℝ`
  refine Tendsto.of_tendsto_comp ?_
    (comap_cocompact_le (f := fun (x : ι → ℝ) i ↦ x (g i)) (by fun_prop))
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop.2 fun R ↦ (hω R).mono fun t ⟨i, hi⟩ ↦
    hi.le.trans (norm_le_pi_norm (fun i ↦ B (g i) t ω) i)

end TauCeti.Probability
