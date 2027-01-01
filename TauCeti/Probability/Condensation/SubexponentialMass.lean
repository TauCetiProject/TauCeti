/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SumConditioning
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Analysis.SpecificLimits.ConsecutiveRatio
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Order.Filter.AtTopBot

/-!
# Long-tailed and subexponential mass functions on `ℕ`

Let `μ` be a probability measure on `ℕ` with point masses `p k = μ.real {k}`. The mass function is
*long-tailed* if `p (k + 1) / p k → 1`, and a long-tailed mass function is *subexponential* if
moreover `P(ξ₁ + ξ₂ = k) / p k → 2` for two independent letters `ξ₁`, `ξ₂` of law `μ`. In terms of
the convolution `∑_{j ≤ k} p j * p (k - j)` this says that for large `k` the sum `ξ₁ + ξ₂` takes the
value `k` essentially only when one letter is close to `k` and the other one is of order one. It is
the local form of the principle of a single big jump, on which the condensation phenomenon rests.

For a long-tailed probability law the two ends `j ≤ h` and `j ≥ k - h` of the convolution contribute
`2 P(ξ ≤ h) p k` asymptotically, for every fixed `h`. So subexponentiality is a statement about the
middle of the convolution: it holds exactly when the sum over `h k < j < k - h k` is negligible
compared with `p k` for every cutoff `h k → ∞` with `2 h k < k`. A sufficient condition is that, for
some `c > 0` and all large `k`, every mass `p j` with `k < j ≤ 2 k` is at least `c * p k`.

The definitions are stated for an arbitrary measure on `ℕ`, but the limit `2` is the right
normalisation only for total mass `1`: a finite total mass `M` would call for `2 * M`.

## Main definitions

* `TauCeti.Condensation.LongTailedMass μ`: the ratio of consecutive masses tends to `1`.
* `TauCeti.Condensation.SubexponentialMass μ`: the masses are long-tailed and
  `sumMass μ 2 k / μ.real {k}` tends to `2`.

## Main statements

* `TauCeti.Condensation.longTailedMass_iff` and `TauCeti.Condensation.subexponentialMass_iff`: the
  definitions with the eventual positivity of the masses, which they imply, made explicit.
* `TauCeti.Condensation.LongTailedMass.tendsto_add_div` and
  `TauCeti.Condensation.LongTailedMass.tendsto_sub_div`: the ratio for every fixed shift.
* `TauCeti.Condensation.LongTailedMass.of_tendsto_div` and
  `TauCeti.Condensation.SubexponentialMass.of_tendsto_div`: long-tailedness, and subexponentiality
  among probability laws, are preserved when the masses are asymptotically multiplied by a nonzero
  constant.
* `TauCeti.Condensation.LongTailedMass.tendsto_conv_sub_sum_Ioo_div` and
  `TauCeti.Condensation.LongTailedMass.tendsto_sumMass_two_sub_sum_Ioo_div`: the contribution of the
  two ends of the convolution at a fixed cutoff, for two measures whose masses are comparable with
  long-tailed masses, and for the long-tailed masses themselves.
* `TauCeti.Condensation.LongTailedMass.tendsto_conv_div_of_forall_isLittleO`: the masses of the
  convolution of two such finite measures, if its middle is negligible.
* `TauCeti.Condensation.SubexponentialMass.isLittleO_sum_Ioo`: for a subexponential probability
  law, the middle of the convolution is negligible for every cutoff that tends to infinity.
* `TauCeti.Condensation.SubexponentialMass.tendsto_conv_div`: the masses of the convolution of two
  finite measures whose masses, divided by those of a subexponential probability law, converge.
* `TauCeti.Condensation.LongTailedMass.subexponentialMass_iff_forall_isLittleO`: for a long-tailed
  probability law, subexponentiality is equivalent to a negligible middle of the convolution.
* `TauCeti.Condensation.LongTailedMass.subexponentialMass_of_dyadic`: the dyadic criterion.

## References

* S. Foss, D. Korshunov and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, second edition, Springer (2013), Chapter 4: Definitions 4.1 and 4.6
  (pp. 76 and 79), and Theorems 4.7 and 4.14 (pp. 80 and 85), here for the counting measure
  on `ℕ`.
-/

public section

open Filter MeasureTheory
open scoped Asymptotics Topology

namespace TauCeti.Condensation

/-- The mass function of `μ` is long-tailed if the ratio `μ.real {k + 1} / μ.real {k}` of
consecutive masses tends to `1`. Since `x / 0 = 0`, this includes that the masses are eventually
positive, see `TauCeti.Condensation.longTailedMass_iff`. -/
structure LongTailedMass (μ : Measure ℕ) : Prop where
  /-- The ratio of consecutive masses tends to `1`. -/
  tendsto_succ_div : Tendsto (fun k : ℕ ↦ μ.real {k + 1} / μ.real {k}) atTop (𝓝 1)

/-- The mass function of `μ` is (locally) subexponential if it is long-tailed and the mass
`sumMass μ 2 k` at `k` of the sum of two independent letters of law `μ` is asymptotic to
`2 * μ.real {k}`. This is the standard notion for a probability measure `μ`. The limit `2` is not
adapted to other total masses. -/
structure SubexponentialMass (μ : Measure ℕ) : Prop extends LongTailedMass μ where
  /-- The mass of the sum of two letters is asymptotically twice the mass of one letter. -/
  tendsto_sumMass_two_div : Tendsto (fun k : ℕ ↦ sumMass μ 2 k / μ.real {k}) atTop (𝓝 2)

variable {μ ν ρ : Measure ℕ} {a b : ℝ}

/-- The masses of a long-tailed mass function are eventually positive. -/
theorem LongTailedMass.eventually_pos (h : LongTailedMass μ) :
    ∀ᶠ k : ℕ in atTop, 0 < μ.real {k} := by
  filter_upwards [h.tendsto_succ_div.eventually_ne one_ne_zero] with k hk
  exact measureReal_nonneg.lt_of_ne' fun h0 ↦ hk (by simp [h0])

/-- A mass function is long-tailed exactly when it is eventually positive and the ratio of
consecutive masses tends to `1`. -/
theorem longTailedMass_iff :
    LongTailedMass μ ↔ (∀ᶠ k : ℕ in atTop, 0 < μ.real {k}) ∧
      Tendsto (fun k : ℕ ↦ μ.real {k + 1} / μ.real {k}) atTop (𝓝 1) :=
  ⟨fun h ↦ ⟨h.eventually_pos, h.tendsto_succ_div⟩, fun h ↦ ⟨h.2⟩⟩

/-- A mass function is subexponential exactly when it is eventually positive, the ratio of
consecutive masses tends to `1` and `sumMass μ 2 k / μ.real {k}` tends to `2`. -/
theorem subexponentialMass_iff :
    SubexponentialMass μ ↔ (∀ᶠ k : ℕ in atTop, 0 < μ.real {k}) ∧
      Tendsto (fun k : ℕ ↦ μ.real {k + 1} / μ.real {k}) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ sumMass μ 2 k / μ.real {k}) atTop (𝓝 2) :=
  ⟨fun h ↦ ⟨h.eventually_pos, h.tendsto_succ_div, h.tendsto_sumMass_two_div⟩,
    fun h ↦ ⟨⟨h.2.1⟩, h.2.2⟩⟩

namespace LongTailedMass

/-- For long-tailed masses, the ratio of the masses at `k + m` and `k` tends to `1` for every fixed
`m`. -/
theorem tendsto_add_div (h : LongTailedMass μ) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ μ.real {k + m} / μ.real {k}) atTop (𝓝 1) := by
  simpa using Filter.Tendsto.apply_add_div_apply (u := fun k : ℕ ↦ μ.real {k})
    h.tendsto_succ_div (h.eventually_pos.mono fun _ hk ↦ hk.ne') m

/-- For long-tailed masses, the ratio of the masses at `k - m` and `k` tends to `1` for every fixed
`m`. -/
theorem tendsto_sub_div (h : LongTailedMass μ) (m : ℕ) :
    Tendsto (fun k : ℕ ↦ μ.real {k - m} / μ.real {k}) atTop (𝓝 1) := by
  simpa using Filter.Tendsto.apply_sub_div_apply (u := fun k : ℕ ↦ μ.real {k})
    h.tendsto_succ_div one_ne_zero m

/-- If the masses of `μ` are long-tailed and `ν.real {k} / μ.real {k}` tends to a nonzero constant,
then the masses of `ν` are long-tailed. -/
theorem of_tendsto_div (h : LongTailedMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a)) (ha : a ≠ 0) :
    LongTailedMass ν :=
  ⟨Filter.Tendsto.apply_succ_div_apply_of_tendsto_div (u := fun k : ℕ ↦ μ.real {k})
    (v := fun k : ℕ ↦ ν.real {k}) h.tendsto_succ_div hν ha⟩

private theorem tendsto_sum_range_mul_div [SigmaFinite ν] (h : LongTailedMass μ)
    (hρ : Tendsto (fun k : ℕ ↦ ρ.real {k} / μ.real {k}) atTop (𝓝 b)) (H : ℕ) :
    Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.range (H + 1), ν.real {j} * ρ.real {k - j}) / μ.real {k}) atTop
      (𝓝 (ν.real (Set.Iic H) * b)) := by
  have hlim := Filter.Tendsto.sum_mul_apply_sub_div_apply_of_tendsto_div
    (u := fun k : ℕ ↦ μ.real {k}) h.tendsto_succ_div one_ne_zero hρ
    (fun j ↦ ν.real {j}) (Finset.range (H + 1))
  have hIic : ∑ j ∈ Finset.range (H + 1), ν.real {j} = ν.real (Set.Iic H) := by
    rw [sum_measureReal_singleton, Nat.range_succ_eq_Iic, Finset.coe_Iic]
  simpa only [one_pow, div_one, ← Finset.sum_mul, hIic] using hlim

/-- **The two ends of a convolution.** Let the masses of `μ` be long-tailed, let `ν` and `ρ` be
σ-finite measures on `ℕ` whose masses, divided by those of `μ`, tend to `a` and `b`, and fix `H`. If
the terms with `H < j < k - H` are removed from the convolution
`(ν ∗ ρ).real {k} = ∑_{j ≤ k} ν.real {j} * ρ.real {k - j}`, the rest, divided by `μ.real {k}`, tends
to `a * ρ.real {0, …, H} + ν.real {0, …, H} * b`. -/
theorem tendsto_conv_sub_sum_Ioo_div [SigmaFinite ν] [SigmaFinite ρ] (h : LongTailedMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a))
    (hρ : Tendsto (fun k : ℕ ↦ ρ.real {k} / μ.real {k}) atTop (𝓝 b)) (H : ℕ) :
    Tendsto (fun k : ℕ ↦ ((ν ∗ ρ).real {k} -
        ∑ j ∈ Finset.Ioo H (k - H), ν.real {j} * ρ.real {k - j}) / μ.real {k}) atTop
      (𝓝 (a * ρ.real (Set.Iic H) + ν.real (Set.Iic H) * b)) := by
  rw [add_comm, mul_comm a]
  refine ((h.tendsto_sum_range_mul_div hρ H).add (h.tendsto_sum_range_mul_div hν H)).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * H)] with k hk
  have hmid : Finset.Ico (H + 1) (k + 1 - (H + 1)) = Finset.Ioo H (k - H) := by
    rw [Nat.add_sub_add_right, Finset.Ico_add_one_left_eq_Ioo]
  rw [Measure.conv_real_singleton_nat, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p : ℕ × ℕ ↦ ν.real {p.1} * ρ.real {p.2}) k,
    Finset.Nat.sum_antidiagonal_eq_sum_range_add_sum_Ico_add_sum_range
      (by omega : H + 1 + (H + 1) ≤ k + 1), hmid]
  simp only [mul_comm (ν.real {k - _})]
  ring

/-- The two ends of the convolution of `μ` with itself. Let the masses be long-tailed and fix `H`.
If the terms with `H < j < k - H` are removed from the convolution
`∑_{j ≤ k} μ.real {j} * μ.real {k - j}`, the rest, divided by `μ.real {k}`, tends to
`2 * μ.real {0, …, H}`. -/
theorem tendsto_sumMass_two_sub_sum_Ioo_div [SigmaFinite μ] (h : LongTailedMass μ) (H : ℕ) :
    Tendsto (fun k : ℕ ↦
      (sumMass μ 2 k - ∑ j ∈ Finset.Ioo H (k - H), μ.real {j} * μ.real {k - j}) / μ.real {k})
      atTop (𝓝 (2 * μ.real (Set.Iic H))) := by
  have hsum (k : ℕ) : sumMass μ 2 k = (μ ∗ μ).real {k} := by
    rw [sumMass_def, μ.iidSumLaw_succ 1, iidSumLaw_one]
  simpa only [hsum, one_mul, mul_one, ← two_mul] using
    h.tendsto_conv_sub_sum_Ioo_div (h.tendsto_add_div 0) (h.tendsto_add_div 0) H

/-- **The convolution when its middle is negligible.** Let the masses of `μ` be long-tailed, and let
`ν` and `ρ` be finite measures on `ℕ` whose masses, divided by those of `μ`, tend to `a` and `b`. If
for every cutoff `h k → ∞` with `2 * h k < k` for large `k` the part `h k < j < k - h k` of the
convolution `∑_{j ≤ k} ν.real {j} * ρ.real {k - j}` is negligible compared with `μ.real {k}`, then
`(ν ∗ ρ).real {k} / μ.real {k}` tends to `a * ρ.real Set.univ + ν.real Set.univ * b`. -/
theorem tendsto_conv_div_of_forall_isLittleO [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hμ : LongTailedMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a))
    (hρ : Tendsto (fun k : ℕ ↦ ρ.real {k} / μ.real {k}) atTop (𝓝 b))
    (hmid : ∀ h : ℕ → ℕ, Tendsto h atTop atTop → (∀ᶠ k in atTop, 2 * h k < k) →
      (fun k ↦ ∑ j ∈ Finset.Ioo (h k) (k - h k), ν.real {j} * ρ.real {k - j}) =o[atTop]
        fun k ↦ μ.real {k}) :
    Tendsto (fun k : ℕ ↦ (ν ∗ ρ).real {k} / μ.real {k}) atTop
      (𝓝 (a * ρ.real Set.univ + ν.real Set.univ * b)) := by
  have hIic : Tendsto (fun H : ℕ ↦ a * ρ.real (Set.Iic H) + ν.real (Set.Iic H) * b) atTop
      (𝓝 (a * ρ.real Set.univ + ν.real Set.univ * b)) :=
    (ρ.tendsto_measureReal_Iic_atTop.const_mul a).add
      (ν.tendsto_measureReal_Iic_atTop.mul_const b)
  -- Let the cutoff `κ` tend to infinity so slowly that the limits at fixed cutoffs still apply.
  obtain ⟨κ, hκ, hκP⟩ := exists_tendsto_atTop_of_forall_eventually fun H ↦
    (eventually_gt_atTop (2 * H)).and (Metric.tendsto_nhds.1
      (hμ.tendsto_conv_sub_sum_Ioo_div hν hρ H) (1 / ((H : ℝ) + 1)) (by positivity))
  have hdist := squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (hκP.mono fun k hk ↦ hk.2.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ)
  simpa [← add_div] using ((tendsto_iff_of_dist hdist).2 (hIic.comp hκ)).add
    (hmid κ hκ (hκP.mono fun k hk ↦ hk.1)).tendsto_div_nhds_zero

end LongTailedMass

/-- **The middle of the convolution is negligible.** For a probability law on `ℕ` with a
subexponential mass function and every cutoff `h k → ∞`, the part `h k < j < k - h k` of the
convolution `∑_{j ≤ k} μ.real {j} * μ.real {k - j}` is negligible compared with `μ.real {k}`. The
part is empty when `k ≤ 2 * h k`. -/
theorem SubexponentialMass.isLittleO_sum_Ioo [IsProbabilityMeasure μ] (hμ : SubexponentialMass μ)
    {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    (fun k ↦ ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j} * μ.real {k - j}) =o[atTop]
      fun k ↦ μ.real {k} := by
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hIic : Tendsto (fun H : ℕ ↦ 2 * μ.real (Set.Iic H)) atTop (𝓝 2) := by
    simpa using μ.tendsto_measureReal_Iic_atTop.const_mul 2
  -- The middle at the cutoff `h k` is at most the middle at a fixed cutoff `H`, which, divided by
  -- `μ.real {k}`, tends to `2 - 2 * μ.real (Set.Iic H)`.
  obtain ⟨H, hH⟩ := (hIic.eventually_const_lt (by linarith : 2 - c < 2)).exists
  have hlim := hμ.tendsto_sumMass_two_div.sub (hμ.tendsto_sumMass_two_sub_sum_Ioo_div H)
  simp only [← sub_div, sub_sub_cancel] at hlim
  filter_upwards [hμ.eventually_pos, hh.eventually_ge_atTop H,
    hlim.eventually_lt_const (by linarith : 2 - 2 * μ.real (Set.Iic H) < c)] with k hk hHk hlt
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo hHk (by omega))
    fun _ _ _ ↦ by positivity).trans ((div_lt_iff₀ hk).1 hlt).le

namespace SubexponentialMass

/-- **Convolution of masses comparable with a subexponential law.** Let `μ` be a probability law on
`ℕ` with a subexponential mass function. If `ν` and `ρ` are finite measures such that
`ν.real {k} / μ.real {k}` tends to `a` and `ρ.real {k} / μ.real {k}` tends to `b`, then
`(ν ∗ ρ).real {k} / μ.real {k}` tends to `a * ρ.real Set.univ + ν.real Set.univ * b`. The constants
`a` and `b` can be zero. -/
theorem tendsto_conv_div [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : SubexponentialMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a))
    (hρ : Tendsto (fun k : ℕ ↦ ρ.real {k} / μ.real {k}) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ ↦ (ν ∗ ρ).real {k} / μ.real {k}) atTop
      (𝓝 (a * ρ.real Set.univ + ν.real Set.univ * b)) := by
  have hne : ∀ᶠ k : ℕ in atTop, μ.real {k} ≠ 0 := h.eventually_pos.mono fun _ hk ↦ hk.ne'
  obtain ⟨A, hA0, hA⟩ := (Asymptotics.isBigO_of_div_tendsto_nhds
    (hne.mono fun _ hk h0 ↦ absurd h0 hk) a hν).exists_pos
  obtain ⟨B, hB⟩ := (Asymptotics.isBigO_of_div_tendsto_nhds
    (hne.mono fun _ hk h0 ↦ absurd h0 hk) b hρ).bound
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hA.bound.and hB)
  simp only [Real.norm_of_nonneg measureReal_nonneg] at hJ
  refine h.tendsto_conv_div_of_forall_isLittleO hν hρ fun κ hκ _ ↦
    (Asymptotics.IsBigO.of_bound (A * B) ?_).trans_isLittleO (h.isLittleO_sum_Ioo hκ)
  filter_upwards [hκ.eventually_ge_atTop J] with k hkJ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  have hνj := (hJ j (by omega)).1
  have hρj := (hJ (k - j) (by omega)).2
  calc ν.real {j} * ρ.real {k - j}
      ≤ (A * μ.real {j}) * (B * μ.real {k - j}) := by gcongr
    _ = A * B * (μ.real {j} * μ.real {k - j}) := by ring

/-- If `μ` and `ν` are probability laws on `ℕ`, the mass function of `μ` is subexponential and
`ν.real {k} / μ.real {k}` tends to a nonzero constant, then the mass function of `ν` is
subexponential. -/
theorem of_tendsto_div [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : SubexponentialMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a)) (ha : a ≠ 0) :
    SubexponentialMass ν := by
  have hconv : iidSumLaw ν 2 = ν ∗ ν := by
    simpa using ν.iidSumLaw_succ 1
  have htwo : Tendsto (fun k : ℕ ↦ sumMass ν 2 k / μ.real {k}) atTop (𝓝 (2 * a)) := by
    have hlim := tendsto_conv_div (μ := μ) (ν := ν) (ρ := ν) (a := a) (b := a) h hν hν
    simpa [sumMass_def, hconv, probReal_univ, two_mul] using hlim
  refine ⟨LongTailedMass.of_tendsto_div h.toLongTailedMass hν ha, ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ (sumMass ν 2 k / μ.real {k}) /
      (ν.real {k} / μ.real {k})) atTop (𝓝 2) := by
    have hdiv := htwo.div hν ha
    have hcancel : (2 * a) / a = 2 := by field_simp
    rw [hcancel] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [h.eventually_pos] with k hk
  exact div_div_div_cancel_right₀ hk.ne' _ _

end SubexponentialMass

namespace LongTailedMass

/-- **Subexponentiality and the middle of the convolution.** A long-tailed probability law on `ℕ`
has a subexponential mass function exactly when, for every cutoff `h k → ∞` with `2 * h k < k` for
large `k`, the part `h k < j < k - h k` of the convolution
`∑_{j ≤ k} μ.real {j} * μ.real {k - j}` is negligible compared with `μ.real {k}`. -/
theorem subexponentialMass_iff_forall_isLittleO [IsProbabilityMeasure μ] (hμ : LongTailedMass μ) :
    SubexponentialMass μ ↔
      ∀ h : ℕ → ℕ, Tendsto h atTop atTop → (∀ᶠ k in atTop, 2 * h k < k) →
        (fun k ↦ ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j} * μ.real {k - j}) =o[atTop]
          fun k ↦ μ.real {k} := by
  refine ⟨fun hsub _ hh _ ↦ hsub.isLittleO_sum_Ioo hh, fun hmid ↦ ⟨hμ, ?_⟩⟩
  have h1 := hμ.tendsto_add_div 0
  simpa [sumMass_def, μ.iidSumLaw_succ 1, one_add_one_eq_two] using
    hμ.tendsto_conv_div_of_forall_isLittleO h1 h1 hmid

/-- **The dyadic criterion.** Let the masses of a probability law on `ℕ` be long-tailed. If there is
`c > 0` such that for all large `k` the masses at `k < j ≤ 2 * k` are at least `c * μ.real {k}`,
then the mass function is subexponential. -/
theorem subexponentialMass_of_dyadic [IsProbabilityMeasure μ] (hμ : LongTailedMass μ) {c : ℝ}
    (hc : 0 < c)
    (hd : ∀ᶠ k : ℕ in atTop, ∀ j, k < j → j ≤ 2 * k → c * μ.real {k} ≤ μ.real {j}) :
    SubexponentialMass μ := by
  refine hμ.subexponentialMass_iff_forall_isLittleO.2 fun h hh _ ↦
    Asymptotics.isLittleO_iff.2 fun δ hδ ↦ ?_
  have htail : Tendsto (fun k ↦ 2 / c * μ.real (Set.Ioi (h k))) atTop (𝓝 0) := by
    simpa using (μ.tendsto_measureReal_Ioi_atTop.comp hh).const_mul (2 / c)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hd
  filter_upwards [hh.eventually_ge_atTop K, htail.eventually_lt_const hδ] with k hKk hlt
  -- The larger of the two indices `j` and `k - j` has mass at most `μ.real {k} / c`.
  have hle {i : ℕ} (hi : h k < i) (hik : i < k) (hki : k ≤ 2 * i) :
      μ.real {i} ≤ μ.real {k} / c :=
    (le_div_iff₀' hc).2 (hK i (hKk.trans hi.le) k hik hki)
  have hterm : ∀ j ∈ Finset.Ioo (h k) (k - h k),
      μ.real {j} * μ.real {k - j} ≤ μ.real {k} / c * (μ.real {j} + μ.real {k - j}) := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have ha : 0 ≤ μ.real {k} / c := by positivity
    have hp (i : ℕ) : 0 ≤ μ.real {i} := measureReal_nonneg
    rcases le_total (2 * j) k with hjk | hjk
    · have hi : μ.real {k - j} ≤ μ.real {k} / c := hle (by omega) (by omega) (by omega)
      linarith [mul_le_mul_of_nonneg_left hi (hp j), mul_nonneg ha (hp (k - j))]
    · linarith [mul_le_mul_of_nonneg_right (hle hj.1 (by omega) hjk) (hp (k - j)),
        mul_nonneg ha (hp j)]
  have hsum : ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j} ≤ μ.real (Set.Ioi (h k)) := by
    rw [sum_measureReal_singleton, Finset.coe_Ioo]
    exact measureReal_mono Set.Ioo_subset_Ioi_self
  have hreflect : ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {k - j} =
      ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j} :=
    Finset.sum_nbij' (k - ·) (k - ·) (by grind) (by grind) (by grind) (by grind) (by simp)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  calc ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j} * μ.real {k - j}
    _ ≤ μ.real {k} / c * (2 * ∑ j ∈ Finset.Ioo (h k) (k - h k), μ.real {j}) := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hreflect, two_mul]
    _ ≤ μ.real {k} / c * (2 * μ.real (Set.Ioi (h k))) := by gcongr
    _ = 2 / c * μ.real (Set.Ioi (h k)) * μ.real {k} := by ring
    _ ≤ δ * μ.real {k} := by gcongr

end LongTailedMass

end TauCeti.Condensation
