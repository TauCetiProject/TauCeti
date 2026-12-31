/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.Condensation.SubexponentialMass
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.Series
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Regularly varying mass functions on `ℕ`

Let `μ` be a measure on `ℕ` with point masses `p k = μ.real {k}`. The mass function is *regularly
varying* if `p k ∼ L k / k ^ (1 + θ)` for a real number `θ` and a measurable slowly varying function
`L`. This is a condition on the individual masses, and not only on the tails `μ (k, ∞)`: it forces
all large integers to be charged. It is a standard hypothesis in the study of condensation, where
one conditions a sum of independent letters on a large exact value and looks for a single large
letter: such statements need the ratios of individual masses, which the tails do not control.

The masses then form a regularly varying sequence with index `-(1 + θ)`, and conversely every
measure whose masses form such a sequence arises in this way. So the uniform convergence theorem
and Potter's bounds apply to the ratios `p j / p k`. A probability law with regularly varying masses
is subexponential. For `θ > 0` the tail `μ (k, ∞)` is comparable with the single mass `p k`, being
asymptotic to `k p k / θ`, and the moments of order `r` are finite for `r < θ` and infinite for
`r > θ`.

The definition and the statements on ratios of masses and on tails are for an arbitrary measure on
`ℕ` and an arbitrary real `θ`. Subexponentiality asks for total mass `1`, and finiteness of the
moments asks for finite masses at all integers, that is, for `μ` to be σ-finite.

## Main definitions

* `TauCeti.Condensation.MassRV μ θ L`: `L` is measurable and slowly varying, and the ratio of
  `μ.real {k}` and `L k / k ^ (1 + θ)` tends to `1`. `TauCeti.Condensation.massRV_iff` restates it
  as a conjunction.

## Main statements

* `TauCeti.Condensation.MassRV.isRegularlyVarying`: the masses are a regularly varying sequence with
  index `-(1 + θ)`. `TauCeti.Condensation.exists_massRV_iff`: this characterizes the measures that
  satisfy `MassRV μ θ L` for some `L`.
* `TauCeti.Condensation.MassRV.eventually_pos`: the masses are eventually positive.
* `TauCeti.Condensation.MassRV.unique`: `θ` is determined by `μ`.
* `TauCeti.Condensation.MassRV.tendstoUniformlyOn_div`: the ratio of the masses at `⌊x * t⌋₊` and
  `⌊x⌋₊` tends to `t ^ (-(1 + θ))` as `x → ∞`, uniformly for `t` in `[a, b]`, when `a > 0`.
* `TauCeti.Condensation.MassRV.eventually_forall_div_mem_Icc`: Potter's bounds for the ratio of the
  masses at `j` and `k`. For `δ > 0` and `C > 1` it lies between
  `C⁻¹ * (j / k) ^ (-(1 + θ) - δ)` and `C * (j / k) ^ (-(1 + θ) + δ)`, for all large `k` and all
  `j ≥ k`.
* `TauCeti.Condensation.MassRV.of_tendsto_div`: if the ratio of the masses of `ν` and `μ` tends to
  `a ≠ 0`, then `ν` has regularly varying masses with the slow factor `a * L`.
* `TauCeti.Condensation.MassRV.tendsto_measureReal_Ioi_div_natCast_mul`: for `θ > 0`, the tail
  `μ (k, ∞)` is asymptotic to `k μ {k} / θ`.
  `TauCeti.Condensation.MassRV.tendsto_measureReal_Ioi_div_div_mul_rpow`: it is also asymptotic to
  `L k / (θ k ^ θ)`.
* `TauCeti.Condensation.MassRV.integrable_rpow` and
  `TauCeti.Condensation.MassRV.not_integrable_rpow`: `k ↦ k ^ r` is integrable for `r < θ`, when
  `μ` is σ-finite, and not integrable for `r > θ`.
* `TauCeti.Condensation.MassRV.longTailedMass` and
  `TauCeti.Condensation.MassRV.subexponentialMass`: regularly varying masses are long-tailed, and
  those of a probability law are subexponential.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, Theorem 1.5.2 for the
  uniform convergence, Theorem 1.5.6 for Potter's bounds, and Proposition 1.5.10 for the tails.
* S. Foss, D. Korshunov and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, second edition, Springer (2013), Theorem 4.14 (p. 85), for the dyadic criterion
  behind subexponentiality.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.Condensation

/-- The mass function of `μ` is regularly varying with parameter `θ` and slow factor `L` if `L` is
measurable and slowly varying at `∞`, and `μ.real {k}` is asymptotic to `L k / k ^ (1 + θ)`. The
index of regular variation of the masses is `-(1 + θ)`, see
`TauCeti.Condensation.MassRV.isRegularlyVarying`. -/
structure MassRV (μ : Measure ℕ) (θ : ℝ) (L : ℝ → ℝ) : Prop where
  /-- The slow factor is measurable. -/
  measurable : Measurable L
  /-- The slow factor is slowly varying, that is, regularly varying with index `0`. In particular
  it is eventually positive. -/
  slowlyVarying : IsRegularlyVarying 0 L
  /-- The masses are asymptotic to `L k / k ^ (1 + θ)`. -/
  tendsto_div : Tendsto (fun k : ℕ ↦ μ.real {k} / (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1)

variable {μ : Measure ℕ} {θ θ' : ℝ} {L L' : ℝ → ℝ}

/-- `MassRV μ θ L` is the conjunction of the measurability of `L`, its slow variation, and the
convergence to `1` of the ratio of `μ.real {k}` and `L k / k ^ (1 + θ)`. -/
theorem massRV_iff :
    MassRV μ θ L ↔ Measurable L ∧ IsRegularlyVarying 0 L ∧
      Tendsto (fun k : ℕ ↦ μ.real {k} / (L k / (k : ℝ) ^ (1 + θ))) atTop (𝓝 1) :=
  ⟨fun h ↦ ⟨h.measurable, h.slowlyVarying, h.tendsto_div⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- If `MassRV μ θ L`, then the masses of `μ` form a regularly varying sequence with index
`-(1 + θ)`. The sequence is extended to the real line by `x ↦ μ.real {⌈x⌉₊}`, so that the results on
regularly varying sequences apply to it. -/
theorem MassRV.isRegularlyVarying (h : MassRV μ θ L) :
    IsRegularlyVarying (-(1 + θ)) fun x ↦ μ.real {⌈x⌉₊} := by
  have hW : IsRegularlyVarying (-(1 + θ)) fun x ↦ L x * x ^ (-(1 + θ)) := by
    simpa using h.slowlyVarying.mul (isRegularlyVarying_rpow (-(1 + θ)))
  refine hW.natCeil_of_tendsto_div (a := fun k ↦ μ.real {k}) (h.measurable.mul (by fun_prop))
    ?_ one_pos
  simpa only [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _)] using h.tendsto_div

/-- The masses of `μ` are regularly varying with parameter `θ`, for some slow factor, exactly when
they form a regularly varying sequence with index `-(1 + θ)`. The sequence is extended to the real
line by `x ↦ μ.real {⌈x⌉₊}`. -/
theorem exists_massRV_iff :
    (∃ L, MassRV μ θ L) ↔ IsRegularlyVarying (-(1 + θ)) fun x ↦ μ.real {⌈x⌉₊} := by
  refine ⟨fun ⟨L, h⟩ ↦ h.isRegularlyVarying, fun h ↦ ?_⟩
  refine ⟨fun x ↦ x ^ (1 + θ) * μ.real {⌈x⌉₊}, ?_, ?_, ?_⟩
  · have hp : Measurable fun k : ℕ ↦ μ.real {k} := measurable_from_nat
    exact Measurable.mul (by fun_prop) (hp.comp Nat.measurable_ceil)
  · simpa using (isRegularlyVarying_rpow (1 + θ)).mul h
  · have hp : ∀ᶠ k : ℕ in atTop, 0 < μ.real {k} := by
      simpa using tendsto_natCast_atTop_atTop.eventually h.eventually_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with k hk hk0
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    have hden : ((k : ℝ) ^ (1 + θ) * μ.real {k}) / (k : ℝ) ^ (1 + θ) = μ.real {k} :=
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hkpos _).ne'
    rw [Nat.ceil_natCast, hden, div_self hk.ne']

namespace MassRV

/-- Regularly varying masses are eventually positive. -/
theorem eventually_pos (h : MassRV μ θ L) : ∀ᶠ k : ℕ in atTop, 0 < μ.real {k} := by
  simpa using tendsto_natCast_atTop_atTop.eventually h.isRegularlyVarying.eventually_pos

/-- The parameter `θ` of a regularly varying mass function is unique, whatever the slow factors. -/
theorem unique (h : MassRV μ θ L) (h' : MassRV μ θ' L') : θ = θ' := by
  have := IsRegularlyVarying.unique h.isRegularlyVarying h'.isRegularlyVarying
  linarith

/-- If `MassRV μ θ L`, and the ratio of the masses of `ν` and `μ` tends to a constant `a ≠ 0`, then
the masses of `ν` are regularly varying with the same `θ` and the slow factor `a * L`. For `a = 1`,
this applies when `ν` and `μ` have the same masses at all large integers. -/
theorem of_tendsto_div (h : MassRV μ θ L) {ν : Measure ℕ} {a : ℝ}
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a)) (ha : a ≠ 0) :
    MassRV ν θ fun x ↦ a * L x := by
  have ha0 : 0 < a := (ge_of_tendsto' hν fun k ↦ by positivity).lt_of_ne' ha
  refine ⟨h.measurable.const_mul a, h.slowlyVarying.const_mul ha0, ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ a⁻¹ * (ν.real {k} / μ.real {k}) *
      (μ.real {k} / (L k / (k : ℝ) ^ (1 + θ)))) atTop (𝓝 1) := by
    simpa [ha] using (hν.const_mul a⁻¹).mul h.tendsto_div
  refine hlim.congr' ?_
  filter_upwards [h.eventually_pos] with k hk
  rw [mul_assoc, div_mul_div_cancel₀ hk.ne', mul_div_assoc, div_mul_eq_div_div_swap,
    div_eq_inv_mul _ a]

/-- **Uniform convergence of the ratios of masses.** If `MassRV μ θ L`, then the ratio of the masses
at `⌊x * t⌋₊` and `⌊x⌋₊` tends to `t ^ (-(1 + θ))` as `x → ∞` through the reals, uniformly for `t`
in the interval `[a, b]`, when `a > 0`. -/
theorem tendstoUniformlyOn_div (h : MassRV μ θ L) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x t : ℝ ↦ μ.real {⌊x * t⌋₊} / μ.real {⌊x⌋₊})
      (fun t ↦ t ^ (-(1 + θ))) atTop (Set.Icc a b) :=
  h.isRegularlyVarying.tendstoUniformlyOn_natFloor_of_natCeil (a := fun k ↦ μ.real {k}) ha

/-- **Potter's bounds for the ratios of masses.** If `MassRV μ θ L`, then for `δ > 0` and `C > 1`,
for all large `k` and all `j ≥ k`, the ratio of the masses at `j` and `k` lies between
`C⁻¹ * (j / k) ^ (-(1 + θ) - δ)` and `C * (j / k) ^ (-(1 + θ) + δ)`. -/
theorem eventually_forall_div_mem_Icc (h : MassRV μ θ L) {δ C : ℝ} (hδ : 0 < δ) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ j ≥ k, μ.real {j} / μ.real {k} ∈
      Set.Icc (C⁻¹ * ((j : ℝ) / k) ^ (-(1 + θ) - δ)) (C * ((j : ℝ) / k) ^ (-(1 + θ) + δ)) := by
  have hlow := h.isRegularlyVarying.eventually_forall_rpow_mul_le_of_natCeil
    (a := fun k : ℕ ↦ μ.real {k}) (σ := -(1 + θ) - δ) (C := C) (by linarith) hC
  have hup := h.isRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil
    (a := fun k : ℕ ↦ μ.real {k}) (σ := -(1 + θ) + δ) (C := C) (by linarith) hC
  have hCpos : (0 : ℝ) < C := zero_lt_one.trans hC
  filter_upwards [hlow, hup, h.eventually_pos] with k hlowk hupk hpos j hj
  constructor
  · rw [le_div_iff₀ hpos, mul_assoc]
    exact (inv_mul_le_iff₀ hCpos).2 (hlowk j hj)
  · rw [div_le_iff₀ hpos]
    exact hupk j hj

/-- Regularly varying masses are long-tailed: the ratio of consecutive masses tends to `1`. -/
theorem longTailedMass (h : MassRV μ θ L) : LongTailedMass μ := by
  refine ⟨?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  simpa using h.isRegularlyVarying.tendsto_div_of_natCeil (a := fun k : ℕ ↦ μ.real {k})
    (r := 1) (Or.inl one_ne_zero) (m := fun k : ℕ ↦ k + 1) (n := fun k : ℕ ↦ k)
    tendsto_id hlim

/-- **Regularly varying masses are subexponential.** If `μ` is a probability law on `ℕ` with
`MassRV μ θ L`, then its mass function is subexponential. -/
theorem subexponentialMass [IsProbabilityMeasure μ] (h : MassRV μ θ L) : SubexponentialMass μ := by
  obtain ⟨C, hC0, hC⟩ :=
    h.isRegularlyVarying.exists_pos_eventually_forall_mem_Icc_le_mul_of_natCeil
      (a := fun k : ℕ ↦ μ.real {k}) (b := 1 / 2) (c := 1) (by norm_num)
  refine h.longTailedMass.subexponentialMass_of_dyadic (inv_pos.2 hC0) ?_
  filter_upwards [eventually_forall_ge_atTop.2 hC] with n hn j hnj hjn
  have hj : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hjn' : (j : ℝ) ≤ 2 * n := by exact_mod_cast hjn
  have hmem : (n : ℝ) / j ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hj]; linarith, (div_le_one hj).2 (Nat.cast_le.2 hnj.le)⟩
  exact (inv_mul_le_iff₀ hC0).2 (hn j hnj.le n hmem)

/-! ### Tails and moments -/

/-- **The tail of a regularly varying mass function.** If `MassRV μ θ L` with `θ > 0`, then
`μ (k, ∞) ∼ k μ {k} / θ`: the ratio of the tail `μ.real (Set.Ioi k)` and `k μ.real {k}` tends to
`θ⁻¹`. -/
theorem tendsto_measureReal_Ioi_div_natCast_mul (h : MassRV μ θ L) (hθ : 0 < θ) :
    Tendsto (fun k : ℕ ↦ μ.real (Set.Ioi k) / (k * μ.real {k})) atTop (𝓝 θ⁻¹) := by
  set p : ℕ → ℝ := fun k ↦ μ.real {k}
  have hρ : -(1 + θ) < -1 := by linarith
  have hs : Summable p := h.isRegularlyVarying.summable_of_natCeil hρ
  obtain ⟨K, hK⟩ := eventually_atTop.1 h.eventually_pos
  -- Beyond `K` the masses are positive, hence finite, so for `k ≥ K` the tail is the series of the
  -- masses beyond `k`.
  have htail : ∀ k ≥ K, μ.real (Set.Ioi k) = ∑' j, p (j + (k + 1)) := by
    intro k hk
    have hfin (x : ℕ) : (Set.Ioi k).indicator (fun x ↦ μ {x}) x ≠ ⊤ := by
      by_cases hx : x ∈ Set.Ioi k
      · rw [Set.indicator_of_mem hx]
        exact (ENNReal.toReal_pos_iff.1 (hK x (hk.trans (Set.mem_Ioi.1 hx).le))).2.ne
      · simp [hx]
    have hind : (fun x ↦ ((Set.Ioi k).indicator (fun x ↦ μ {x}) x).toReal) =
        (Set.Ioi k).indicator p := by
      ext x
      by_cases hx : x ∈ Set.Ioi k <;> simp [hx, p, measureReal_def]
    rw [measureReal_def, ← μ.tsum_indicator_apply_singleton _ .of_discrete,
      ENNReal.tsum_toReal_eq hfin, hind, ← (hs.indicator _).sum_add_tsum_nat_add (k + 1),
      Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem
        (by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _, zero_add]
    exact tsum_congr fun j ↦ Set.indicator_of_mem (Set.mem_Ioi.2 (by omega)) _
  -- The series of the masses from `k` on is `p k` plus the tail.
  have hsplit (k : ℕ) : ∑' j, p (j + k) = p k + ∑' j, p (j + (k + 1)) := by
    rw [((summable_nat_add_iff k).2 hs).tsum_eq_zero_add, zero_add]
    exact congrArg (p k + ·) (tsum_congr fun j ↦ by rw [add_right_comm, add_assoc])
  have hlim := (h.isRegularlyVarying.tendsto_tsum_nat_add_div_of_natCeil
    (a := fun k ↦ μ.real {k}) hρ).sub tendsto_inv_atTop_nhds_zero_nat
  rw [show (-(-(1 + θ) + 1))⁻¹ - 0 = θ⁻¹ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [htail k hk, hsplit, add_div, div_mul_cancel_right₀ (hK k hk).ne', add_sub_cancel_left]

/-- **The tail against the slow factor.** If `MassRV μ θ L` with `θ > 0`, then
`μ (k, ∞) ∼ L k / (θ k ^ θ)`. -/
theorem tendsto_measureReal_Ioi_div_div_mul_rpow (h : MassRV μ θ L) (hθ : 0 < θ) :
    Tendsto (fun k : ℕ ↦ μ.real (Set.Ioi k) / (L k / (θ * (k : ℝ) ^ θ))) atTop (𝓝 1) := by
  have hL : ∀ᶠ k : ℕ in atTop, 0 < L k :=
    tendsto_natCast_atTop_atTop.eventually h.slowlyVarying.eventually_pos
  have hlim := ((h.tendsto_measureReal_Ioi_div_natCast_mul hθ).mul h.tendsto_div).const_mul θ
  rw [mul_one, mul_inv_cancel₀ hθ.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL, h.eventually_pos, eventually_gt_atTop 0] with k hLk hpk hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [Real.rpow_add hk', Real.rpow_one]
  field_simp

/-- **Moments below the parameter.** If `MassRV μ θ L` and `μ` is σ-finite, then `k ↦ k ^ r` is
integrable with respect to `μ` for every real `r < θ`. -/
theorem integrable_rpow [SigmaFinite μ] (h : MassRV μ θ L) {r : ℝ} (hr : r < θ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ := by
  have hint := integrable_sum_dirac_iff (f := fun k : ℕ ↦ (k : ℝ) ^ r) (x := fun k ↦ k)
    (c := fun k ↦ μ {k}) fun _ ↦ measure_singleton_lt_top.ne
  rw [μ.sum_smul_dirac] at hint
  refine hint.2 ?_
  have hε : 0 < (θ - r) / 2 := by linarith
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_rpow.2 (show -(1 + θ) + (θ - r) / 2 + r < -1 by linarith)) ?_
  filter_upwards [h.isRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil
    (a := fun k : ℕ ↦ μ.real {k}) hε, eventually_gt_atTop 0] with k hk hk0
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  rw [Real.rpow_add hk', ← measureReal_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hk.2 (by positivity)

/-- **Moments above the parameter.** If `MassRV μ θ L`, then `k ↦ k ^ r` is not integrable with
respect to `μ` for any real `r > θ`. -/
theorem not_integrable_rpow (h : MassRV μ θ L) {r : ℝ} (hr : θ < r) :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ := by
  intro hi
  have hε : 0 < (r - θ) / 2 := by linarith
  have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(1 + θ) - (r - θ) / 2 + r) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_measureReal_mul_norm_of_integrable hi) ?_
    filter_upwards [h.isRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil
      (a := fun k : ℕ ↦ μ.real {k}) hε, eventually_gt_atTop 0] with k hk hk0
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
    rw [Real.rpow_add hk', Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hk.1 (by positivity)
  linarith [Real.summable_nat_rpow.1 hs]

end MassRV

end TauCeti.Condensation
