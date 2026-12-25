/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.Mixing
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Moments.Mixture
import TauCeti.Probability.Moments.Variance

/-!
# Lower bound on mixing of the lazy hypercube walk

This file establishes three components leading to the mixing-time lower bound for the lazy random
walk on the hypercube `Fin n → Bool`:

1. **The distinguishing-statistic lower bound.** For any two probability measures `μ` and `ν` on a
   measurable space and any square-integrable real observable `f` with distinct means,
   `1 - 4 (Var_μ f + Var_ν f) / (E_μ f - E_ν f)² ≤ tvDist μ ν / 2`
   (`MeasureTheory.one_sub_four_mul_add_variance_div_sq_le_tvDist_div_two`). In particular, if
   `|E_μ f - E_ν f| ≥ r √(max (Var_μ f) (Var_ν f))` with `r > 0`, then `tvDist μ ν / 2 ≥ 1 - 8/r²`
   (`MeasureTheory.one_sub_eight_div_sq_le_tvDist_div_two`).

2. **Missed coupons in independent uniform draws.** For `|α|` independent uniform draws from a
   finite set `β`, the number `|(Finset.univ.image f)ᶜ|` of elements never drawn has mean
   `|β| (1 - 1 / |β|) ^ |α|` (`TauCeti.Probability.integral_card_compl_image_uniformOn`) and
   variance at most `|β| p (1 - p)` (`TauCeti.Probability.variance_card_compl_image_uniformOn_le`),
   hence at most its mean (`TauCeti.Probability.variance_card_compl_image_uniformOn_le_integral`),
   because the indicator variables of distinct missed elements are nonpositively correlated.

3. **Lower bound for the lazy hypercube walk.** Conditioned on the set `D` of coordinates refreshed
   during the first `t` steps from a starting vertex `x`, the coordinates in `D` are independent
   fair bits while the unpicked coordinates stay fixed at `x`. Consequently, the Hamming distance
   from `x` after `t` steps has mean `(n / 2) (1 - (1 - 1 / n) ^ t)`
   (`TauCeti.Probability.integral_hammingDist_hypercubeWalk_pow`) and, by the law of total variance
   together with the missed-coupon variance bound, variance at most `n / 4`
   (`TauCeti.Probability.variance_hammingDist_hypercubeWalk_pow_le`), matching the uniform
   stationary variance `n / 4`. Applying the distinguishing-statistic bound yields
   `1 - 8 / (n (1 - 1 / n) ^ (2 t)) ≤ tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2`
   for `n ≥ 2`
   (`TauCeti.Probability.one_sub_eight_div_mul_pow_le_tvDist_hypercubeWalk_pow_div_two`),
   which gives `1 - 8 exp (2 - 2 α) ≤ tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2`
   (`TauCeti.Probability.le_tvDist_hypercubeWalk_pow_div_two`) and hence
   `1 - 8 exp (2 - 2 α) ≤ (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t`
   (`TauCeti.Probability.le_tvToStationary_hypercubeWalk`) for every `n ≥ 1`, `α : ℝ`, and `t` with
   `t ≤ (n / 2) log n - α n`.

## Main statements

* `MeasureTheory.one_sub_four_mul_add_variance_div_sq_le_tvDist_div_two`: two-sided Chebyshev lower
  bound on total variation from a distinguishing statistic.
* `MeasureTheory.one_sub_eight_div_sq_le_tvDist_div_two`: the `1 - 8 / r²` distinguishing-statistic
  bound.
* `TauCeti.Probability.uniformOn_real_forall_notMem`: probability that `|α|` uniform draws from `β`
  avoid a given subset `S`.
* `TauCeti.Probability.integral_card_compl_image_uniformOn`: mean number of unpicked elements.
* `TauCeti.Probability.variance_card_compl_image_uniformOn_le` and
  `TauCeti.Probability.variance_card_compl_image_uniformOn_le_integral`: variance bounds for the
  number of unpicked elements.
* `TauCeti.Probability.integral_hammingDist_hypercubeWalk_pow` and
  `TauCeti.Probability.variance_hammingDist_hypercubeWalk_pow_le`: mean and variance bound for the
  Hamming distance from the starting state.
* `TauCeti.Probability.one_sub_eight_div_mul_pow_le_tvDist_hypercubeWalk_pow_div_two`,
  `TauCeti.Probability.le_tvDist_hypercubeWalk_pow_div_two`, and
  `TauCeti.Probability.le_tvToStationary_hypercubeWalk`: lower bounds on the total variation
  distance to stationarity of the lazy hypercube walk.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 7.3, Proposition 7.9, Lemma 7.13,
  Proposition 7.14, and (7.20).
-/

public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal

/-! ### Distinguishing-statistic total variation lower bound -/

namespace MeasureTheory

/-- **Distinguishing-statistic lower bound on total variation.** For probability measures `μ` and
`ν` on a measurable space and a real observable `f ∈ L²(μ) ∩ L²(ν)` with distinct means,
`1 - 4 (Var_μ f + Var_ν f) / (E_μ f - E_ν f)² ≤ tvDist μ ν / 2`. -/
theorem one_sub_four_mul_add_variance_div_sq_le_tvDist_div_two {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν) (hmean : ∫ x, f x ∂μ ≠ ∫ x, f x ∂ν) :
    1 - 4 * (Var[f; μ] + Var[f; ν]) / (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 ≤ tvDist μ ν / 2 := by
  set m₁ := ∫ x, f x ∂μ
  set m₂ := ∫ x, f x ∂ν
  set δ := |m₁ - m₂| / 2
  have hδ : 0 < δ := half_pos (abs_sub_pos.mpr hmean)
  set A : Set α := {x | |f x - m₁| < δ}
  have hAc : Aᶜ = {x | δ ≤ |f x - m₁|} := by
    ext x
    simp [A]
  have hμc : μ.real Aᶜ ≤ Var[f; μ] / δ ^ 2 := by
    rw [hAc]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg f μ) (sq_nonneg δ))
      (meas_ge_le_variance_div_sq hμ hδ)
  have hsub : A ⊆ {x | δ ≤ |f x - m₂|} := fun x hx ↦ by
    have htri : |m₁ - m₂| ≤ |f x - m₁| + |f x - m₂| := by
      have h := abs_sub_le m₁ (f x) m₂
      rwa [abs_sub_comm m₁ (f x)] at h
    have hx' : |f x - m₁| < |m₁ - m₂| / 2 := hx
    have hle : |m₁ - m₂| / 2 ≤ |f x - m₂| := by linarith
    exact hle
  have hνA : ν.real A ≤ Var[f; ν] / δ ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg f ν) (sq_nonneg δ)) ?_
    exact (measure_mono hsub).trans (meas_ge_le_variance_div_sq hν hδ)
  have hcover : 1 ≤ μ.real A + μ.real Aᶜ := by
    simpa [Set.union_compl_self] using measureReal_union_le (μ := μ) A Aᶜ
  have htv : μ.real A - ν.real A ≤ tvDist μ ν / 2 :=
    (le_abs_self _).trans (abs_measureReal_sub_le_tvDist_div_two (by simp) A)
  have hdiv : Var[f; μ] / δ ^ 2 + Var[f; ν] / δ ^ 2 =
      4 * (Var[f; μ] + Var[f; ν]) / (m₁ - m₂) ^ 2 := by
    have hne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hmean
    simp only [δ, div_pow, sq_abs]
    field_simp [hne]
    ring
  linarith

/-- **Distinguishing-statistic bound** (Levin–Peres, Proposition 7.9). For probability measures `μ`
and `ν` on a measurable space and a real observable `f ∈ L²(μ) ∩ L²(ν)` with distinct means, if
`|E_μ f - E_ν f| ≥ r √(max (Var_μ f) (Var_ν f))` with `r > 0`, then
`1 - 8 / r² ≤ tvDist μ ν / 2`. -/
theorem one_sub_eight_div_sq_le_tvDist_div_two {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ}
    (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν) {r : ℝ} (hr : 0 < r)
    (hmean : ∫ x, f x ∂μ ≠ ∫ x, f x ∂ν)
    (hsep : r * √(max (variance f μ) (variance f ν)) ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν|) :
    1 - 8 / r ^ 2 ≤ tvDist μ ν / 2 := by
  set v := max (variance f μ) (variance f ν)
  have hv : 0 ≤ v := le_max_of_le_left (variance_nonneg f μ)
  have hsq : r ^ 2 * v ≤ (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 := by
    have h0 : 0 ≤ r * √v := mul_nonneg hr.le (Real.sqrt_nonneg v)
    have h := sq_le_sq' (by linarith [abs_nonneg (∫ x, f x ∂μ - ∫ x, f x ∂ν)]) hsep
    rwa [mul_pow, Real.sq_sqrt hv, sq_abs] at h
  have hdiff : 0 < (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmean)
  have hle : 4 * (variance f μ + variance f ν) / (∫ x, f x ∂μ - ∫ x, f x ∂ν) ^ 2 ≤ 8 / r ^ 2 := by
    rw [div_le_div_iff₀ hdiff (sq_pos_of_pos hr)]
    have hsum : variance f μ + variance f ν ≤ 2 * v := by
      linarith [le_max_left (variance f μ) (variance f ν),
        le_max_right (variance f μ) (variance f ν)]
    nlinarith [sq_nonneg r]
  linarith [one_sub_four_mul_add_variance_div_sq_le_tvDist_div_two hμ hν hmean]

end MeasureTheory

/-! ### Unpicked coordinates in independent uniform draws -/

namespace TauCeti.Probability

/-- The probability that `|α|` independent uniform draws from a nonempty finite type `β` all avoid
a given finset `S` is `(1 - |S| / |β|) ^ |α|`. -/
theorem uniformOn_real_forall_notMem {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (S : Finset β) :
    (uniformOn (Set.univ : Set (α → β))).real {f | ∀ s, f s ∉ S} =
      (1 - (S.card : ℝ) / Fintype.card β) ^ Fintype.card α := by
  classical
  set A : Finset (α → β) := univ.filter fun f ↦ ∀ s, f s ∉ S
  have hcoe : (A : Set (α → β)) = {f | ∀ s, f s ∉ S} := by
    ext f
    simp [A]
  have hcard : A.card = (Fintype.card β - S.card) ^ Fintype.card α := by
    let e : {f : α → β // ∀ s, f s ∉ S} ≃ (α → {b : β // b ∉ S}) :=
      { toFun := fun f s ↦ ⟨f.val s, f.property s⟩
        invFun := fun g ↦ ⟨fun s ↦ (g s).val, fun s ↦ (g s).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc A.card = Fintype.card {f : α → β // ∀ s, f s ∉ S} := by
          simp [A, Fintype.card_subtype]
      _ = Fintype.card (α → {b : β // b ∉ S}) := Fintype.card_congr e
      _ = (Fintype.card {b : β // b ∉ S}) ^ Fintype.card α := Fintype.card_fun
      _ = (Fintype.card β - S.card) ^ Fintype.card α := by
          congr 1
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← hcoe, Finset.uniformOn_univ_real_finset, hcard, Fintype.card_fun, Nat.cast_pow,
    Nat.cast_pow, ← div_pow, Nat.cast_sub (Finset.card_le_univ S), sub_div, div_self hβ]

/-- Indicator of the event that element `j` is missed by all draws. -/
private noncomputable def missedInd {α β : Type*} (j : β) : (α → β) → ℝ :=
  ({f : α → β | ∀ s, f s ≠ j}).indicator 1

/-- The number of elements outside the image of `f : α → β` is the sum of the missed indicators. -/
private theorem card_compl_image_eq_sum_missedInd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) :
    ((Finset.univ.image f)ᶜ.card : ℝ) = ∑ j : β, missedInd j f := by
  rw [show (Finset.univ.image f)ᶜ = Finset.univ.filter fun j ↦ ∀ s : α, f s ≠ j by
    ext j; simp, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ∀ s : α, f s ≠ j <;> simp [missedInd, hj]

/-- **Mean number of missed coupons** (Levin–Peres, Lemma 7.13). In `|α|` independent uniform draws
from `β`, the expected number of elements never drawn is `|β| (1 - 1 / |β|) ^ |α|`. -/
theorem integral_card_compl_image_uniformOn {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    ∫ f : α → β, ((Finset.univ.image f)ᶜ.card : ℝ) ∂uniformOn Set.univ =
      Fintype.card β * (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : ∀ f : α → β, ((Finset.univ.image f)ᶜ.card : ℝ) = 0 := fun f ↦ by
      simp [Finset.eq_empty_of_isEmpty]
    simp [h0, Fintype.card_eq_zero]
  simp_rw [card_compl_image_eq_sum_missedInd]
  rw [integral_finsetSum _ fun _ _ ↦ Set.integrable_uniformOn _ _]
  have hterm (j : β) : ∫ f : α → β, missedInd j f ∂uniformOn Set.univ =
      (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α := by
    rw [missedInd, integral_indicator_one .of_discrete]
    simpa using uniformOn_real_forall_notMem (α := α) ({j} : Finset β)
  simp [hterm]

/-- Distinct missed-coupon indicators are nonpositively correlated under uniform draws. -/
private theorem covariance_missedInd_nonpos {α β : Type*} [Finite α] [Finite β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {i j : β} (hij : i ≠ j) :
    cov[missedInd (α := α) i, missedInd (α := α) j; uniformOn Set.univ] ≤ 0 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  set P : Measure (α → β) := uniformOn Set.univ
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmul : missedInd (α := α) i * missedInd j =
      ({f : α → β | ∀ s, f s ∉ ({i, j} : Finset β)}).indicator 1 := by
    ext f
    simp only [Pi.mul_apply, missedInd, Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hi : ∀ s, f s ≠ i <;> by_cases hj : ∀ s, f s ≠ j <;>
      simp [hi, hj, forall_and]
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, hmul,
    integral_indicator_one .of_discrete, missedInd, missedInd,
    integral_indicator_one .of_discrete, integral_indicator_one .of_discrete]
  have hi := uniformOn_real_forall_notMem (α := α) ({i} : Finset β)
  have hj := uniformOn_real_forall_notMem (α := α) ({j} : Finset β)
  have hij' := uniformOn_real_forall_notMem (α := α) ({i, j} : Finset β)
  simp only [Finset.card_singleton, Nat.cast_one, Finset.mem_singleton, Finset.card_pair hij,
    Nat.cast_ofNat] at hi hj hij'
  rw [hi, hj, hij', ← mul_pow, sub_nonpos]
  have hcard : (2 : ℝ) ≤ Fintype.card β := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hbase : 0 ≤ 1 - 2 / (Fintype.card β : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hcard
  refine pow_le_pow_left₀ hbase ?_ _
  have hsq : (1 - 1 / (Fintype.card β : ℝ)) * (1 - 1 / (Fintype.card β : ℝ)) =
      1 - 2 / (Fintype.card β : ℝ) + (1 / (Fintype.card β : ℝ)) ^ 2 := by ring
  linarith [sq_nonneg (1 / (Fintype.card β : ℝ))]

/-- **Variance bound for missed coupons.** In `|α|` independent uniform draws from `β`, writing
`p = (1 - 1 / |β|) ^ |α|`, the variance of the number of missed elements is at most
`|β| p (1 - p)`. -/
theorem variance_card_compl_image_uniformOn_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    Var[fun f : α → β ↦ ((Finset.univ.image f)ᶜ.card : ℝ); uniformOn Set.univ] ≤
      Fintype.card β * (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α *
        (1 - (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : (fun f : α → β ↦ ((Finset.univ.image f)ᶜ.card : ℝ)) = 0 := by
      ext f; simp [Finset.eq_empty_of_isEmpty]
    simp [h0, Fintype.card_eq_zero]
  set P : Measure (α → β) := uniformOn Set.univ
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  simp_rw [card_compl_image_eq_sum_missedInd]
  rw [variance_fun_sum' fun _ _ ↦ MemLp.of_discrete]
  have hle : ∀ i j : β, cov[missedInd (α := α) i, missedInd j; P] ≤
      if j = i then Var[missedInd (α := α) i; P] else 0 := fun i j ↦ by
    by_cases h : j = i
    · subst h
      simp [covariance_self Measurable.of_discrete.aemeasurable]
    · simp only [h, ↓reduceIte]
      exact covariance_missedInd_nonpos (Ne.symm h)
  have hvar (i : β) : Var[missedInd (α := α) i; P] =
      (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α *
        (1 - (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α) := by
    rw [missedInd, TauCeti.variance_indicator_one .of_discrete]
    simpa using congrArg (fun x ↦ x * (1 - x))
      (uniformOn_real_forall_notMem (α := α) ({i} : Finset β))
  calc ∑ i : β, ∑ j : β, cov[missedInd (α := α) i, missedInd j; P]
      ≤ ∑ i : β, ∑ j : β, if j = i then Var[missedInd (α := α) i; P] else 0 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
    _ = ∑ i : β, Var[missedInd (α := α) i; P] := by simp
    _ = _ := by simp [hvar, mul_assoc]

/-- **Variance is at most the mean for missed coupons** (Levin–Peres, Lemma 7.13). -/
theorem variance_card_compl_image_uniformOn_le_integral {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] :
    Var[fun f : α → β ↦ ((Finset.univ.image f)ᶜ.card : ℝ); uniformOn Set.univ] ≤
      ∫ f : α → β, ((Finset.univ.image f)ᶜ.card : ℝ) ∂uniformOn Set.univ := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : (fun f : α → β ↦ ((Finset.univ.image f)ᶜ.card : ℝ)) = 0 := by
      ext f; simp [Finset.eq_empty_of_isEmpty]
    simp [h0]
  rw [integral_card_compl_image_uniformOn]
  refine (variance_card_compl_image_uniformOn_le (α := α) (β := β)).trans ?_
  have hbase : 0 ≤ 1 - 1 / (Fintype.card β : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast Fintype.card_pos (α := β)
  have hp : 0 ≤ (1 - 1 / (Fintype.card β : ℝ)) ^ Fintype.card α := pow_nonneg hbase _
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hp) (by linarith)

/-! ### Conditional refresh law and Hamming distance of the hypercube walk -/

/-- The law on `Fin n → Bool` in which coordinates in `D` are independent fair bits and coordinates
outside `D` are fixed at `x`. -/
private noncomputable def pickedLaw (n : ℕ) (x : Fin n → Bool) (D : Finset (Fin n)) :
    Measure (Fin n → Bool) :=
  Measure.pi fun i ↦ if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)

private instance instIsProbabilityMeasurePickedLaw (n : ℕ) (x : Fin n → Bool)
    (D : Finset (Fin n)) : IsProbabilityMeasure (pickedLaw n x D) := by
  unfold pickedLaw
  have : ∀ i : Fin n, IsProbabilityMeasure
      (if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)) := fun i ↦ by
    split_ifs
    · exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    · infer_instance
  infer_instance

private theorem pickedLaw_empty (n : ℕ) (x : Fin n → Bool) :
    pickedLaw n x ∅ = Measure.dirac x := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  simp only [pickedLaw, Finset.notMem_empty, ↓reduceIte, Measure.pi_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply, Set.mem_singleton_iff]
  by_cases h : y = x
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    simp only [Ne.symm h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])

private theorem pickedLaw_univ (n : ℕ) (x : Fin n → Bool) :
    pickedLaw n x Finset.univ = uniformOn (Set.univ : Set (Fin n → Bool)) := by
  simp [pickedLaw, uniformOn_univ_pi]

/-- Applying one step of `hypercubeWalk n` to `pickedLaw n x D` averages
`pickedLaw n x (insert j D)` over a uniform coordinate `j`. -/
private theorem pickedLaw_bind_hypercubeWalk (n : ℕ) (x : Fin n → Bool)
    (D : Finset (Fin n)) :
    (pickedLaw n x D).bind (hypercubeWalk n) =
      (uniformOn (Set.univ : Set (Fin n))).bind fun j ↦ pickedLaw n x (insert j D) := by
  ext s _
  rw [Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable,
    Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable]
  have hstep (y : Fin n → Bool) : hypercubeWalk n y s =
      ∫⁻ j : Fin n, ∫⁻ b : Bool, s.indicator 1 (update y j b)
        ∂uniformOn (Set.univ : Set Bool) ∂uniformOn (Set.univ : Set (Fin n)) := by
    rw [hypercubeWalk_apply, Measure.map_apply .of_discrete .of_discrete,
      ← lintegral_indicator_one (s := (fun jb : Fin n × Bool ↦ update y jb.fst jb.snd) ⁻¹' s)
        .of_discrete, uniformOn_univ_prod, lintegral_prod _ Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun j ↦ lintegral_congr fun b ↦ ?_
    by_cases h : update y j b ∈ s <;> simp [h]
  have hupdate (j : Fin n) : ∫⁻ y, ∫⁻ b : Bool, s.indicator 1 (update y j b)
      ∂uniformOn (Set.univ : Set Bool) ∂pickedLaw n x D = pickedLaw n x (insert j D) s := by
    have hlink : pickedLaw n x (insert j D) = Measure.pi (update
        (fun i ↦ if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i))
        j (uniformOn (Set.univ : Set Bool))) := by
      rw [pickedLaw]
      exact congrArg Measure.pi (D.piecewise_insert _ _ j)
    have hmp := measurePreserving_update_prod_pi_update
      (fun i ↦ if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i))
      j (uniformOn (Set.univ : Set Bool))
    rw [hlink, ← hmp.map_eq, Measure.map_apply .of_discrete .of_discrete,
      ← lintegral_indicator_one .of_discrete, lintegral_prod _ Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun b ↦ ?_
    by_cases h : update y j b ∈ s <;> simp [h]
  simp_rw [hstep]
  rw [lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  exact lintegral_congr hupdate

/-- After `t` steps from `x`, the law of `hypercubeWalk n` is the mixture of `pickedLaw n x D` over
the set `D = Finset.univ.image f` of coordinates picked by `t` independent uniform draws. -/
private theorem hypercubeWalk_pow_eq_bind_pickedLaw (n : ℕ) (x : Fin n → Bool) (t : ℕ) :
    ((hypercubeWalk n) ^ t) x =
      (uniformOn (Set.univ : Set (Fin t → Fin n))).bind fun f ↦
        pickedLaw n x (Finset.univ.image f) := by
  induction t with
  | zero =>
    have huniv : uniformOn (Set.univ : Set (Fin 0 → Fin n)) = Measure.dirac Fin.elim0 := by
      refine Measure.ext_of_singleton fun f ↦ ?_
      rw [Subsingleton.elim f Fin.elim0, uniformOn_univ]
      simp
    rw [pow_zero, Kernel.one_apply, huniv, Measure.dirac_bind Measurable.of_discrete]
    simpa using (pickedLaw_empty n x).symm
  | succ t ih =>
    have hpow : ((hypercubeWalk n) ^ (t + 1)) x =
        (((hypercubeWalk n) ^ t) x).bind (hypercubeWalk n) := by
      rw [pow_succ', Kernel.mul_def, Kernel.comp_apply]
    rw [hpow, ih, Measure.bind_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    simp_rw [pickedLaw_bind_hypercubeWalk]
    let e : (Fin t → Fin n) × Fin n ≃ (Fin (t + 1) → Fin n) :=
      { toFun := fun p ↦ Fin.cons p.snd p.fst
        invFun := fun g ↦ (Fin.tail g, g 0)
        left_inv := fun ⟨f, j⟩ ↦ by simp
        right_inv := fun g ↦ Fin.cons_self_tail g }
    have himg (p : (Fin t → Fin n) × Fin n) :
        Finset.univ.image (e p) = insert p.snd (Finset.univ.image p.fst) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.exists_fin_succ]
      simp [e, eq_comm]
    rw [← e.map_uniformOn_univ, uniformOn_univ_prod]
    ext s _
    rw [Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable,
      Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_map Measurable.of_discrete Measurable.of_discrete,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun f ↦ ?_
    rw [Measure.bind_apply .of_discrete Measurable.of_discrete.aemeasurable]
    exact lintegral_congr fun j ↦ by simp [himg (f, j)]

private theorem integral_bool_ne_uniformOn (b₀ : Bool) :
    ∫ b : Bool, (if b₀ ≠ b then (1 : ℝ) else 0) ∂uniformOn Set.univ = 1 / 2 := by
  rw [integral_uniformOn_univ]
  cases b₀ <;> norm_num

private theorem variance_bool_ne_uniformOn (b₀ : Bool) :
    Var[fun b : Bool ↦ if b₀ ≠ b then (1 : ℝ) else 0; uniformOn Set.univ] = 1 / 4 := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [Measure.variance_bool, uniformOn_univ_real_singleton, uniformOn_univ_real_singleton]
  cases b₀ <;> norm_num

private theorem integral_hammingDist_pickedLaw (n : ℕ) (x : Fin n → Bool) (D : Finset (Fin n)) :
    ∫ y, (hammingDist x y : ℝ) ∂pickedLaw n x D = (D.card : ℝ) / 2 := by
  have : ∀ i : Fin n, IsProbabilityMeasure
      (if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)) := fun i ↦ by
    split_ifs
    · exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    · infer_instance
  have hdist (y : Fin n → Bool) :
      (hammingDist x y : ℝ) = ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0 := by
    simp [hammingDist, Finset.card_filter]
  simp_rw [hdist]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hcoord (i : Fin n) : ∫ y, (if x i ≠ y i then (1 : ℝ) else 0) ∂pickedLaw n x D =
      if i ∈ D then (1 / 2 : ℝ) else 0 := by
    rw [pickedLaw, integral_comp_eval
      (μ := fun j : Fin n ↦
        if j ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x j))
      (f := fun b : Bool ↦ if x i ≠ b then (1 : ℝ) else 0)
      Measurable.of_discrete.aestronglyMeasurable]
    split_ifs with hi
    · exact integral_bool_ne_uniformOn (x i)
    · simp
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i]
  simp [div_eq_mul_inv]

private theorem variance_hammingDist_pickedLaw (n : ℕ) (x : Fin n → Bool) (D : Finset (Fin n)) :
    Var[fun y ↦ (hammingDist x y : ℝ); pickedLaw n x D] = (D.card : ℝ) / 4 := by
  have hfun : (fun y : Fin n → Bool ↦ (hammingDist x y : ℝ)) =
      ∑ i : Fin n, fun y : Fin n → Bool ↦ if x i ≠ y i then (1 : ℝ) else 0 := by
    ext y
    simp [hammingDist, Finset.card_filter]
  have hpi : Var[∑ i : Fin n, fun y : Fin n → Bool ↦ if x i ≠ y i then (1 : ℝ) else 0;
      pickedLaw n x D] =
      ∑ i : Fin n, Var[fun b : Bool ↦ if x i ≠ b then (1 : ℝ) else 0;
        if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)] := by
    have : ∀ i : Fin n, IsProbabilityMeasure
        (if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)) := fun i ↦ by
      split_ifs
      · exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      · infer_instance
    simpa [pickedLaw] using variance_sum_pi
      (μ := fun i : Fin n ↦ if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i))
      (X := fun i b ↦ if x i ≠ b then (1 : ℝ) else 0) (fun _ ↦ MemLp.of_discrete)
  rw [hfun, hpi]
  have hcoord (i : Fin n) : Var[fun b : Bool ↦ if x i ≠ b then (1 : ℝ) else 0;
      if i ∈ D then uniformOn (Set.univ : Set Bool) else Measure.dirac (x i)] =
      if i ∈ D then (1 / 4 : ℝ) else 0 := by
    split_ifs with hi
    · exact variance_bool_ne_uniformOn (x i)
    · exact variance_dirac _
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i]
  simp [div_eq_mul_inv]

/-- Under the uniform law on `Fin n → Bool`, the Hamming distance from any vertex has mean `n / 2`.
-/
theorem integral_hammingDist_uniformOn (n : ℕ) (x : Fin n → Bool) :
    ∫ y, (hammingDist x y : ℝ) ∂uniformOn Set.univ = (n : ℝ) / 2 := by
  rw [← pickedLaw_univ n x, integral_hammingDist_pickedLaw]
  simp

/-- Under the uniform law on `Fin n → Bool`, the Hamming distance from any vertex has variance
`n / 4`. -/
theorem variance_hammingDist_uniformOn (n : ℕ) (x : Fin n → Bool) :
    Var[fun y ↦ (hammingDist x y : ℝ); uniformOn Set.univ] = (n : ℝ) / 4 := by
  rw [← pickedLaw_univ n x, variance_hammingDist_pickedLaw]
  simp

/-- **Mean Hamming distance under the lazy hypercube walk.** After `t` steps from `x`, the expected
Hamming distance from `x` is `(n / 2) (1 - (1 - 1 / n) ^ t)`. -/
theorem integral_hammingDist_hypercubeWalk_pow (n : ℕ) (x : Fin n → Bool) (t : ℕ) :
    ∫ y, (hammingDist x y : ℝ) ∂((hypercubeWalk n) ^ t) x =
      (n : ℝ) / 2 * (1 - (1 - 1 / (n : ℝ)) ^ t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : ∀ y : Fin 0 → Bool, (hammingDist x y : ℝ) = 0 := fun y ↦ by
      simp [Subsingleton.elim x y]
    simp [h0]
  have : NeZero n := ⟨hn⟩
  set Q : Measure (Fin t → Fin n) := uniformOn Set.univ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hfin : IsProbabilityMeasure (Q.bind fun f ↦ pickedLaw n x (Finset.univ.image f)) := by
    rw [← hypercubeWalk_pow_eq_bind_pickedLaw]
    infer_instance
  rw [hypercubeWalk_pow_eq_bind_pickedLaw,
    Measure.integral_bind Measurable.of_discrete.aemeasurable Integrable.of_finite]
  simp_rw [integral_hammingDist_pickedLaw]
  have hcard (f : Fin t → Fin n) : ((Finset.univ.image f).card : ℝ) / 2 =
      (n : ℝ) / 2 - ((Finset.univ.image f)ᶜ.card : ℝ) / 2 := by
    have h' : ((Finset.univ.image f).card : ℝ) + ((Finset.univ.image f)ᶜ.card : ℝ) = n := by
      exact_mod_cast (Finset.card_add_card_compl (Finset.univ.image f)).trans (Fintype.card_fin n)
    linarith
  simp_rw [hcard]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, integral_div]
  have hmean := integral_card_compl_image_uniformOn (α := Fin t) (β := Fin n)
  simp only [Fintype.card_fin] at hmean
  rw [probReal_univ, one_smul, hmean]
  ring

/-- **Variance bound for Hamming distance under the lazy hypercube walk.** After `t` steps from
`x`, the variance of the Hamming distance from `x` is at most `n / 4`. -/
theorem variance_hammingDist_hypercubeWalk_pow_le (n : ℕ) (x : Fin n → Bool) (t : ℕ) :
    Var[fun y ↦ (hammingDist x y : ℝ); ((hypercubeWalk n) ^ t) x] ≤ (n : ℝ) / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (fun y : Fin 0 → Bool ↦ (hammingDist x y : ℝ)) = 0 := by
      ext y; simp [Subsingleton.elim x y]
    simp [h0]
  have : NeZero n := ⟨hn⟩
  set Q : Measure (Fin t → Fin n) := uniformOn Set.univ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hfin : IsProbabilityMeasure (Q.bind fun f ↦ pickedLaw n x (Finset.univ.image f)) := by
    rw [← hypercubeWalk_pow_eq_bind_pickedLaw]
    infer_instance
  set R : (Fin t → Fin n) → ℝ := fun f ↦ ((Finset.univ.image f)ᶜ.card : ℝ)
  rw [hypercubeWalk_pow_eq_bind_pickedLaw, variance_bind Measurable.of_discrete.aemeasurable
    (.of_forall fun _ ↦ inferInstance) MemLp.of_discrete]
  simp_rw [variance_hammingDist_pickedLaw, integral_hammingDist_pickedLaw]
  have hcard (f : Fin t → Fin n) : ((Finset.univ.image f).card : ℝ) = (n : ℝ) - R f := by
    have h' : ((Finset.univ.image f).card : ℝ) + ((Finset.univ.image f)ᶜ.card : ℝ) = n := by
      exact_mod_cast (Finset.card_add_card_compl (Finset.univ.image f)).trans (Fintype.card_fin n)
    linarith
  simp_rw [hcard]
  have hint : ∫ f, ((n : ℝ) - R f) / 4 ∂Q = (n : ℝ) / 4 - (∫ f, R f ∂Q) / 4 := by
    rw [integral_div, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, sub_div]
  have hvar : Var[fun f ↦ ((n : ℝ) - R f) / 2; Q] = Var[R; Q] / 4 := by
    have h1 : (fun f ↦ ((n : ℝ) - R f) / 2) = fun f ↦ (-(1 / 2 : ℝ)) * R f + (n : ℝ) / 2 := by
      ext f; ring
    rw [h1, variance_add_const Measurable.of_discrete.aestronglyMeasurable, variance_const_mul]
    ring
  rw [hint, hvar]
  linarith [variance_card_compl_image_uniformOn_le_integral (α := Fin t) (β := Fin n)]

/-! ### Total variation lower bound for the lazy hypercube walk -/

/-- Analytic step for the hypercube walk lower bound: for `n ≥ 2`, `α > 1`, and
`t ≤ (n / 2) log n - α n`, we have `exp (2 α - 2) ≤ n (1 - 1 / n) ^ (2 t)`. -/
private theorem exp_two_mul_sub_two_le (n : ℕ) (hn : 2 ≤ n) {t : ℕ} {α : ℝ} (hα : 1 < α)
    (ht : (t : ℝ) ≤ (n : ℝ) / 2 * Real.log n - α * n) :
    Real.exp (2 * α - 2) ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn0
  have hexp_le : 2 * α - 2 ≤ Real.log n - 2 * (t : ℝ) / ((n : ℝ) - 1) := by
    refine (mul_le_mul_iff_left₀ hn1).mp ?_
    have hmul : (Real.log n - 2 * (t : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1) =
        ((n : ℝ) - 1) * Real.log n - 2 * (t : ℝ) := by
      field_simp [hn1.ne']
    rw [hmul]
    nlinarith
  have hbase : Real.exp (-(1 / ((n : ℝ) - 1))) ≤ 1 - 1 / (n : ℝ) := by
    have h1 : 1 + 1 / ((n : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - 1) := by
      field_simp [hn1.ne']
      ring
    have hinv : ((n : ℝ) / ((n : ℝ) - 1))⁻¹ = 1 - 1 / (n : ℝ) := by
      field_simp [hn0.ne', hn1.ne']
    rw [Real.exp_neg, ← hinv, ← h1]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))])
  calc Real.exp (2 * α - 2)
      ≤ Real.exp (Real.log n - 2 * (t : ℝ) / ((n : ℝ) - 1)) := Real.exp_le_exp.mpr hexp_le
    _ = (n : ℝ) * Real.exp (-(1 / ((n : ℝ) - 1))) ^ (2 * t) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn0, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
    _ ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t) := by gcongr

/-- **Distinguishing-statistic lower bound for the lazy hypercube walk.** For `n ≥ 2`, every
starting state `x`, and every `t`,
`1 - 8 / (n (1 - 1 / n) ^ (2 t)) ≤ tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2`. -/
theorem one_sub_eight_div_mul_pow_le_tvDist_hypercubeWalk_pow_div_two (n : ℕ) (hn : 2 ≤ n)
    (x : Fin n → Bool) (t : ℕ) :
    1 - 8 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t)) ≤
      tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hbase : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hn
  set r : ℝ := √(n : ℝ) * (1 - 1 / (n : ℝ)) ^ t
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos hbase t)
  have hdiff : ∫ y, (hammingDist x y : ℝ) ∂((hypercubeWalk n) ^ t) x -
      ∫ y, (hammingDist x y : ℝ) ∂uniformOn Set.univ =
      -((n : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ t) := by
    rw [integral_hammingDist_hypercubeWalk_pow, integral_hammingDist_uniformOn]
    ring
  have hmean : ∫ y, (hammingDist x y : ℝ) ∂((hypercubeWalk n) ^ t) x ≠
      ∫ y, (hammingDist x y : ℝ) ∂uniformOn Set.univ := by
    rw [← sub_ne_zero, hdiff]
    exact neg_ne_zero.mpr (by positivity)
  have hmax : max (variance (fun y ↦ (hammingDist x y : ℝ)) (((hypercubeWalk n) ^ t) x))
      (variance (fun y ↦ (hammingDist x y : ℝ)) (uniformOn Set.univ)) = (n : ℝ) / 4 := by
    rw [variance_hammingDist_uniformOn]
    exact max_eq_right (variance_hammingDist_hypercubeWalk_pow_le n x t)
  have hsep : r * √(max (variance (fun y ↦ (hammingDist x y : ℝ)) (((hypercubeWalk n) ^ t) x))
      (variance (fun y ↦ (hammingDist x y : ℝ)) (uniformOn Set.univ))) ≤
      |∫ y, (hammingDist x y : ℝ) ∂((hypercubeWalk n) ^ t) x -
        ∫ y, (hammingDist x y : ℝ) ∂uniformOn Set.univ| := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hmax, hdiff, abs_neg, abs_of_pos (by positivity), Real.sqrt_div (Nat.cast_nonneg n), h4]
    simp only [r]
    rw [mul_comm (√(n : ℝ)), mul_assoc, mul_div_assoc', ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring_nf
    exact le_rfl
  have hr2 : r ^ 2 = (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm t 2]
  simpa only [hr2] using
    one_sub_eight_div_sq_le_tvDist_div_two MemLp.of_discrete MemLp.of_discrete hr hmean hsep

/-- **Pointwise lower bound for the lazy hypercube walk.** For `n ≥ 1`, every starting state `x`,
every real `α`, and every `t ≤ (n / 2) log n - α n`,
`1 - 8 exp (2 - 2 α) ≤ tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2`. -/
theorem le_tvDist_hypercubeWalk_pow_div_two (n : ℕ) [NeZero n] (x : Fin n → Bool) {t : ℕ} {α : ℝ}
    (ht : (t : ℝ) ≤ (n : ℝ) / 2 * Real.log n - α * n) :
    1 - 8 * Real.exp (2 - 2 * α) ≤
      tvDist (((hypercubeWalk n) ^ t) x) (uniformOn Set.univ) / 2 := by
  by_cases hneg : 1 - 8 * Real.exp (2 - 2 * α) ≤ 0
  · exact hneg.trans (div_nonneg tvDist_nonneg zero_le_two)
  push Not at hneg
  have hα : 1 < α := by
    by_contra hle
    push Not at hle
    have : 1 ≤ Real.exp (2 - 2 * α) := Real.one_le_exp (by linarith)
    linarith
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    subst hn1
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, mul_one] at ht
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have htv := one_sub_eight_div_mul_pow_le_tvDist_hypercubeWalk_pow_div_two n hn2 x t
  have hexp := exp_two_mul_sub_two_le n hn2 hα ht
  have h8 : 8 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ (2 * t)) ≤ 8 * Real.exp (2 - 2 * α) := by
    rw [show 2 - 2 * α = -(2 * α - 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hexp
  linarith

/-- **Lower bound for the lazy hypercube walk** (Levin–Peres, Proposition 7.14 and (7.20)). For
`n ≥ 1`, every real `α`, and every `t ≤ (n / 2) log n - α n`,
`1 - 8 exp (2 - 2 α) ≤ (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t`. -/
theorem le_tvToStationary_hypercubeWalk (n : ℕ) [NeZero n] {t : ℕ} {α : ℝ}
    (ht : (t : ℝ) ≤ (n : ℝ) / 2 * Real.log n - α * n) :
    1 - 8 * Real.exp (2 - 2 * α) ≤
      (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t :=
  (le_tvDist_hypercubeWalk_pow_div_two n (fun _ ↦ true) ht).trans
    ((hypercubeWalk n).tvDist_pow_apply_div_two_le_tvToStationary _)

/-! ### Sharpness examples -/

/-- Necessity of `∫ f ∂μ ≠ ∫ f ∂ν` in `one_sub_eight_div_sq_le_tvDist_div_two`: for `μ = ν = δ_()`
and `f = 0`, the separation inequality holds vacuously for `r = 4`, yet `tvDist μ ν / 2 = 0 < 1/2`.
-/
example :
    let μ : Measure Unit := Measure.dirac ()
    let f : Unit → ℝ := 0
    (4 : ℝ) * √(max (variance f μ) (variance f μ)) ≤ |∫ x, f x ∂μ - ∫ x, f x ∂μ| ∧
      tvDist μ μ / 2 < 1 - 8 / (4 : ℝ) ^ 2 := by
  refine ⟨by simp, ?_⟩
  norm_num [tvDist_self]

/-- Necessity of `0 < r` (not merely `r ≠ 0`) in `one_sub_eight_div_sq_le_tvDist_div_two`: on
`Bool` with `μ = δ_true`, `ν = uniformOn Set.univ`, `f = 1_{true}`, and `r = -5`, the means differ
and the separation inequality holds, yet `tvDist μ ν / 2 = 1/2 < 17/25 = 1 - 8 / (-5)²`. -/
example :
    let μ : Measure Bool := Measure.dirac true
    let ν : Measure Bool := uniformOn Set.univ
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    ∫ x, f x ∂μ ≠ ∫ x, f x ∂ν ∧
      (-5 : ℝ) * √(max (variance f μ) (variance f ν)) ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν| ∧
      tvDist μ ν / 2 < 1 - 8 / (-5 : ℝ) ^ 2 := by
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hν : ∫ x : Bool, (if x then (1 : ℝ) else 0) ∂uniformOn Set.univ = 1 / 2 := by
    rw [integral_uniformOn_univ]
    norm_num
  have hμ : ∫ x : Bool, (if x then (1 : ℝ) else 0) ∂Measure.dirac true = 1 := by simp
  refine ⟨by rw [hμ, hν]; norm_num, ?_, ?_⟩
  · have hnonpos : (-5 : ℝ) * √(max (variance (fun b : Bool ↦ if b then (1 : ℝ) else 0)
        (Measure.dirac true))
        (variance (fun b : Bool ↦ if b then (1 : ℝ) else 0) (uniformOn Set.univ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact hnonpos.trans (abs_nonneg _)
  · rw [tvDist_dirac_left, uniformOn_univ_real_singleton]
    norm_num

/-- Necessity of `[NeZero n]` in `le_tvToStationary_hypercubeWalk`: for `n = 0`, `t = 0`, and
`α = 3`, the time hypothesis `0 ≤ 0` holds, yet `d(0) = 0 < 1 - 8 exp (-4)`. -/
example :
    ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) / 2 * Real.log (0 : ℕ) - 3 * (0 : ℕ) ∧
      (hypercubeWalk 0).tvToStationary (uniformOn Set.univ) 0 <
        1 - 8 * Real.exp (2 - 2 * 3) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 0 → Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨by simp, ?_⟩
  have h0 : (hypercubeWalk 0).tvToStationary (uniformOn Set.univ) 0 = 0 := by
    rw [Kernel.tvToStationary_zero]
    simp [uniformOn_univ_real_singleton]
  have hexp : (16 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ zero_le_two h1 4
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have h8 : 8 * Real.exp (-4) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 4) zero_lt_two]
    linarith
  rw [h0, show (2 - 2 * 3 : ℝ) = -4 by norm_num]
  linarith

/-- Necessity of `[Nonempty β]` in `uniformOn_real_forall_notMem`: for `α = Unit`, `β = Empty`,
and `S = ∅`, the space `Unit → Empty` is empty so the uniform mass is `0`, whereas
`(1 - 0 / 0) ^ 1 = 1`. -/
example :
    (uniformOn (Set.univ : Set (Unit → Empty))).real {f | ∀ s, f s ∉ (∅ : Finset Empty)} ≠
      (1 - ((∅ : Finset Empty).card : ℝ) / Fintype.card Empty) ^ Fintype.card Unit := by
  have h : (Set.univ : Set (Unit → Empty)) = ∅ := Set.eq_empty_of_isEmpty _
  simp [h, uniformOn_empty_meas]

end TauCeti.Probability
