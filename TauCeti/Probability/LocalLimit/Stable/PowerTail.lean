/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.PowerTail
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.LocalLimit.Stable.NormalAttraction

/-!
# Local limit theorems for integer laws with power-law tails

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that the tails are
asymptotic to powers of index `α ∈ (0, 2)`: as `x → ∞`,

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)`

with `s > 0`, where `C_α = Γ(α) sin (π α / 2) / π` is `stableTailConstant α`. Any two limits
`c₁, c₂ ≥ 0` that are not both zero have this form, with `β = (c₁ - c₂) / (c₁ + c₂)` and
`2 C_α s ^ α = c₁ + c₂`
(`TauCeti.Probability.exists_rpow_mul_one_add_eq_and_one_sub_eq`).

This file proves the local limit theorem for `Sₙ` with explicit constants: uniformly over the `k` in
`n c + dℤ`,

`n ^ (1 / α) / d · P(Sₙ = k) - f((k - bₙ) / n ^ (1 / α)) → 0`,

where

* for `α < 1` there is no centering, `bₙ = 0`, and `f` is the density of
  `stableMeasure α β s (β s tan (π α / 2))`;
* for `α > 1` the centering is `bₙ = n E[X 0]`, and `f` is the same density;
* for symmetric summands and every `α ∈ (0, 2)`, including `α = 1`, there is no centering, and `f`
  is the density of `stableMeasure α 0 s 0`.

The location `β s tan (π α / 2)` is the one for which the stable law is strictly stable: in Nolan's
`S₁` parametrization its location is zero. Laws with `α = 1` that are not symmetric are not covered,
since they need a different centering.

By `TauCeti.isLittleO_charFun_sub_of_tendsto_tails_of_lt_one` and its companions, the
characteristic function of `X 0` agrees with that of the stable law up to `o(|t| ^ α)`, because the
stable law has the same tail constants. The theorems follow from the local limit theorem under
normal attraction,
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_lt_one`: the case `α < 1`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_one_lt`: the case
  `1 < α < 2`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tail_of_symmetric`: symmetric
  summands, `0 < α < 2`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6, and Theorem 4.2.1, p. 121.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §35 and §50.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics Real Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {α β : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mass of a right tail of the law of a random variable. -/
private theorem measureReal_lt_eq_map_real_Ioi {Y : Ω → ℝ} (hY : AEMeasurable Y P) (x : ℝ) :
    P.real {ω | x < Y ω} = (P.map Y).real (Ioi x) := by
  simpa only [Ioi_def] using (hasLaw_map hY).measureReal_eq (p := fun y ↦ x < y) measurableSet_Ioi

/-- Setup for the two theorems with tails on both sides. Let `Y` be a real random variable with
`x ^ α P(Y > x) → C_α s ^ α (1 + β)` and `x ^ α P(Y < -x) → C_α s ^ α (1 - β)`, where `0 < α < 2`
and `s > 0`. Then `|β| ≤ 1`, and the law of `Y` has the same two tail limits. -/
private theorem abs_le_one_and_tendsto_map_tails {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < Y ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | Y ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    |β| ≤ 1 ∧
      Tendsto (fun x : ℝ ↦ x ^ α * (P.map Y).real (Ioi x)) atTop
        (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))) ∧
      Tendsto (fun x : ℝ ↦ x ^ α * (P.map Y).real (Iio (-x))) atTop
        (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β))) := by
  have hK : 0 < stableTailConstant α * (s : ℝ) ^ α :=
    mul_pos (stableTailConstant_pos hα) (rpow_pos_of_pos (NNReal.coe_pos.2 hs) α)
  have hnn {A : ℝ → Set Ω} : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ α * P.real (A x) := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  have h1 := nonneg_of_mul_nonneg_right (ge_of_tendsto hright hnn) hK
  have h2 := nonneg_of_mul_nonneg_right (ge_of_tendsto hleft hnn) hK
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · simpa only [measureReal_lt_eq_map_real_Ioi hY] using hright
  · refine hleft.congr fun x ↦ ?_
    congr 1
    simpa only [Iio_def] using
      (hasLaw_map hY).measureReal_eq (p := fun y ↦ y < -x) measurableSet_Iio

/-- The local limit theorem for normal attraction to a stable law, away from `α = 1`, centred at
`n` times the `S₁` location of the limit. -/
private theorem localLimit_lattice_of_isLittleO_of_ne_one {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα : α ≠ 1) (e : ℝ)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t -
      charFun (stableMeasure α β s (β * s * tan (π * α / 2) + e)) t) =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * tan (π * α / 2)) ((k - n * e) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  intro ε hε
  filter_upwards [hindep.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure hident hspan hs
    hφ ε hε, eventually_gt_atTop 0] with n hn hn0 k hk
  have : (n : ℝ) ^ α⁻¹ ≠ 0 := by positivity
  have hshift : (k - stableCentering α β s (β * s * tan (π * α / 2) + e) n) / (n : ℝ) ^ α⁻¹ - e =
      (k - n * e) / (n : ℝ) ^ α⁻¹ := by
    rw [stableCentering_of_ne_one hα, stableS1Location_of_ne_one hα]
    field_simp
    ring
  simpa only [stablePDFReal_add_location, hshift] using hn k hk

/-- **The lattice local limit theorem for power-law tails of index `0 < α < 1`.** Let `X 0, X 1, …`
be independent identically distributed integer random variables of maximal span `d` on `c + dℤ`,
with `x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) / d · P(Sₙ = k)` and `f (k / n ^ (1 / α))` tends to zero uniformly over the `k`
in `n c + dℤ`, where `f` is the density of the stable law `stableMeasure α β s (β s tan (π α / 2))`.
The hypotheses force `|β| ≤ 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_lt_one
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα0 : 0 < α)
    (hα : α < 1)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * tan (π * α / 2)) (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hX : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0, by linarith⟩
  obtain ⟨hβ, hright', hleft'⟩ := abs_le_one_and_tendsto_map_tails hX hα2 hs hright hleft
  have := isProbabilityMeasure_stableMeasure ⟨hα0, hα2.2.le⟩ hβ s (β * s * tan (π * α / 2) + 0)
  simpa using localLimit_lattice_of_isLittleO_of_ne_one hindep hident hspan hs hα.ne 0
    (isLittleO_charFun_sub_of_tendsto_tails_of_lt_one hα hright' hleft'
      (tendsto_rpow_mul_stableMeasure_real_Ioi hα2 hβ)
      (tendsto_rpow_mul_stableMeasure_real_Iio_neg hα2 hβ))

/-- **The lattice local limit theorem for power-law tails of index `1 < α < 2`.** Let `X 0, X 1, …`
be independent identically distributed integer random variables of maximal span `d` on `c + dℤ`,
with `x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` for some
`s > 0`, where `C_α = stableTailConstant α`. Then, with `Sₙ = X 0 + ⋯ + X (n - 1)`, the difference
between `n ^ (1 / α) / d · P(Sₙ = k)` and `f ((k - n E[X 0]) / n ^ (1 / α))` tends to zero uniformly
over the `k` in `n c + dℤ`, where `f` is the density of the stable law
`stableMeasure α β s (β s tan (π α / 2))`. The hypotheses force `|β| ≤ 1` and make `X 0`
integrable. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_of_one_lt
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα1 : 1 < α)
    (hα : α < 2)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * tan (π * α / 2))
          ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hX : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hα2 : α ∈ Ioo 0 2 := ⟨by linarith, hα⟩
  obtain ⟨hβ, hright', hleft'⟩ := abs_le_one_and_tendsto_map_tails hX hα2 hs hright hleft
  set e := ∫ ω, (X 0 ω : ℝ) ∂P with he
  have := isProbabilityMeasure_stableMeasure ⟨hα2.1, hα.le⟩ hβ s (β * s * tan (π * α / 2) + e)
  refine localLimit_lattice_of_isLittleO_of_ne_one hindep hident hspan hs hα1.ne' e
    (isLittleO_charFun_sub_of_tendsto_tails_of_one_lt hα1 hα hright' hleft'
      (tendsto_rpow_mul_stableMeasure_real_Ioi hα2 hβ)
      (tendsto_rpow_mul_stableMeasure_real_Iio_neg hα2 hβ) ?_)
  rw [integral_id_stableMeasure ⟨hα1, hα.le⟩ hβ, stableS1Location_of_ne_one hα1.ne',
    integral_map (f := fun x ↦ x) hX aestronglyMeasurable_id, ← he, add_sub_cancel_left]

/-- **The lattice local limit theorem for symmetric laws with power-law tails of index
`0 < α < 2`.** Let `X 0, X 1, …` be independent identically distributed integer random variables of
maximal span `d` on `c + dℤ`, such that `X 0` and `-X 0` have the same law and
`x ^ α P(X 0 > x) → C_α s ^ α` for some `s > 0`, where `C_α = stableTailConstant α`. Then, with
`Sₙ = X 0 + ⋯ + X (n - 1)`, the difference between `n ^ (1 / α) / d · P(Sₙ = k)` and
`f (k / n ^ (1 / α))` tends to zero uniformly over the `k` in `n c + dℤ`, where `f` is the density
of the symmetric stable law `stableMeasure α 0 s 0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tail_of_symmetric
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα : α ∈ Ioo 0 2)
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α 0 s 0 (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hX : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hβ : |(0 : ℝ)| ≤ 1 := by simp
  have := isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ hβ s 0
  have : (P.map fun ω ↦ (X 0 ω : ℝ)).IsNegInvariant := by
    constructor
    have h := (hsymm.comp (measurable_of_countable (Int.cast : ℤ → ℝ))).map_eq
    rw [Measure.neg_def, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX]
    simpa [Function.comp_def] using h
  simpa only [stableCentering_zero_skew_zero_location, sub_zero] using
    hindep.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure (β := 0) (m := 0) hident hspan
      hs (isLittleO_charFun_sub_of_tendsto_tail_of_isNegInvariant hα.2
        (by simpa only [measureReal_lt_eq_map_real_Ioi hX] using htail)
        (by simpa using tendsto_rpow_mul_stableMeasure_real_Ioi (s := s) (m := 0) hα hβ))

end TauCeti.Probability
