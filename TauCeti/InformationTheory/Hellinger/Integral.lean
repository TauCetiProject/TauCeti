/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The Hellinger integral of order `α`

For measures `P` and `Q` on a measurable space and a real number `α`, the *Hellinger integral of
order `α`* is `∫⁻ p^α q^(1-α) dν`, where `p` and `q` are the densities of `P` and `Q` with respect
to `ν = P + Q` and the powers are taken in `ℝ≥0∞`. The conventions of `ℝ≥0∞` (`0 ^ y = ∞` for
`y < 0` and `0 * ∞ = 0`) make the integrand `∞` where `q = 0 < p` and `α > 1`, and `0` where
`p = q = 0`, as in van Erven and Harremoës.

The Hellinger integral is the quantity behind the Rényi divergence `log H / (α - 1)` of order
`α`. Only the orders `0 < α`, `α ≠ 1` are of interest there; each statement below states the
hypotheses on `α` it uses. At order `1/2` it is the Hellinger affinity
`TauCeti.hellingerAffinity` (`TauCeti.hellingerIntegral_one_half`).

## Main definitions

* `TauCeti.hellingerIntegral α P Q`: the Hellinger integral `∫⁻ p^α q^(1-α) d(P + Q)`.

## Main results

* `TauCeti.hellingerIntegral_eq_lintegral`: for σ-finite `P` and `Q`, the Hellinger integral may
  be computed from the densities with respect to any σ-finite measure dominating both.
* `TauCeti.hellingerIntegral_eq_lintegral_of_eq_withDensity`: for σ-finite `P` and `Q` with
  densities `f`, `g` relative to a σ-finite measure `μ`, both almost everywhere measurable with
  respect to `μ`, it is `∫⁻ f^α g^(1-α) dμ`.
* `TauCeti.hellingerIntegral_eq_lintegral_rnDeriv_rpow`: if `α < 1` or `P ≪ Q`, it is
  `∫⁻ (dP/dQ)^α dQ`.
* `TauCeti.hellingerIntegral_eq_top_of_not_absolutelyContinuous`: if `α > 1` and `P` is not
  absolutely continuous with respect to `Q`, it is `∞`.
* `TauCeti.integrable_toReal_rnDeriv_rpow`, `TauCeti.hellingerIntegral_eq_ofReal_integral`: a
  finite Hellinger integral is the real integral `∫ (dP/dQ)^α dQ` for `0 ≤ α`, if `α < 1` or
  `P ≪ Q`.
* `TauCeti.hellingerIntegral_mono_left`: for `0 ≤ α`, the Hellinger integral is monotone in
  the first measure.
* `TauCeti.hellingerIntegral_eq_zero_iff_of_one_le`: for `α ≥ 1`, it vanishes exactly when
  `P = 0`.
* `TauCeti.hellingerIntegral_le_one`, `TauCeti.one_le_hellingerIntegral`: for probability
  measures it lies in `[0, 1]` when `0 ≤ α ≤ 1` and in `[1, ∞]` when `α ≥ 1`;
  `TauCeti.one_le_hellingerIntegral_of_nonpos` gives `[1, ∞]` when `α ≤ 0`.
* `TauCeti.hellingerIntegral_eq_zero_iff`: for `0 < α < 1` it vanishes exactly for mutually
  singular measures; `TauCeti.hellingerIntegral_ne_zero_of_not_mutuallySingular` gives
  nonvanishing at every real order for measures that are not mutually singular.
* `TauCeti.hellingerIntegral_eq_one_iff`: for probability measures and `0 < α`, `α ≠ 1`, it is
  `1` exactly when the measures are equal.
* `TauCeti.hellingerIntegral_cond`: the Hellinger integral of a conditional law `Q[|A]` against
  `Q` is `Q(A)^(1-α)` for `α > 0`.
* `TauCeti.hellingerIntegral_one_sub`: the skew symmetry
  `hellingerIntegral (1 - α) P Q = hellingerIntegral α Q P`.
* `TauCeti.hellingerIntegral_le_rpow_mul_rpow`: log-convexity in the order,
  `H_{(1-t)a+tb} ≤ H_a^(1-t) H_b^t` for `a, b ≥ 0` and `0 ≤ t ≤ 1`, if `a, b ≤ 1` or `P ≪ Q`.
* `TauCeti.convexOn_log_toReal_hellingerIntegral`: for σ-finite measures that are not mutually
  singular, its logarithm is convex on the set of real orders at which it is finite.
* `TauCeti.haveLebesgueDecomposition_of_hellingerIntegral_ne_zero_ne_top`: whenever the Hellinger
  integral is neither `0` nor `∞`, both `P` and `Q` have a Lebesgue decomposition with respect to
  `P + Q`.
* `TauCeti.measure_le_hellingerIntegral_rpow_mul_rpow_of_ne_zero_ne_top`,
  `TauCeti.measure_le_hellingerIntegral_rpow_mul_rpow`: Hölder inequality bound
  `P A ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α)` for `1 ≤ α`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, Remark 1 and the
  discussion after it, p. 4; Example 1, p. 1 (conditional laws); the proof of Theorem 8, p. 8
  (the equality case).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Hellinger integral `∫⁻ p^α q^(1-α) dν` of order `α` of two measures `P` and `Q`, where
`p` and `q` are the densities of `P` and `Q` with respect to `ν = P + Q`, and the powers are taken
in `ℝ≥0∞`. By `hellingerIntegral_eq_lintegral`, for σ-finite `P` and `Q` any σ-finite measure
dominating both gives the same value. -/
noncomputable def hellingerIntegral (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q)

/-- The defining formula of the Hellinger integral, with densities relative to `P + Q`. -/
theorem hellingerIntegral_def (α : ℝ) (P Q : Measure X) :
    hellingerIntegral α P Q =
      ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) :=
  (rfl)

/-- Skew symmetry of the Hellinger integral: exchanging the measures replaces the order `α` by
`1 - α`. -/
theorem hellingerIntegral_one_sub (α : ℝ) (P Q : Measure X) :
    hellingerIntegral (1 - α) P Q = hellingerIntegral α Q P := by
  rw [hellingerIntegral_def, hellingerIntegral_def, add_comm Q P, sub_sub_cancel]
  exact lintegral_congr fun _ ↦ mul_comm _ _

private lemma measurable_rnDeriv_rpow_mul_rpow (α : ℝ) (P Q μ : Measure X) :
    Measurable fun x ↦ P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) :=
  ((P.measurable_rnDeriv μ).pow_const α).mul ((Q.measurable_rnDeriv μ).pow_const (1 - α))

/-- The Hellinger integral of σ-finite `P` and `Q` does not depend on the dominating measure: for
every σ-finite `μ` with `P ≪ μ` and `Q ≪ μ`, it is `∫⁻ (dP/dμ)^α (dQ/dμ)^(1-α) dμ`. -/
theorem hellingerIntegral_eq_lintegral {P Q μ : Measure X} [SigmaFinite P] [SigmaFinite Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) (α : ℝ) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) ∂μ := by
  rw [hellingerIntegral_def, ← lintegral_rnDeriv_mul (hP.add_left hQ)
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable]
  refine lintegral_congr_ae ?_
  -- With `r = d(P + Q)/dμ`, `dP/dμ = p r` and `dQ/dμ = q r`, and
  -- `(p r)^α (q r)^(1-α) = r p^α q^(1-α)` where `0 < r < ∞`; where `r = 0` both sides vanish.
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_self_add P Q),
    Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_add_self P Q),
    (P + Q).rnDeriv_lt_top μ] with x hPx hQx hr
  rw [← hPx, ← hQx, Pi.mul_apply, Pi.mul_apply]
  set r := (P + Q).rnDeriv μ x
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, mul_zero, zero_mul, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  rw [ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne,
    ENNReal.mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne, mul_mul_mul_comm,
    ← ENNReal.rpow_add _ _ hr0 hr.ne, add_sub_cancel, ENNReal.rpow_one, mul_comm]

/-- The Hellinger integral of σ-finite measures with densities `f` and `g` relative to a
σ-finite measure `μ`, both almost everywhere measurable with respect to `μ`, is
`∫⁻ f^α g^(1-α) dμ`. The proof is the former direct proof of
`hellingerAffinity_eq_integral_of_eq_withDensity`, which is derived from this lemma. -/
theorem hellingerIntegral_eq_lintegral_of_eq_withDensity {P Q μ : Measure X} [SigmaFinite P]
    [SigmaFinite Q] [SigmaFinite μ] {f g : X → ℝ≥0∞} (hP : P = μ.withDensity f)
    (hQ : Q = μ.withDensity g) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (α : ℝ) :
    hellingerIntegral α P Q = ∫⁻ x, f x ^ α * g x ^ (1 - α) ∂μ := by
  subst P Q
  rw [hellingerIntegral_eq_lintegral (withDensity_absolutelyContinuous μ f)
    (withDensity_absolutelyContinuous μ g)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ μ hf, Measure.rnDeriv_withDensity₀ μ hg]
    with x hfx hgx
  rw [hfx, hgx]

/-- The Hellinger integral of a σ-finite measure with itself is its total mass, for every
order. -/
@[simp]
theorem hellingerIntegral_self (α : ℝ) (P : Measure X) [SigmaFinite P] :
    hellingerIntegral α P P = P univ := by
  rw [hellingerIntegral_eq_lintegral (μ := P) .rfl .rfl, ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self P] with x hx
  simp [hx]

/-- The Hellinger integral of order `1` of σ-finite `P` and `Q` is the total mass of `P`. -/
@[simp]
theorem hellingerIntegral_one (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 1 P Q = P univ := by
  simp only [hellingerIntegral_def, ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
  exact Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)

/-- The Hellinger integral of order `0` of σ-finite `P` and `Q` is the total mass of `Q`. -/
@[simp]
theorem hellingerIntegral_zero (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 0 P Q = Q univ := by
  rw [← sub_self 1, hellingerIntegral_one_sub, hellingerIntegral_one]

/-- If `α < 1`, or if `P ≪ Q`, the Hellinger integral is `∫⁻ (dP/dQ)^α dQ`. For `α > 1` and `P`
not absolutely continuous with respect to `Q`, the Hellinger integral is `∞`
(`hellingerIntegral_eq_top_of_not_absolutelyContinuous`), while this integral may be finite. -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (h : α < 1 ∨ P ≪ Q) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  -- Where `dQ/d(P + Q)` vanishes, so does the integrand of the Hellinger integral.
  have h0 : ∀ᵐ x ∂(P + Q), Q.rnDeriv (P + Q) x = 0 →
      P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) = 0 := by
    rcases h with hα | hPQ
    · exact ae_of_all _ fun x hq ↦ by rw [hq, ENNReal.zero_rpow_of_pos (sub_pos.mpr hα), mul_zero]
    · filter_upwards [Measure.ae_rnDeriv_eq_zero_imp (κ := P + Q) hPQ] with x hx hq
      rw [hx hq, hq, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
  calc hellingerIntegral α P Q
      = ∫⁻ x, Q.rnDeriv (P + Q) x * (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂(P + Q) := by
        rw [hellingerIntegral_def]
        refine lintegral_congr_ae ?_
        filter_upwards [h0, Q.rnDeriv_lt_top (P + Q)] with x h0x hq
        by_cases hq0 : Q.rnDeriv (P + Q) x = 0
        · rw [h0x hq0, hq0, zero_mul]
        rw [div_eq_mul_inv,
          ENNReal.mul_rpow_of_ne_zero_of_ne_top _ (ENNReal.inv_ne_zero.mpr hq.ne)
            (ENNReal.inv_ne_top.mpr hq0), ENNReal.inv_rpow, ENNReal.rpow_sub _ _ hq0 hq.ne,
          ENNReal.rpow_one, div_eq_mul_inv]
        ring
    _ = ∫⁻ x, (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂Q :=
        lintegral_rnDeriv_mul hQ
          (((P.measurable_rnDeriv _).div (Q.measurable_rnDeriv _)).pow_const α).aemeasurable
    _ = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q :=
        lintegral_congr_ae ((Measure.rnDeriv_eq_div hP hQ).mono fun x hx ↦ by simp only [hx])

/-- Hölder's inequality for the Hellinger integral of σ-finite measures: for `0 ≤ t ≤ 1` and real
orders `a` and `b` at which the integrand `p^α q^(1-α)` is finite almost everywhere,
`H_{(1-t)a+tb} ≤ H_a^(1-t) H_b^t`. -/
private lemma hellingerIntegral_le_rpow_mul_rpow_of_ae_ne_top {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {a b t : ℝ}
    (ha : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ^ a * Q.rnDeriv (P + Q) x ^ (1 - a) ≠ ∞)
    (hb : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ^ b * Q.rnDeriv (P + Q) x ^ (1 - b) ≠ ∞)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    hellingerIntegral ((1 - t) * a + t * b) P Q ≤
      hellingerIntegral a P Q ^ (1 - t) * hellingerIntegral b P Q ^ t := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hsub : 1 - ((1 - t) * a + t * b) = (1 - t) * (1 - a) + t * (1 - b) := by ring
  -- Where `u = 0 < v < ∞`, finiteness of `u^c v^d` excludes `c < 0`.
  have hnonneg {u v : ℝ≥0∞} {c d : ℝ} (hv₀ : v ≠ 0) (hv : v ≠ ∞) (h : u ^ c * v ^ d ≠ ∞)
      (hu : u = 0) : 0 ≤ c := by
    refine not_lt.mp fun hc ↦ h ?_
    rw [hu, ENNReal.zero_rpow_of_neg hc,
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hv₀) hv).ne']
  have hadd {u : ℝ≥0∞} {c d : ℝ} (hu : u ≠ ∞) (hc : u = 0 → 0 ≤ c) (hd : u = 0 → 0 ≤ d) :
      u ^ ((1 - t) * c + t * d) = (u ^ c) ^ (1 - t) * (u ^ d) ^ t := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm c, mul_comm d]
    by_cases hu₀ : u = 0
    · exact ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hs (hc hu₀)) (mul_nonneg ht₀ (hd hu₀))
    · exact ENNReal.rpow_add _ _ hu₀ hu
  simp only [hellingerIntegral_def]
  refine (lintegral_mono_ae ?_).trans (ENNReal.lintegral_mul_norm_pow_le
    (measurable_rnDeriv_rpow_mul_rpow a P Q _).aemeasurable
    (measurable_rnDeriv_rpow_mul_rpow b P Q _).aemeasurable hs ht₀ (sub_add_cancel 1 t))
  filter_upwards [ha, hb, P.rnDeriv_ne_top (P + Q), Q.rnDeriv_ne_top (P + Q)] with x hax hbx hp hq
  by_cases h₀ : P.rnDeriv (P + Q) x = 0 ∧ Q.rnDeriv (P + Q) x = 0
  · rw [h₀.1, h₀.2, ENNReal.zero_rpow_mul_zero_rpow_one_sub]
    exact zero_le
  have hq₀ (h : P.rnDeriv (P + Q) x = 0) : Q.rnDeriv (P + Q) x ≠ 0 := fun h' ↦ h₀ ⟨h, h'⟩
  have hp₀ (h : Q.rnDeriv (P + Q) x = 0) : P.rnDeriv (P + Q) x ≠ 0 := fun h' ↦ h₀ ⟨h', h⟩
  -- `p^((1-t)a+tb) q^((1-t)(1-a)+t(1-b)) = (p^a q^(1-a))^(1-t) (p^b q^(1-b))^t`
  rw [hsub, hadd hp (fun h ↦ hnonneg (hq₀ h) hq hax h) (fun h ↦ hnonneg (hq₀ h) hq hbx h),
    hadd hq (fun h ↦ hnonneg (hp₀ h) hp (by rwa [mul_comm]) h)
      (fun h ↦ hnonneg (hp₀ h) hp (by rwa [mul_comm]) h),
    ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.mul_rpow_of_nonneg _ _ ht₀, mul_mul_mul_comm]

/-- **Log-convexity of the Hellinger integral in the order.** For σ-finite `P` and `Q`, orders
`a, b ≥ 0` and `0 ≤ t ≤ 1`, `H_{(1-t)a+tb} ≤ H_a^(1-t) H_b^t` if `a, b ≤ 1` or `P ≪ Q`. For
mutually singular probability measures it fails between the orders `1/2` and `3/2`, where
`H_{1/2} = 0`, `H_{3/2} = ∞` and `H_1 = 1`. -/
theorem hellingerIntegral_le_rpow_mul_rpow {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 1 ∧ b ≤ 1 ∨ P ≪ Q) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    hellingerIntegral ((1 - t) * a + t * b) P Q ≤
      hellingerIntegral a P Q ^ (1 - t) * hellingerIntegral b P Q ^ t := by
  rcases h with ⟨ha₁, hb₁⟩ | hPQ
  · have hfin {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
        ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ^ c * Q.rnDeriv (P + Q) x ^ (1 - c) ≠ ∞ := by
      filter_upwards [P.rnDeriv_ne_top (P + Q), Q.rnDeriv_ne_top (P + Q)] with x hp hq
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hc₀ hp)
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hc₁) hq)
    exact hellingerIntegral_le_rpow_mul_rpow_of_ae_ne_top (hfin ha ha₁) (hfin hb hb₁) ht₀ ht₁
  · simp only [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ)]
    exact lintegral_rpow_le_rpow_mul_rpow (P.measurable_rnDeriv Q).aemeasurable ha hb ht₀ ht₁

/-- For `α > 1`, the Hellinger integral is `∞` unless `P` is absolutely continuous with respect
to `Q`: the integrand is `∞` where `q = 0 < p`, a set of positive `P + Q`-measure. -/
theorem hellingerIntegral_eq_top_of_not_absolutelyContinuous {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 < α) (hPQ : ¬P ≪ Q) : hellingerIntegral α P Q = ∞ := by
  rw [Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_add_self P Q)] at hPQ
  rw [hellingerIntegral_def]
  refine lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable fun h ↦ hPQ ?_
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) h)
  simp only [mem_ofPred_eq, not_imp] at hx ⊢
  have hp : P.rnDeriv (P + Q) x ^ α ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [hx.2 h, by linarith]
  rw [hx.1, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hp]

/-- For `0 ≤ α`, the Hellinger integral is monotone in the first measure: `P₁ ≤ P₂` gives
`H_α(P₁, Q) ≤ H_α(P₂, Q)`. -/
theorem hellingerIntegral_mono_left {P₁ P₂ Q : Measure X} [SigmaFinite P₂] [SigmaFinite Q]
    {α : ℝ} (hα : 0 ≤ α) (h : P₁ ≤ P₂) : hellingerIntegral α P₁ Q ≤ hellingerIntegral α P₂ Q := by
  have := Measure.sigmaFinite_of_le P₂ h
  have hP₂ := Measure.absolutelyContinuous_self_add P₂ Q
  have hQ := Measure.absolutelyContinuous_add_self P₂ Q
  rw [hellingerIntegral_eq_lintegral ((Measure.absolutelyContinuous_of_le h).trans hP₂) hQ,
    hellingerIntegral_eq_lintegral hP₂ hQ]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.rnDeriv_le_rnDeriv_of_le (ν := P₂ + Q) h] with x hx
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx hα) zero_le

/-- If the Hellinger integral of σ-finite measures is finite, then `(dP/dQ)^α` is `Q`-integrable
as a real function. -/
theorem integrable_toReal_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hH : hellingerIntegral α P Q ≠ ∞) :
    Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q := by
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH
  · have : IsFiniteMeasure P := ⟨(hellingerIntegral_one P Q ▸ hH).lt_top⟩
    simpa only [Real.rpow_one] using Measure.integrable_toReal_rnDeriv
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      exact hH (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ)
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ)] at hH
    simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top ((P.measurable_rnDeriv Q).pow_const α).aemeasurable hH

/-- For `α ≥ 1`, the Hellinger integral of σ-finite measures vanishes exactly when `P = 0`. -/
theorem hellingerIntegral_eq_zero_iff_of_one_le {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 ≤ α) : hellingerIntegral α P Q = 0 ↔ P = 0 := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [hellingerIntegral_one, Measure.measure_univ_eq_zero]
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hPQ : P ≪ Q := by
      by_contra hPQ
      rw [hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ] at h
      exact ENNReal.top_ne_zero h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr hPQ),
      lintegral_eq_zero_iff ((P.measurable_rnDeriv Q).pow_const α)] at h
    refine Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hPQ
      ((Measure.rnDeriv_eq_zero P Q).mp ?_)
    filter_upwards [h] with x hx
    simpa [ENNReal.rpow_eq_zero_iff, hα0, hα0.not_gt] using hx
  · subst h
    rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inr (.zero Q)),
      lintegral_eq_zero_iff ((Measure.measurable_rnDeriv 0 Q).pow_const α)]
    filter_upwards [Measure.rnDeriv_zero Q] with x hx
    simp [hx, ENNReal.zero_rpow_of_pos hα0]

/-- If `0 ≤ α`, if `α < 1` or `P ≪ Q`, and if `(dP/dQ)^α` is `Q`-integrable, then the Hellinger
integral is `ENNReal.ofReal` of the real integral `∫ (dP/dQ)^α dQ`. -/
theorem hellingerIntegral_eq_ofReal_integral {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 0 ≤ α) (h : α < 1 ∨ P ≪ Q)
    (hint : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ α) Q) :
    hellingerIntegral α P Q = ENNReal.ofReal (∫ x, (P.rnDeriv Q x).toReal ^ α ∂Q) := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow h, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [P.rnDeriv_lt_top Q] with x hx
  rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hα hx.ne)]

/-- `∫⁻ a p d(P + Q) = a P(X)`, where `p` is the density of `P` with respect to `P + Q`. -/
private lemma lintegral_const_mul_rnDeriv_self_add (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] (a : ℝ≥0∞) : ∫⁻ x, a * P.rnDeriv (P + Q) x ∂(P + Q) = a * P univ := by
  rw [lintegral_const_mul _ (P.measurable_rnDeriv _),
    Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)]

/-- `∫⁻ (f + b q) d(P + Q) = ∫⁻ f d(P + Q) + b Q(X)` for measurable `f`, where `q` is the density
of `Q` with respect to `P + Q`. -/
private lemma lintegral_add_const_mul_rnDeriv_add_self (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] {f : X → ℝ≥0∞} (hf : Measurable f) (b : ℝ≥0∞) :
    ∫⁻ x, f x + b * Q.rnDeriv (P + Q) x ∂(P + Q) = ∫⁻ x, f x ∂(P + Q) + b * Q univ := by
  rw [lintegral_add_left hf, lintegral_const_mul _ (Q.measurable_rnDeriv _),
    Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_add_self P Q)]

/-- For `0 ≤ α ≤ 1`, the integrand `p^α q^(1-α)` of the Hellinger integral is at most
`α p + (1 - α) q`: the weighted inequality of arithmetic and geometric means
`ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`, with factors and summands in the integrand's
order. -/
private lemma rnDeriv_rpow_mul_rpow_le_ofReal_mul_add {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (P Q : Measure X) (x : X) :
    P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ≤
      ENNReal.ofReal α * P.rnDeriv (P + Q) x + ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x :=
  (mul_comm _ _).trans_le
    ((ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hα0 hα1 _ _).trans_eq (add_comm _ _))

/-- The equality case of `rnDeriv_rpow_mul_rpow_le_ofReal_mul_add`: for `0 < α < 1` and finite
densities `p` and `q`, `p^α q^(1-α) = α p + (1 - α) q` exactly when `p = q`. -/
private lemma rnDeriv_rpow_mul_rpow_eq_ofReal_mul_add_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P Q : Measure X} {x : X} (hp : P.rnDeriv (P + Q) x ≠ ∞) (hq : Q.rnDeriv (P + Q) x ≠ ∞) :
    P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) =
        ENNReal.ofReal α * P.rnDeriv (P + Q) x + ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x ↔
      P.rnDeriv (P + Q) x = Q.rnDeriv (P + Q) x := by
  rw [mul_comm (P.rnDeriv (P + Q) x ^ α), add_comm (ENNReal.ofReal α * _),
    ENNReal.geom_mean_eq_arith_mean2_weighted_ofReal_iff hα0 hα1 hq hp, eq_comm]

/-- For probability measures and `0 ≤ α ≤ 1`, the bound `α P(X) + (1 - α) Q(X)` of
`hellingerIntegral_le_mul_add_mul` is `1`. -/
private lemma ofReal_mul_measure_univ_add_ofReal_mul_measure_univ (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ = 1 := by
  rw [measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]

/-- For probability measures and `α ≥ 1`, `1 + (α - 1) Q(X) = α P(X)`: the two sides of
`mul_le_hellingerIntegral_add_mul` agree when the Hellinger integral is `1`. -/
private lemma one_add_ofReal_mul_measure_univ (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) :
    1 + ENNReal.ofReal (α - 1) * Q univ = ENNReal.ofReal α * P univ := by
  rw [measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hα), add_sub_cancel]

/-- For `0 ≤ α ≤ 1`, the Hellinger integral is at most `α P(X) + (1 - α) Q(X)`, by the weighted
inequality of arithmetic and geometric means applied to the densities. -/
theorem hellingerIntegral_le_mul_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    hellingerIntegral α P Q ≤ ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
  calc hellingerIntegral α P Q
      ≤ ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x +
          ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        exact lintegral_mono (rnDeriv_rpow_mul_rpow_le_ofReal_mul_add hα0 hα1 P Q)
    _ = ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
        rw [lintegral_add_const_mul_rnDeriv_add_self P Q ((P.measurable_rnDeriv _).const_mul _),
          lintegral_const_mul_rnDeriv_self_add]

/-- For `0 ≤ α ≤ 1`, the Hellinger integral of finite measures is finite. -/
theorem hellingerIntegral_lt_top {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q < ∞ :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_lt <| ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)⟩

/-- For `0 ≤ α ≤ 1`, the Hellinger integral of probability measures is at most `1`. -/
theorem hellingerIntegral_le_one {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q ≤ 1 :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_eq
    (ofReal_mul_measure_univ_add_ofReal_mul_measure_univ P Q hα0 hα1)

/-- For `α ≥ 1`, `α P(X) ≤ hellingerIntegral α P Q + (α - 1) Q(X)`, by the weighted inequality
of arithmetic and geometric means applied to `p^α q^(1-α)` and `q` with weights `1/α` and
`1 - 1/α`. -/
theorem mul_le_hellingerIntegral_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 ≤ α) :
    ENNReal.ofReal α * P univ ≤ hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ :=
  calc ENNReal.ofReal α * P univ
      = ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x ∂(P + Q) :=
        (lintegral_const_mul_rnDeriv_self_add P Q _).symm
    _ ≤ ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) +
          ENNReal.ofReal (α - 1) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        exact lintegral_mono fun x ↦ ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add hα _ _
    _ = hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ := by
        rw [lintegral_add_const_mul_rnDeriv_add_self P Q
          (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), hellingerIntegral_def]

/-- For `α ≥ 1`, the Hellinger integral of probability measures is at least `1`. -/
theorem one_le_hellingerIntegral {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) : 1 ≤ hellingerIntegral α P Q := by
  have h := mul_le_hellingerIntegral_add_mul (P := P) (Q := Q) hα
  rw [← one_add_ofReal_mul_measure_univ P Q hα] at h
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q univ))).mp h

/-- For `α ≤ 0`, the Hellinger integral of probability measures is at least `1`. -/
theorem one_le_hellingerIntegral_of_nonpos {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : α ≤ 0) : 1 ≤ hellingerIntegral α P Q := by
  rw [← hellingerIntegral_one_sub α Q P]
  exact one_le_hellingerIntegral (by linarith)

/-- For `0 < α < 1`, the Hellinger integral of σ-finite measures vanishes exactly when they are
mutually singular. -/
theorem hellingerIntegral_eq_zero_iff {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : hellingerIntegral α P Q = 0 ↔ P ⟂ₘ Q := by
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), hellingerIntegral_def,
    lintegral_eq_zero_iff (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), Filter.EventuallyEq]
  refine Filter.eventually_congr ?_
  filter_upwards [P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hp hq
  simp [ENNReal.rpow_eq_zero_iff, hα0, sub_pos.mpr hα1, hp.ne, hq.ne]

/-- The Hellinger integral of σ-finite measures that are not mutually singular is nonzero, for every
real order. -/
theorem hellingerIntegral_ne_zero_of_not_mutuallySingular {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] (hPQ : ¬P ⟂ₘ Q) (α : ℝ) : hellingerIntegral α P Q ≠ 0 := by
  refine fun h ↦ hPQ ?_
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [← hellingerIntegral_one_sub α Q P,
      hellingerIntegral_eq_zero_iff_of_one_le (by linarith)] at h
    exact h ▸ .zero_right
  rcases lt_or_ge α 1 with hα1 | hα1
  · exact (hellingerIntegral_eq_zero_iff hα0 hα1).mp h
  · exact (hellingerIntegral_eq_zero_iff_of_one_le hα1).mp h ▸ .zero_left

/-- For σ-finite measures `P` and `Q` that are not mutually singular, the logarithm of the
Hellinger integral is a convex function of the order, on the set of all real orders at which the
integral is finite. For finite measures this set contains `[0, 1]`. -/
theorem convexOn_log_toReal_hellingerIntegral {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : ¬P ⟂ₘ Q) :
    ConvexOn ℝ {α : ℝ | hellingerIntegral α P Q ≠ ∞}
      fun α ↦ Real.log (hellingerIntegral α P Q).toReal := by
  have hmem {a b s t : ℝ} (ha : hellingerIntegral a P Q ≠ ∞) (hb : hellingerIntegral b P Q ≠ ∞)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
      hellingerIntegral a P Q ^ s * hellingerIntegral b P Q ^ t ≠ ∞ ∧
        hellingerIntegral (s * a + t * b) P Q ≤
          hellingerIntegral a P Q ^ s * hellingerIntegral b P Q ^ t := by
    refine ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs ha)
      (ENNReal.rpow_ne_top_of_nonneg ht hb), ?_⟩
    have hae {c : ℝ} (hc : hellingerIntegral c P Q ≠ ∞) :
        ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ^ c * Q.rnDeriv (P + Q) x ^ (1 - c) ≠ ∞ := by
      rw [hellingerIntegral_def] at hc
      exact (ae_lt_top (measurable_rnDeriv_rpow_mul_rpow c P Q _) hc).mono fun _ hx ↦ hx.ne
    obtain rfl : s = 1 - t := eq_sub_of_add_eq hst
    exact hellingerIntegral_le_rpow_mul_rpow_of_ae_ne_top (hae ha) (hae hb) ht (sub_nonneg.mp hs)
  have hconv : Convex ℝ {α : ℝ | hellingerIntegral α P Q ≠ ∞} :=
    fun a ha b hb s t hs ht hst ↦
      ne_top_of_le_ne_top (hmem ha hb hs ht hst).1 (hmem ha hb hs ht hst).2
  have hpos {c : ℝ} (hc : hellingerIntegral c P Q ≠ ∞) : 0 < (hellingerIntegral c P Q).toReal :=
    ENNReal.toReal_pos (hellingerIntegral_ne_zero_of_not_mutuallySingular hPQ c) hc
  refine ⟨hconv, fun a ha b hb s t hs ht hst ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := hmem ha hb hs ht hst
  calc Real.log (hellingerIntegral (s * a + t * b) P Q).toReal
      ≤ Real.log (hellingerIntegral a P Q ^ s * hellingerIntegral b P Q ^ t).toReal :=
        Real.log_le_log (hpos (hconv ha hb hs ht hst)) (ENNReal.toReal_mono hfin hle)
    _ = s * Real.log (hellingerIntegral a P Q).toReal +
          t * Real.log (hellingerIntegral b P Q).toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
          Real.log_mul (Real.rpow_pos_of_pos (hpos ha) s).ne'
            (Real.rpow_pos_of_pos (hpos hb) t).ne',
          Real.log_rpow (hpos ha), Real.log_rpow (hpos hb)]

/-- For a finite measure `Q`, a measurable set `A` with `Q(A) ≠ 0` and `α > 0`, the Hellinger
integral of the conditional measure `Q[|A]` against `Q` is `Q(A)^(1-α)`: the density of
`Q[|A]` with respect to `Q` is `Q(A)⁻¹` on `A` and `0` off `A`. -/
theorem hellingerIntegral_cond {Q : Measure X} [IsFiniteMeasure Q] {A : Set X}
    (hA : MeasurableSet A) (hQA : Q A ≠ 0) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α Q[|A] Q = Q A ^ (1 - α) := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_rpow
    (.inr ProbabilityTheory.cond_absolutelyContinuous)]
  calc ∫⁻ x, Q[|A].rnDeriv Q x ^ α ∂Q = ∫⁻ x, A.indicator (fun _ ↦ (Q A ^ α)⁻¹) x ∂Q := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (Q.restrict A) Q
          (ENNReal.inv_ne_top.mpr hQA), Measure.rnDeriv_restrict_self Q hA] with x hx hxA
        rw [ProbabilityTheory.cond, hx, Pi.smul_apply, hxA, smul_eq_mul]
        by_cases hx : x ∈ A
        · simp [hx, ENNReal.inv_rpow]
        · simp [hx, ENNReal.zero_rpow_of_pos hα]
    _ = Q A ^ (1 - α) := by
        rw [lintegral_indicator_const hA, ENNReal.rpow_sub _ _ hQA (measure_ne_top Q A),
          ENNReal.rpow_one, div_eq_mul_inv, mul_comm]

/-- For probability measures and an order `α` (`0 < α`, `α ≠ 1`), the Hellinger integral is `1`
exactly when the measures are equal. -/
theorem hellingerIntegral_eq_one_iff {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    hellingerIntegral α P Q = 1 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  -- It suffices that the densities `p`, `q` with respect to `P + Q` agree almost everywhere.
  -- The pointwise inequality behind `hellingerIntegral_le_one` (for `α < 1`) or
  -- `one_le_hellingerIntegral` (for `α > 1`) integrates to an equality, so it is an equality
  -- almost everywhere, and its equality case is `p = q`.
  refine (Measure.withDensity_rnDeriv_eq P _ hP).symm.trans
    ((withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq Q _ hQ))
  have hf := (hellingerIntegral_def α P Q).symm.trans h
  rcases hα1.lt_or_gt with hα1 | hα1
  · have hae := ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all _ (rnDeriv_rpow_mul_rpow_le_ofReal_mul_add hα0.le hα1.le P Q))
      (by rw [hf]; exact ENNReal.one_ne_top)
      (((P.measurable_rnDeriv _).const_mul _).add
        ((Q.measurable_rnDeriv _).const_mul _)).aemeasurable <| by
        rw [hf, lintegral_add_const_mul_rnDeriv_add_self P Q ((P.measurable_rnDeriv _).const_mul _),
          lintegral_const_mul_rnDeriv_self_add,
          ofReal_mul_measure_univ_add_ofReal_mul_measure_univ P Q hα0.le hα1.le]
    filter_upwards [hae, P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hx hp hq
    exact (rnDeriv_rpow_mul_rpow_eq_ofReal_mul_add_iff hα0 hα1 hp.ne hq.ne).mp hx
  · have hae := ae_eq_of_ae_le_of_lintegral_le
      (ae_of_all _ fun x ↦ ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add hα1.le
        (P.rnDeriv (P + Q) x) (Q.rnDeriv (P + Q) x))
      (by rw [lintegral_const_mul_rnDeriv_self_add]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P univ))
      ((measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).add
        ((Q.measurable_rnDeriv _).const_mul _)).aemeasurable <| by
        rw [lintegral_const_mul_rnDeriv_self_add, lintegral_add_const_mul_rnDeriv_add_self P Q
          (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), hf,
          one_add_ofReal_mul_measure_univ P Q hα1.le]
    filter_upwards [hae, P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hx hp hq
    exact (ENNReal.ofReal_mul_eq_rpow_mul_rpow_one_sub_add_iff hα1 hp.ne hq.ne).mp hx

/-- A countable union of sets on each of which `P` is σ-finite still carries a σ-finite
restriction of `P`. -/
private lemma sigmaFinite_restrict_iUnion {P : Measure X} {E : ℕ → Set X}
    (hE : ∀ k, SigmaFinite (P.restrict (E k))) :
    SigmaFinite (P.restrict (⋃ k, E k)) := by
  let F : ℕ × ℕ → Set X := fun p ↦
    toMeasurable P (spanningSets (P.restrict (E p.fst)) p.snd ∩ E p.fst)
  let U : Set X := ⋃ p, F p
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_toMeasurable _ _
  let S : Set (Set X) := {Uᶜ} ∪ Set.range F
  refine Measure.sigmaFinite_of_countable (S := S)
    ((Set.countable_singleton _).union (Set.countable_range _)) ?_ ?_
  · rintro s (rfl | ⟨⟨k, m⟩, rfl⟩)
    · have hsub : ⋃ j, E j ⊆ U := iUnion_subset fun j x hxj ↦ by
        obtain ⟨m, hxm⟩ := mem_iUnion.mp (iUnion_spanningSets (P.restrict (E j)) ▸ mem_univ x)
        exact mem_iUnion.mpr ⟨(j, m), subset_toMeasurable _ _ ⟨hxm, hxj⟩⟩
      have hdisj : Uᶜ ∩ ⋃ j, E j = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr hsub)
      rw [Measure.restrict_apply hUm.compl, hdisj, measure_empty]
      exact ENNReal.zero_lt_top
    · refine (Measure.restrict_apply_le _ _).trans_lt ?_
      rw [measure_toMeasurable, ← Measure.restrict_apply (measurableSet_spanningSets _ _)]
      exact measure_spanningSets_lt_top (P.restrict (E k)) m
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true, S, mem_union, mem_singleton_iff, mem_range]
    by_cases hx : x ∈ U
    · obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
      exact ⟨_, .inr ⟨p, rfl⟩, hxp⟩
    · exact ⟨_, .inl rfl, hx⟩

/-- Inside a set `S` of finite `Q`-measure, there is a measurable subset `E ⊆ S` on which `P` is
σ-finite and outside which every finite-`P`-measure measurable subset is `Q`-null. -/
private lemma exists_measurableSet_sigmaFinite_restrict_of_ne_top {P Q : Measure X} {S : Set X}
    (hQS : Q S ≠ ∞) :
    ∃ E, MeasurableSet E ∧ E ⊆ S ∧ SigmaFinite (P.restrict E) ∧
      ∀ B, MeasurableSet B → B ⊆ S \ E → P B ≠ ∞ → Q B = 0 := by
  let ℳ : Set (Set X) := {E | MeasurableSet E ∧ E ⊆ S ∧ SigmaFinite (P.restrict E)}
  let c : ℝ≥0∞ := ⨆ E : ℳ, Q E.val
  have hc : c ≠ ∞ := ne_top_of_le_ne_top hQS (iSup_le fun E ↦ measure_mono E.property.right.left)
  have happrox (k : ℕ) : ∃ E : ℳ, c ≤ Q E.val + ((k : ℝ≥0∞) + 1)⁻¹ := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · exact ⟨⟨∅, MeasurableSet.empty, empty_subset _,
        by rw [Measure.restrict_empty]; infer_instance⟩, by simp [hc0]⟩
    · obtain ⟨E, hE⟩ := lt_iSup_iff.mp (ENNReal.sub_lt_self hc hc0
        (b := ((k : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_ne_zero.mpr (by finiteness)))
      exact ⟨E, tsub_le_iff_right.mp hE.le⟩
  choose A hA using happrox
  set E := ⋃ k, (A k).val
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun k ↦ (A k).property.left
  have hEsub : E ⊆ S := iUnion_subset fun k ↦ (A k).property.right.left
  have hEσ : SigmaFinite (P.restrict E) :=
    sigmaFinite_restrict_iUnion fun k ↦ (A k).property.right.right
  have hQE : Q E = c := by
    refine le_antisymm (le_iSup (fun F : ℳ ↦ Q F.val) ⟨E, hEm, hEsub, hEσ⟩) ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    exact (hA k).trans (add_le_add (measure_mono (subset_iUnion (fun j ↦ (A j).val) k))
      ((ENNReal.inv_le_inv.mpr le_self_add).trans hk.le))
  refine ⟨E, hEm, hEsub, hEσ, fun B hBm hBsub hPB ↦ ?_⟩
  have hdisj : Disjoint E B := disjoint_left.mpr fun _ hxE hxB ↦ (hBsub hxB).right hxE
  have : IsFiniteMeasure (P.restrict B) := isFiniteMeasure_restrict.mpr hPB
  have hEBσ : SigmaFinite (P.restrict (E ∪ B)) :=
    Measure.sigmaFinite_of_le (P.restrict E + P.restrict B) (Measure.restrict_union_le E B)
  have hle : Q (E ∪ B) ≤ c := le_iSup (fun F : ℳ ↦ Q F.val)
    ⟨E ∪ B, hEm.union hBm, union_subset hEsub (hBsub.trans sdiff_subset), hEBσ⟩
  rw [measure_union hdisj hBm, hQE] at hle
  exact le_antisymm ((ENNReal.add_le_add_iff_left hc).mp (by simpa using hle)) zero_le

/-- For σ-finite `Q` and an arbitrary measure `P`, there is a measurable set `E` on which `P` is
σ-finite and outside which every measurable set of positive `Q`-measure has infinite `P`-measure. -/
private lemma exists_measurableSet_sigmaFinite_restrict {P Q : Measure X} [SigmaFinite Q] :
    ∃ E, MeasurableSet E ∧ SigmaFinite (P.restrict E) ∧
      ∀ B, MeasurableSet B → B ⊆ Eᶜ → Q B ≠ 0 → P B = ∞ := by
  have hex (n : ℕ) := exists_measurableSet_sigmaFinite_restrict_of_ne_top (P := P)
    (measure_spanningSets_lt_top Q n).ne
  choose E hEm _ hEσ hEnull using hex
  refine ⟨⋃ n, E n, MeasurableSet.iUnion hEm, sigmaFinite_restrict_iUnion hEσ, ?_⟩
  intro B hBm hBsub hQB
  by_contra hPB
  apply hQB
  have hB_eq : B = ⋃ n, B ∩ spanningSets Q n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hB_eq]
  refine measure_iUnion_null fun n ↦ hEnull n (B ∩ spanningSets Q n)
    (hBm.inter (measurableSet_spanningSets Q n)) ?_
    (ne_top_of_le_ne_top hPB (measure_mono inter_subset_left))
  rintro x ⟨hxB, hxS⟩
  exact ⟨hxS, fun hxE ↦ hBsub hxB (mem_iUnion.mpr ⟨n, hxE⟩)⟩

/-- Whenever `Q` is σ-finite, any measure `P` has a Lebesgue decomposition with respect to
`P + Q`. -/
private lemma haveLebesgueDecomposition_add_of_sigmaFinite_right {P Q : Measure X} [SigmaFinite Q] :
    P.HaveLebesgueDecomposition (P + Q) := by
  obtain ⟨E, hEm, hEσ, hEinf⟩ := exists_measurableSet_sigmaFinite_restrict (P := P) (Q := Q)
  have hEPQ : SigmaFinite ((P + Q).restrict E) := by
    rw [Measure.restrict_add]
    infer_instance
  let f : X → ℝ≥0∞ := (P.restrict E).rnDeriv ((P + Q).restrict E)
  have hf_eq : ((P + Q).restrict E).withDensity f = P.restrict E :=
    Measure.withDensity_rnDeriv_eq _ _ ((Measure.absolutelyContinuous_self_add P Q).restrict E)
  let g : X → ℝ≥0∞ := E.indicator f + Eᶜ.indicator 1
  have hgm : Measurable g :=
    ((Measure.measurable_rnDeriv _ _).indicator hEm).add (measurable_const.indicator hEm.compl)
  refine ⟨⟨(0, g), hgm, .zero_left, ?_⟩⟩
  rw [zero_add]
  ext s hs
  rw [withDensity_apply _ hs]
  dsimp only [g, Pi.add_apply]
  rw [lintegral_add_left ((Measure.measurable_rnDeriv _ _).indicator hEm),
    setLIntegral_indicator hEm, setLIntegral_indicator hEm.compl,
    inter_comm E s, ← Measure.restrict_restrict hs,
    ← withDensity_apply _ hs, hf_eq, Measure.restrict_apply hs,
    inter_comm Eᶜ s]
  simp only [Pi.one_apply, setLIntegral_one]
  have hcompl : (P + Q) (s ∩ Eᶜ) = P (s ∩ Eᶜ) := by
    by_cases hQ0 : Q (s ∩ Eᶜ) = 0
    · simp [hQ0]
    · simp [hEinf (s ∩ Eᶜ) (hs.inter hEm.compl) inter_subset_right hQ0]
  rw [hcompl, ← sdiff_eq, measure_inter_add_sdiff s hEm]

/-- If `Q` is σ-finite and `E` is a maximal σ-finite region of `P` with `Q Eᶜ ≠ 0`, then `Q` fails
to have a Lebesgue decomposition with respect to `P + Q`. -/
private lemma not_haveLebesgueDecomposition_add_of_compl_ne_zero {P Q : Measure X} [SigmaFinite Q]
    {E : Set X} (hEm : MeasurableSet E)
    (hEinf : ∀ B, MeasurableSet B → B ⊆ Eᶜ → Q B ≠ 0 → P B = ∞) (hQEc : Q Eᶜ ≠ 0) :
    ¬ Q.HaveLebesgueDecomposition (P + Q) := by
  intro hQdec
  have hQ_eq : (P + Q).withDensity (Q.rnDeriv (P + Q)) = Q :=
    Measure.withDensity_rnDeriv_eq Q (P + Q) (Measure.absolutelyContinuous_add_self P Q)
  obtain ⟨n, hn⟩ : ∃ n, Q (Eᶜ ∩ spanningSets Q n) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQEc (by rw [← inter_univ Eᶜ, ← iUnion_spanningSets Q, inter_iUnion]; exact
      measure_iUnion_null hall)
  set C := Eᶜ ∩ spanningSets Q n
  have hCm : MeasurableSet C := hEm.compl.inter (measurableSet_spanningSets Q n)
  have hCfin : Q C ≠ ∞ := ne_top_of_le_ne_top (measure_spanningSets_lt_top Q n).ne
    (measure_mono inter_subset_right)
  let q := Q.rnDeriv (P + Q)
  have hzero : Q (C ∩ {x | q x = 0}) = 0 := by
    have hm : MeasurableSet (C ∩ {x | q x = 0}) :=
      hCm.inter (measurableSet_eq_fun (Q.measurable_rnDeriv (P + Q)) measurable_const)
    rw [← hQ_eq, withDensity_apply _ hm]
    exact setLIntegral_eq_zero hm fun _ hx ↦ hx.right
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Q (C ∩ {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ q x}) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hn
    have hsub : C ⊆ (C ∩ {x | q x = 0}) ∪ ⋃ m : ℕ, C ∩ {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ q x} := by
      intro x hxC
      rcases eq_or_ne (q x) 0 with hq0 | hq0
      · exact .inl ⟨hxC, hq0⟩
      · obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hq0
        exact .inr (mem_iUnion.mpr ⟨m, hxC, (ENNReal.inv_le_inv.mpr le_self_add).trans hm.le⟩)
    exact measure_mono_null hsub (measure_union_null hzero (measure_iUnion_null hall))
  set D := C ∩ {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ q x}
  have hDm : MeasurableSet D :=
    hCm.inter (measurableSet_le measurable_const (Q.measurable_rnDeriv _))
  have hPtop : P D = ∞ := hEinf D hDm (inter_subset_left.trans inter_subset_left) hm
  have hQtop : Q D = ∞ := by
    rw [← hQ_eq, withDensity_apply _ hDm]
    have hlow : ((m : ℝ≥0∞) + 1)⁻¹ * (P + Q) D ≤ ∫⁻ x in D, q x ∂(P + Q) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono_ae (Q.measurable_rnDeriv _).aemeasurable
        (Filter.Eventually.of_forall fun _ hx ↦ hx.right)
    have hPQtop : (P + Q) D = ∞ := by simp [hPtop]
    rw [hPQtop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by finiteness))] at hlow
    exact top_unique hlow
  exact hCfin (top_unique (hQtop ▸ measure_mono inter_subset_left))

/-- If `P` has a Lebesgue decomposition with respect to `P + Q`, then `hellingerIntegral 1 P Q`
equals `P univ`. -/
private lemma hellingerIntegral_one_of_haveLebesgueDecomposition {P Q : Measure X}
    [P.HaveLebesgueDecomposition (P + Q)] : hellingerIntegral 1 P Q = P univ := by
  simp only [hellingerIntegral_def, ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
  exact Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)

/-- Whenever `hellingerIntegral α P Q` is neither `0` nor `∞`, `P` has a Lebesgue decomposition
with respect to `P + Q`. -/
private lemma haveLebesgueDecomposition_left_of_hellingerIntegral_ne_zero_ne_top {P Q : Measure X}
    {α : ℝ} (h0 : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    P.HaveLebesgueDecomposition (P + Q) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · by_contra hP
    apply h0
    have hH : hellingerIntegral α P Q = ∫⁻ x, ∞ * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) := by
      rw [hellingerIntegral_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hP]
      simp [ENNReal.zero_rpow_of_neg hneg]
    rw [hH] at htop ⊢
    have hm : Measurable fun x ↦ ∞ * Q.rnDeriv (P + Q) x ^ (1 - α) :=
      measurable_const.mul ((Q.measurable_rnDeriv _).pow_const _)
    refine (lintegral_eq_zero_iff hm).mpr ?_
    filter_upwards [ae_lt_top hm htop] with x hx
    by_cases hq : Q.rnDeriv (P + Q) x ^ (1 - α) = 0
    · simp [hq]
    · exfalso
      rw [ENNReal.top_mul hq] at hx
      exact hx.ne rfl
  · have hQ : Q.HaveLebesgueDecomposition (P + Q) := by
      by_contra h
      apply h0
      rw [hellingerIntegral_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition h]
      simp
    have hQeq : hellingerIntegral 0 P Q = Q univ := by
      rw [← sub_self 1, hellingerIntegral_one_sub]
      have : Q.HaveLebesgueDecomposition (Q + P) := by rwa [add_comm]
      exact hellingerIntegral_one_of_haveLebesgueDecomposition
    have : IsFiniteMeasure Q := ⟨hQeq ▸ htop.lt_top⟩
    exact haveLebesgueDecomposition_add_of_sigmaFinite_right
  · by_contra hP
    apply h0
    rw [hellingerIntegral_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hP]
    simp [ENNReal.zero_rpow_of_pos hpos]

/-- Whenever `hellingerIntegral α P Q` is neither `0` nor `∞`, both `P` and `Q` have a Lebesgue
decomposition with respect to `P + Q`. -/
theorem haveLebesgueDecomposition_of_hellingerIntegral_ne_zero_ne_top {P Q : Measure X} {α : ℝ}
    (h0 : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    P.HaveLebesgueDecomposition (P + Q) ∧ Q.HaveLebesgueDecomposition (P + Q) := by
  refine ⟨haveLebesgueDecomposition_left_of_hellingerIntegral_ne_zero_ne_top h0 htop, ?_⟩
  rw [← sub_sub_cancel 1 α, hellingerIntegral_one_sub] at h0 htop
  have hQ := haveLebesgueDecomposition_left_of_hellingerIntegral_ne_zero_ne_top h0 htop
  rwa [add_comm Q P] at hQ

/-- Pointwise factorization of `p` through `p ^ α * q ^ (1 - α)` and `q` for `1 ≤ α`, when
`q < ∞` and the Hellinger integrand is finite. -/
private lemma eq_rpow_mul_rpow_of_mul_lt_top {α : ℝ} (hα : 1 ≤ α) {p q : ℝ≥0∞}
    (hq : q < ∞) (hH : p ^ α * q ^ (1 - α) < ∞) :
    p = (p ^ α * q ^ (1 - α)) ^ (1 / α) * q ^ ((α - 1) / α) := by
  rcases hα.eq_or_lt with rfl | hα
  · simp
  have hα0 : 0 < α := zero_lt_one.trans hα
  by_cases hq0 : q = 0
  · have hp0 : p = 0 := by
      by_contra hp
      have hpα : p ^ α ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hp, hα0.not_gt]
      rw [hq0, ENNReal.zero_rpow_of_neg (sub_neg.mpr hα), ENNReal.mul_top hpα] at hH
      exact hH.ne rfl
    rw [hp0, hq0, ENNReal.zero_rpow_of_pos (div_pos (sub_pos.mpr hα) hα0), mul_zero]
  · rw [one_div, show (α - 1) / α = 1 - α⁻¹ by field_simp [hα0.ne'],
      ENNReal.rpow_mul_rpow_one_sub_rpow_inv_mul_rpow _ hq0 hq.ne hα0.ne']

/-- Hölder's inequality for a finite nonzero Hellinger integral, without any σ-finiteness or
absolute continuity hypothesis: for `1 ≤ α` and any set `A`,
`P A ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α)`. -/
theorem measure_le_hellingerIntegral_rpow_mul_rpow_of_ne_zero_ne_top {P Q : Measure X} {α : ℝ}
    (hα : 1 ≤ α) (h0 : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞)
    (A : Set X) :
    P A ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) := by
  obtain ⟨hP, hQ⟩ := haveLebesgueDecomposition_of_hellingerIntegral_ne_zero_ne_top h0 htop
  rcases hα.eq_or_lt with rfl | hα
  · simpa [hellingerIntegral_one_of_haveLebesgueDecomposition] using measure_mono (subset_univ A)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  by_cases hQA : Q A = ∞
  · rw [hQA, ENNReal.top_rpow_of_pos (div_pos hα1 hα0),
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne']
    exact le_top
  set B := toMeasurable Q A
  have hB : MeasurableSet B := measurableSet_toMeasurable Q A
  have hq_int : ∫⁻ x in B, Q.rnDeriv (P + Q) x ∂(P + Q) = Q A :=
    (Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_add_self P Q) hB).trans
      (measure_toMeasurable A)
  have hfg : ∀ᵐ x ∂((P + Q).restrict B), P.rnDeriv (P + Q) x =
      (P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α)) ^ (1 / α) *
        Q.rnDeriv (P + Q) x ^ ((α - 1) / α) := by
    filter_upwards [ae_lt_top (Q.measurable_rnDeriv _) (hq_int.symm ▸ hQA),
      ae_restrict_of_ae (ae_lt_top (measurable_rnDeriv_rpow_mul_rpow α P Q _) htop)]
      with x hqx hHx
    exact eq_rpow_mul_rpow_of_mul_lt_top hα.le hqx hHx
  calc P A
      ≤ P B := measure_mono (subset_toMeasurable Q A)
    _ = ∫⁻ x in B, P.rnDeriv (P + Q) x ∂(P + Q) :=
        (Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_self_add P Q) hB).symm
    _ = ∫⁻ x in B, (P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α)) ^ (1 / α) *
          Q.rnDeriv (P + Q) x ^ ((α - 1) / α) ∂(P + Q) := lintegral_congr_ae hfg
    _ ≤ (∫⁻ x in B, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q)) ^ (1 / α) *
          (∫⁻ x in B, Q.rnDeriv (P + Q) x ∂(P + Q)) ^ ((α - 1) / α) :=
        ENNReal.lintegral_mul_norm_pow_le
          (measurable_rnDeriv_rpow_mul_rpow α P Q _).aemeasurable
          (Q.measurable_rnDeriv _).aemeasurable
          (one_div_nonneg.mpr hα0.le) (div_nonneg hα1.le hα0.le)
          (by field_simp [hα0.ne']; ring)
    _ ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) := by
        rw [hq_int]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral B _) (one_div_nonneg.mpr hα0.le))
          zero_le

/-- If `P` has a Lebesgue decomposition with respect to `P + Q` while `Q` does not, then
`hellingerIntegral α P Q = ∞` for every `1 ≤ α`. -/
private lemma hellingerIntegral_eq_top_of_not_haveLebesgueDecomposition_right {P Q : Measure X}
    [P.HaveLebesgueDecomposition (P + Q)] (hQ : ¬ Q.HaveLebesgueDecomposition (P + Q))
    {α : ℝ} (hα : 1 ≤ α) : hellingerIntegral α P Q = ∞ := by
  have hP0 : P univ ≠ 0 := by
    intro h0
    apply hQ
    rw [Measure.measure_univ_eq_zero.mp h0, zero_add]
    exact ⟨⟨(0, 1), measurable_const, .zero_left, by simp⟩⟩
  rcases hα.eq_or_lt with rfl | hα
  · rw [hellingerIntegral_one_of_haveLebesgueDecomposition]
    by_contra hfin
    have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.mpr hfin⟩
    have hQ' : Q.HaveLebesgueDecomposition (Q + P) :=
      haveLebesgueDecomposition_add_of_sigmaFinite_right
    rw [add_comm] at hQ'
    exact hQ hQ'
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [hellingerIntegral_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hQ]
  have hpos : (P + Q) {x | P.rnDeriv (P + Q) x ≠ 0} ≠ 0 := by
    intro hnull
    apply hP0
    rw [← Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)]
    exact (lintegral_eq_zero_iff (P.measurable_rnDeriv _)).mpr hnull
  have hge : ∞ * (P + Q) {x | P.rnDeriv (P + Q) x ≠ 0} ≤
      ∫⁻ x, P.rnDeriv (P + Q) x ^ α * (0 : ℝ≥0∞) ^ (1 - α) ∂(P + Q) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x hx ↦ ?_)).trans
      (setLIntegral_le_lintegral _ _)
    have hpα : P.rnDeriv (P + Q) x ^ α ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, mem_ofPred_eq.mp hx, hα0.not_gt]
    rw [ENNReal.zero_rpow_of_neg (sub_neg.mpr hα), ENNReal.mul_top hpα]
  rw [ENNReal.top_mul hpos] at hge
  exact top_unique hge

/-- Hölder's inequality gives `P(A) ≤ H_α(P, Q)^(1/α) · Q(A)^((α - 1)/α)` for every set `A`,
whenever `Q` is σ-finite, `1 ≤ α`, and `P ≪ Q`. -/
theorem measure_le_hellingerIntegral_rpow_mul_rpow {P Q : Measure X} [SigmaFinite Q]
    {α : ℝ} (hα : 1 ≤ α) (hPQ : P ≪ Q) (A : Set X) :
    P A ≤ hellingerIntegral α P Q ^ (1 / α) * Q A ^ ((α - 1) / α) := by
  have hPdec : P.HaveLebesgueDecomposition (P + Q) :=
    haveLebesgueDecomposition_add_of_sigmaFinite_right
  rcases hα.eq_or_lt with rfl | hα
  · simpa [hellingerIntegral_one_of_haveLebesgueDecomposition] using measure_mono (subset_univ A)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  by_cases htop : hellingerIntegral α P Q = ∞
  · by_cases hQA : Q A = 0
    · simp [hPQ hQA]
    · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hα0),
        ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hQA)
          (div_nonneg hα1.le hα0.le)).ne']
      exact le_top
  by_cases h0 : hellingerIntegral α P Q = 0
  · obtain ⟨E, hEm, hEσ, hEinf⟩ := exists_measurableSet_sigmaFinite_restrict (P := P) (Q := Q)
    have hQEc : Q Eᶜ = 0 := by
      by_contra hQne
      have hQndec := not_haveLebesgueDecomposition_add_of_compl_ne_zero hEm hEinf hQne
      exact htop (hellingerIntegral_eq_top_of_not_haveLebesgueDecomposition_right hQndec hα.le)
    have hPσ : SigmaFinite P := by
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hPQ hQEc))]
      exact hEσ
    have hP0 : P = 0 := (hellingerIntegral_eq_zero_iff_of_one_le hα.le).mp h0
    simp [hP0]
  exact measure_le_hellingerIntegral_rpow_mul_rpow_of_ne_zero_ne_top hα.le h0 htop A

end TauCeti
