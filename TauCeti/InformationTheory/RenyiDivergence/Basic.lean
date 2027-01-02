/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Rényi divergence

The Rényi divergence `renyiDiv α P Q` of order `α` is defined through the normalizations
`P' = (P univ)⁻¹ • P` and `Q' = (Q univ)⁻¹ • Q` of two measures, which are `P` and `Q` themselves
for probability measures. For finite measures it is a function of `P'` and `Q'`.

* At the orders `α ≠ 0, 1`, the *simple orders*, it is `ENNReal.ofReal (log H / (α - 1))`, where `H`
  is the Hellinger integral `hellingerIntegral α P' Q'`, and `∞` if `H` is `0` or `∞`.
* At order `1` it is the Kullback–Leibler divergence `klDiv P' Q'`.
* At order `0` it is `-log Q' {x | 0 < P.rnDeriv Q x}`: the set is the support of the density of the
  original measures, and its mass is taken for the normalized measure `Q'`. For an infinite `P`,
  whose normalization is `0`, this set is not determined by `P'`.

The formula with the Hellinger integral does not give the orders `0` and `1`: it divides by `0` at
`α = 1`, and at `α = 0` it is `0` for every pair of probability measures. The definition at these
two orders is by continuity: for finite measures with `P ≠ 0`, the divergences of order `0` and `1`
are the limits of those of order `α` as `α` decreases to `0`
(`MeasureTheory.Measure.tendsto_renyiDiv_nhdsGT_zero`) and increases to `1`
(`MeasureTheory.Measure.tendsto_renyiDiv_nhdsLT_one`). With these values, monotonicity in the order,
data processing and additivity over finite products hold for all orders `α ≥ 0`, and at order `1`
they are statements about the Kullback–Leibler divergence.

For probability measures, the divergence of order `1/2` is `-2 log A`, with `A` the Hellinger
affinity, and that of order `2` is `log (1 + χ²)`, with `χ²` the chi-squared divergence; here `log`
is the extended logarithm, so that both formulas also hold where the divergence is `∞`. It is the
divergence behind Rényi differential privacy.

Because of the normalization, `renyiDiv 1 P Q` can differ from `klDiv P Q` for measures which are
not probability measures: `renyiDiv α (2 • P) P` is `0` at every order for a probability measure
`P`, while `klDiv (2 • P) P = 2 log 2 - 1`.

Negative orders are not used. For them the truncation by `ENNReal.ofReal` makes the divergence
`0` or `∞`.

## Main results

* `MeasureTheory.Measure.renyiDiv_zero`, `MeasureTheory.Measure.renyiDiv_one`: the values at the
  orders `0` and `1`.
* `renyiDiv_smul_smul`: the divergence of `c • P` from `d • Q` is that of `P` from `Q`, for
  arbitrary measures and `c, d ∈ (0, ∞)`.
* `renyiDiv_eq_top_iff_hellingerIntegral_inv_measure_univ_smul`: at a simple order, the divergence
  is `∞` exactly when the Hellinger integral of the normalized measures is `0` or `∞`.
* `renyiDiv_eq_top_iff`, `renyiDiv_eq_ofReal_log_sub_div`: for finite measures and a simple order,
  the divergence is `∞` exactly when the Hellinger integral `H` of `P` and `Q` is `0` or `∞`, and is
  otherwise `ENNReal.ofReal ((log H - α log P(X) - (1 - α) log Q(X)) / (α - 1))`; for probability
  measures the latter is `renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top`.
* `log_toReal_hellingerIntegral_div_nonneg`: for probability measures and `α ≥ 0` the real
  number `log H.toReal / (α - 1)` is never negative, so the definition loses nothing to truncation.
  Here and below `H.toReal` sends `H = ∞` to `0`.
* `toReal_renyiDiv`: for probability measures and a simple order `α > 0`, the identity
  `(renyiDiv α P Q).toReal = log H.toReal / (α - 1)`, and `hellingerIntegral_eq_ofReal_exp`
  recovers the Hellinger integral from a finite divergence.
* `ofReal_hellingerIntegral_sub_one_div_le_renyiDiv`: for probability measures and `α ≤ 1` the
  divergence is at least `(H.toReal - 1) / (α - 1)`, where the quotient counts as `0` if it is
  negative.
* `renyiDiv_eq_toENNReal_inv_mul_log`: for probability measures and a simple order `α > 0`, the
  divergence is `(α - 1)⁻¹ * log H` with the extended logarithm, also where `H = 0` or `H = ∞`.
* `one_sub_mul_toReal_renyiDiv`: for probability measures and `α > 0`, the same identity without a
  quotient, `(1 - α) * (renyiDiv α P Q).toReal = -log H.toReal`, valid at `α = 1` too.
* `renyiDiv_le_iff_of_one_lt`, `renyiDiv_le_iff_of_lt_one`: for probability measures and a finite
  bound `c`, the inequality `D_α(P ‖ Q) ≤ c` is equivalent to an upper bound on the Hellinger
  integral by `exp ((α - 1) c)` for `α > 1`, and to a lower bound by it for `α < 1`, `α ≠ 0`, if the
  integral is finite.
* `ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub`: the skew symmetry
  `(1 - α) D_α(P ‖ Q) = α D_{1-α}(Q ‖ P)` for `0 < α < 1`.
* `renyiDiv_eq_top_of_not_absolutelyContinuous`: for a finite `P` and `α ≥ 1` the divergence is `∞`
  unless `P ≪ Q`.
* `renyiDiv_eq_top_iff_mutuallySingular`: for `0 ≤ α < 1` the divergence of finite measures is
  `∞` exactly when they are mutually singular.
* `renyiDiv_eq_zero_iff`: for probability measures and an order `α > 0`, the divergence vanishes
  exactly when `P = Q`. `renyiDiv_zero_eq_zero_iff`: at order `0`, for a finite `Q ≠ 0` and `P` with
  a Lebesgue decomposition with respect to `Q`, it vanishes exactly when `Q ≪ P`.
* `MeasureTheory.Measure.renyiDiv_zero_congr_left`: at order `0` the divergence depends on the
  first measure only through its null sets, among measures with a Lebesgue decomposition with
  respect to the second.
* `MeasureTheory.Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top`: at order `0` the divergence
  `renyiDiv 0 P Q` is `∞` if the second measure `Q` is infinite.
* `isFiniteMeasure_and_neZero_of_renyiDiv_ne_top`: at a simple order, a finite divergence forces
  both measures to be finite and nonzero.
* `MeasureTheory.Measure.forall_renyiDiv_eq_top_or_exists_isProbabilityMeasure`: for a finite
  `P ≠ 0`, either the divergence is `∞` at every order or it is that of two probability measures.
* `renyiDiv_eq_add_of_hellingerIntegral_eq_mul`: at an order `α ≠ 0, 1`, if the Hellinger integral
  of a pair of probability measures is the product of those of two pairs of probability measures,
  its divergence is the sum of theirs.
* `isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity`: if the divergence of order
  `α ≠ 1` of a σ-finite `P` from `Q` is finite, `(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` is a
  probability measure.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, p. 4; Theorem 4 and
  Theorem 5, p. 6; Proposition 2, p. 11; Theorem 8, p. 8; Theorem 24, p. 15.

## Provenance

The definition for all orders and all finite measures, through the normalized measures, follows
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file `Statlib/Divergence/Renyi/Basic.lean` by Rémy
Degenne and Lorenzo Luccioli, declarations `renyiDiv`, `renyiDiv_smul_left`, `renyiDiv_smul_right`
and `renyiDiv_zero_measure_right`; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds). There the simple orders are defined from
Hellinger divergences, here from the Hellinger integral, and the proofs are different.
-/

public section

open InformationTheory MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Rényi divergence of order `α` from `P` to `Q`. It is defined from the normalizations
`P' = (P univ)⁻¹ • P` and `Q' = (Q univ)⁻¹ • Q`, which are `P` and `Q` for probability measures:

* at `α = 0` it is `-log Q' {x | 0 < P.rnDeriv Q x}`;
* at `α = 1` it is the Kullback–Leibler divergence `klDiv P' Q'`;
* at the other orders it is infinite when `hellingerIntegral α P' Q'` is zero or infinite, and
  otherwise is `ENNReal.ofReal` of the real logarithm of that integral divided by `α - 1`.

For probability measures and `α ≥ 0` this is the divergence of van Erven and Harremoës
(Definition 2 for the orders `α ≠ 0, 1`, Theorems 4 and 5 for the orders `0` and `1`). For `α < 0`
the truncation by `ENNReal.ofReal` makes the divergence `0` or `∞`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  if α = 0 then (-ENNReal.log (((Q univ)⁻¹ • Q) {x | 0 < P.rnDeriv Q x})).toENNReal
  else if α = 1 then klDiv ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)
  else if hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = 0 ∨
      hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = ∞ then ∞
  else ENNReal.ofReal
    (Real.log (hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)).toReal / (α - 1))

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Rényi divergence of order `0` for arbitrary measures, by definition. For a probability
measure `Q` see `renyiDiv_zero`. -/
theorem renyiDiv_zero_def (P Q : Measure X) :
    renyiDiv 0 P Q = (-ENNReal.log (((Q univ)⁻¹ • Q) {x | 0 < P.rnDeriv Q x})).toENNReal := by
  rw [renyiDiv, ite_eq_left rfl]

/-- At the order `0`, the Rényi divergence depends on the first measure only through its null sets,
among measures with a Lebesgue decomposition with respect to the second: mutually absolutely
continuous such first measures have the same divergence. -/
theorem renyiDiv_zero_congr_left {P P₂ : Measure X} (Q : Measure X) [P.HaveLebesgueDecomposition Q]
    [P₂.HaveLebesgueDecomposition Q] (h : P ≪ P₂) (h₂ : P₂ ≪ P) :
    renyiDiv 0 P Q = renyiDiv 0 P₂ Q := by
  have hae : {x | 0 < P.rnDeriv Q x} =ᵐ[(Q univ)⁻¹ • Q] {x | 0 < P₂.rnDeriv Q x} := by
    refine Measure.smul_absolutelyContinuous.ae_le (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [Measure.ae_rnDeriv_eq_zero_imp (κ := Q) h,
      Measure.ae_rnDeriv_eq_zero_imp (κ := Q) h₂] with x hx hx₂
    simp only [pos_iff_ne_zero]
    exact not_congr ⟨hx₂, hx⟩
  rw [renyiDiv_zero_def, renyiDiv_zero_def, measure_congr hae]

/-- At the order `0`, the Rényi divergence `renyiDiv 0 P Q` is `∞` if the second measure `Q` is
infinite, since the normalization of such a measure is `0`. -/
theorem renyiDiv_zero_eq_top_of_measure_univ_eq_top (P : Measure X) {Q : Measure X}
    (hQ : Q univ = ∞) : renyiDiv 0 P Q = ∞ := by
  simp [renyiDiv_zero_def, hQ]

/-- At the order `0`, mutually absolutely continuous s-finite first measures have the same Rényi
divergence from any second measure. -/
theorem renyiDiv_zero_congr_left_of_sFinite {P P₂ : Measure X} [SFinite P] [SFinite P₂]
    (Q : Measure X) (h : P ≪ P₂) (h₂ : P₂ ≪ P) : renyiDiv 0 P Q = renyiDiv 0 P₂ Q := by
  by_cases hQ : Q univ = ∞
  · rw [renyiDiv_zero_eq_top_of_measure_univ_eq_top P hQ,
      renyiDiv_zero_eq_top_of_measure_univ_eq_top P₂ hQ]
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQ⟩
  exact renyiDiv_zero_congr_left Q h h₂

/-- The Rényi divergence of order `1` for arbitrary measures is the Kullback–Leibler divergence of
the normalized measures, by definition. For probability measures see `renyiDiv_one`. -/
theorem renyiDiv_one_def (P Q : Measure X) :
    renyiDiv 1 P Q = klDiv ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) := by
  rw [renyiDiv, ite_eq_right one_ne_zero, ite_eq_left rfl]

/-- The Rényi divergence of order `0` from a measure `P` to a probability measure `Q` is
`-log Q {x | 0 < P.rnDeriv Q x}` (van Erven and Harremoës, Theorem 4). The formula also holds for
`Q = 0`, where both sides are `∞`. -/
theorem renyiDiv_zero (P Q : Measure X) [IsZeroOrProbabilityMeasure Q] :
    renyiDiv 0 P Q = (-ENNReal.log (Q {x | 0 < P.rnDeriv Q x})).toENNReal := by
  rw [renyiDiv_zero_def, inv_measure_univ_smul_eq_self]

/-- The Rényi divergence of order `1` of probability measures is their Kullback–Leibler
divergence. The formula also holds if `P` or `Q` is `0`. -/
@[simp]
theorem renyiDiv_one (P Q : Measure X) [IsZeroOrProbabilityMeasure P]
    [IsZeroOrProbabilityMeasure Q] :
    renyiDiv 1 P Q = klDiv P Q := by
  rw [renyiDiv_one_def, inv_measure_univ_smul_eq_self, inv_measure_univ_smul_eq_self]

/-- The Rényi divergence of order `1` of the zero measure from `Q` is the total mass of the
normalization of `Q`: it is `0` if `Q` is zero or infinite, and `1` otherwise. -/
@[simp]
theorem renyiDiv_one_zero_measure_left (Q : Measure X) :
    renyiDiv 1 0 Q = ((Q univ)⁻¹ • Q) univ := by
  rw [renyiDiv_one_def, smul_zero, klDiv_zero_left]

end MeasureTheory.Measure

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

section Values

/-- The Rényi divergence of an order `α ≠ 0, 1` for arbitrary measures, by definition. For finite
measures see `renyiDiv_eq_top_iff` and `renyiDiv_eq_ofReal_log_sub_div`. -/
theorem renyiDiv_def_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (P Q : Measure X) :
    renyiDiv α P Q =
      if hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = 0 ∨
          hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = ∞ then ∞
      else ENNReal.ofReal
        (Real.log (hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)).toReal / (α - 1)) := by
  rw [renyiDiv, ite_eq_right hα₀, ite_eq_right hα₁]

end Values

section Scaling

/-- **Scaling.** The Rényi divergence of any order does not change when the two measures are
multiplied by constants in `(0, ∞)`. The measures are arbitrary. -/
theorem renyiDiv_smul_smul (α : ℝ) (P Q : Measure X) {c d : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (hd₀ : d ≠ 0) (hd : d ≠ ∞) : renyiDiv α (c • P) (d • Q) = renyiDiv α P Q := by
  have hP := P.inv_measure_univ_smul_smul hc₀ hc
  have hQ := Q.inv_measure_univ_smul_smul hd₀ hd
  rcases eq_or_ne α 0 with rfl | hα₀
  · -- At order `0`, the densities `d(c • P)/d(d • Q)` and `dP/dQ` have the same zeros.
    have h : {x | 0 < (c • P).rnDeriv (d • Q) x} =ᵐ[(Q univ)⁻¹ • Q] {x | 0 < P.rnDeriv Q x} := by
      refine Measure.smul_absolutelyContinuous.ae_le (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [Measure.ae_rnDeriv_smul_smul_eq_zero_iff P Q hc₀ hc hd₀ hd] with x hx
      simp only [pos_iff_ne_zero, ne_eq, hx]
    rw [Measure.renyiDiv_zero_def, Measure.renyiDiv_zero_def, hQ, measure_congr h]
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [Measure.renyiDiv_one_def, Measure.renyiDiv_one_def, hP, hQ]
  · rw [renyiDiv_def_of_ne hα₀ hα₁, renyiDiv_def_of_ne hα₀ hα₁, hP, hQ]

/-- The Rényi divergence does not change when the first measure is multiplied by a constant in
`(0, ∞)`. -/
@[simp]
theorem renyiDiv_smul_left (α : ℝ) (P Q : Measure X) {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    renyiDiv α (c • P) Q = renyiDiv α P Q := by
  simpa using renyiDiv_smul_smul α P Q hc₀ hc one_ne_zero ENNReal.one_ne_top

/-- The Rényi divergence does not change when the second measure is multiplied by a constant in
`(0, ∞)`. -/
@[simp]
theorem renyiDiv_smul_right (α : ℝ) (P Q : Measure X) {d : ℝ≥0∞} (hd₀ : d ≠ 0) (hd : d ≠ ∞) :
    renyiDiv α P (d • Q) = renyiDiv α P Q := by
  simpa using renyiDiv_smul_smul α P Q one_ne_zero ENNReal.one_ne_top hd₀ hd

/-- At an order `α ≠ 0`, the Rényi divergence of arbitrary measures is that of the normalized
measures. The order `0` is excluded because `renyiDiv 0 P Q` is read from the density `dP/dQ`. -/
theorem renyiDiv_inv_measure_univ_smul_of_ne_zero {α : ℝ} (hα : α ≠ 0) (P Q : Measure X) :
    renyiDiv α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = renyiDiv α P Q := by
  simp only [renyiDiv, ite_eq_right hα, inv_measure_univ_smul_eq_self]

/-- If the second measure `Q` is infinite, the Rényi divergence of `P` from `Q` is that of `P` from
the zero measure, at every order: the normalization of an infinite measure is `0`. -/
theorem renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top (α : ℝ) (P : Measure X)
    {Q : Measure X} (hQ : Q univ = ∞) : renyiDiv α P Q = renyiDiv α P 0 := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · rw [Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top P hQ, Measure.renyiDiv_zero_def]
    simp
  rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀ P Q,
    ← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀ P 0, hQ, ENNReal.inv_top, zero_smul, smul_zero]

/-- The Rényi divergence of a finite measure `P` from any measure is that of the normalized
measures. -/
theorem renyiDiv_inv_measure_univ_smul (α : ℝ) (P Q : Measure X) [IsFiniteMeasure P] :
    renyiDiv α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = renyiDiv α P Q := by
  obtain ⟨c, hc₀, hc, hP⟩ := P.exists_inv_measure_univ_smul_eq_smul
  by_cases hQtop : Q univ = ∞
  · rw [hQtop, ENNReal.inv_top, zero_smul, hP, renyiDiv_smul_left α P 0 hc₀ hc,
      renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top α P hQtop]
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  obtain ⟨d, hd₀, hd, hQ⟩ := Q.exists_inv_measure_univ_smul_eq_smul
  rw [hP, hQ, renyiDiv_smul_smul α P Q hc₀ hc hd₀ hd]


end Scaling

section SimpleOrders

variable {α : ℝ} {P Q : Measure X}

/-- For arbitrary measures and an order `α ≠ 0, 1`, the Rényi divergence is infinite exactly when
the Hellinger integral of the normalized measures is zero or infinite. For finite measures the
measures need not be normalized, see `renyiDiv_eq_top_iff`. -/
theorem renyiDiv_eq_top_iff_hellingerIntegral_inv_measure_univ_smul (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = 0 ∨
      hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q) = ∞ := by
  rw [renyiDiv_def_of_ne hα₀ hα₁]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false ENNReal.ofReal_ne_top h

/-- For finite measures and an order `α ≠ 0, 1`, the Rényi divergence is infinite exactly when the
Hellinger integral is zero or infinite. -/
@[simp]
theorem renyiDiv_eq_top_iff [IsFiniteMeasure P] [IsFiniteMeasure Q] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ := by
  obtain ⟨c, hc₀, hc, hP⟩ := P.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨d, hd₀, hd, hQ⟩ := Q.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨h₀, h⟩ := ENNReal.rpow_mul_rpow_ne_zero_ne_top hc₀ hc hd₀ hd α (1 - α)
  rw [renyiDiv_eq_top_iff_hellingerIntegral_inv_measure_univ_smul hα₀ hα₁, hP, hQ,
    hellingerIntegral_smul_smul α P Q hc hd]
  simp [ENNReal.mul_eq_top, h₀, h]

/-- For finite measures and an order `α ≠ 0, 1`, the Rényi divergence is finite exactly when the
Hellinger integral is nonzero and finite. This is not a `simp` rule because `renyiDiv_eq_top_iff`
already gives the same normal form under negation. -/
theorem renyiDiv_ne_top_iff [IsFiniteMeasure P] [IsFiniteMeasure Q] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    renyiDiv α P Q ≠ ∞ ↔ hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  simpa only [ne_eq, not_or] using not_congr (renyiDiv_eq_top_iff hα₀ hα₁)

/-- For finite measures `P`, `Q` and an order `α ≠ 0, 1`, if the Hellinger integral `H` is nonzero
and finite, the Rényi divergence is the real number
`(log H.toReal - α log P(X) - (1 - α) log Q(X)) / (α - 1)`, converted to `ℝ≥0∞` by
`ENNReal.ofReal`. -/
theorem renyiDiv_eq_ofReal_log_sub_div [IsFiniteMeasure P] [IsFiniteMeasure Q] (hα₀ : α ≠ 0)
    (hα₁ : α ≠ 1) (h₀ : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal ((Real.log (hellingerIntegral α P Q).toReal -
      α * Real.log (P.real univ) - (1 - α) * Real.log (Q.real univ)) / (α - 1)) := by
  have hne := (renyiDiv_ne_top_iff hα₀ hα₁).mpr ⟨h₀, htop⟩
  have hP : P univ ≠ 0 := fun h ↦ by
    obtain rfl := Measure.measure_univ_eq_zero.mp h
    exact (hellingerIntegral_zero_left_eq_zero_or_eq_top hα₀ Q).elim h₀ htop
  have hQ : Q univ ≠ 0 := fun h ↦ by
    obtain rfl := Measure.measure_univ_eq_zero.mp h
    exact (hellingerIntegral_zero_right_eq_zero_or_eq_top hα₁ P).elim h₀ htop
  have hP' := measure_ne_top P univ
  have hQ' := measure_ne_top Q univ
  -- The factors by which the normalization multiplies the Hellinger integral.
  have hpos {m : ℝ≥0∞} (hm₀ : m ≠ 0) (hm : m ≠ ∞) (r : ℝ) : (m⁻¹ ^ r).toReal ≠ 0 := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv]
    exact (Real.rpow_pos_of_pos (inv_pos.mpr (ENNReal.toReal_pos hm₀ hm)) r).ne'
  have hfac {m : ℝ≥0∞} (hm₀ : m ≠ 0) (hm : m ≠ ∞) (r : ℝ) :
      Real.log (m⁻¹ ^ r).toReal = -(r * Real.log m.toReal) := by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv,
      Real.log_rpow (inv_pos.mpr (ENNReal.toReal_pos hm₀ hm)), Real.log_inv, mul_neg]
  have hscale : (hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)).toReal =
      ((P univ)⁻¹ ^ α).toReal * ((Q univ)⁻¹ ^ (1 - α)).toReal *
        (hellingerIntegral α P Q).toReal := by
    rw [hellingerIntegral_smul_smul α P Q (ENNReal.inv_ne_top.mpr hP)
        (ENNReal.inv_ne_top.mpr hQ), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hlog : Real.log (hellingerIntegral α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)).toReal =
      Real.log (hellingerIntegral α P Q).toReal - α * Real.log (P.real univ) -
        (1 - α) * Real.log (Q.real univ) := by
    have hH := (ENNReal.toReal_pos h₀ htop).ne'
    rw [hscale, Real.log_mul (mul_ne_zero (hpos hP hP' _) (hpos hQ hQ' _)) hH,
      Real.log_mul (hpos hP hP' _) (hpos hQ hQ' _), hfac hP hP', hfac hQ hQ']
    simp only [measureReal_def]
    ring
  rw [renyiDiv_def_of_ne hα₀ hα₁] at hne ⊢
  rw [ite_eq_right fun h ↦ hne (ite_eq_left h), hlog]

/-- For probability measures and an order `α ≠ 0, 1` with a nonzero finite Hellinger integral, the
Rényi divergence is the real logarithm of that integral divided by `α - 1`, converted to `ℝ≥0∞` by
`ENNReal.ofReal`. -/
theorem renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (h₀ : hellingerIntegral α P Q ≠ 0)
    (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) := by
  simp [renyiDiv_eq_ofReal_log_sub_div hα₀ hα₁ h₀ htop]

/-- Two pairs of probability measures, possibly on different spaces, with the same Hellinger
integral of an order `α ≠ 0, 1` have the same Rényi divergence of order `α`. -/
theorem renyiDiv_eq_of_hellingerIntegral_eq {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    {P Q : Measure X} {P' Q' : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : hellingerIntegral α P Q = hellingerIntegral α P' Q') :
    renyiDiv α P Q = renyiDiv α P' Q' := by
  simp only [renyiDiv_def_of_ne hα₀ hα₁, inv_measure_univ_smul_eq_self, h]

/-- For `0 < α < 1`, swapping the measures and complementing the order preserves
the weighted Rényi divergence for arbitrary measures, with weights embedded by
`ENNReal.ofReal` (cf. van Erven and Harremoës, Proposition 2). -/
theorem ofReal_one_sub_mul_renyiDiv_eq_ofReal_mul_renyiDiv_one_sub (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (1 - α) * renyiDiv α P Q =
      ENNReal.ofReal α * renyiDiv (1 - α) Q P := by
  have hα : 0 < 1 - α := sub_pos.mpr hα₁
  rw [renyiDiv_def_of_ne hα₀.ne' hα₁.ne, renyiDiv_def_of_ne hα.ne' (by linarith),
    hellingerIntegral_one_sub]
  split_ifs with h
  · rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hα₀)]
  · rw [← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_mul hα₀.le]
    congr 1
    have := hα₀.ne'
    have := sub_ne_zero.mpr hα₁.ne
    rw [sub_sub_cancel_left]
    field_simp
    ring

/-- For probability measures and orders `α ≤ 1`, the Rényi divergence is at least
`(H.toReal - 1) / (α - 1)`, with `H` the Hellinger integral of order `α`, because `log x ≤ x - 1`.
Here `H.toReal` sends `H = ∞` to `0`, and `ENNReal.ofReal` replaces a negative quotient by `0`,
which happens for no `0 ≤ α < 1`, since then `H ≤ 1`. At these orders the lower bound is the
difference quotient at one of the Hellinger integral as a function of the order, since the integral
of order one is then `1`. -/
theorem ofReal_hellingerIntegral_sub_one_div_le_renyiDiv [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hα : α ≤ 1) :
    ENNReal.ofReal (((hellingerIntegral α P Q).toReal - 1) / (α - 1)) ≤ renyiDiv α P Q := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  by_cases h : renyiDiv α P Q = ∞
  · exact h ▸ le_top
  obtain ⟨h₀, htop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp h
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h₀ htop]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonpos_of_le (sub_nonpos.mpr hα)
    (Real.log_le_sub_one_of_pos (ENNReal.toReal_pos h₀ htop)))

/-- For probability measures and `α ≥ 0`, the real number `log H.toReal / (α - 1)` is nonnegative,
`H` being the Hellinger integral of order `α`: `H ≤ 1` for `α ≤ 1` and `H ≥ 1` for `α ≥ 1`. -/
theorem log_toReal_hellingerIntegral_div_nonneg [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 ≤ α) : 0 ≤ Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases htop : hellingerIntegral α P Q = ∞
  · simp [htop]
  rcases le_or_gt α 1 with hα1 | hα1
  · refine div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg ?_) (sub_nonpos.mpr hα1)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hellingerIntegral_le_one hα hα1)
  · refine div_nonneg (Real.log_nonneg ?_) (sub_pos.mpr hα1).le
    simpa using ENNReal.toReal_mono htop (one_le_hellingerIntegral (P := P) (Q := Q) hα1.le)

/-- For probability measures and an order `α > 0`, `α ≠ 1`, the Rényi divergence, read as a real
number, is `log H.toReal / (α - 1)` with `H` the Hellinger integral of order `α`: by
`log_toReal_hellingerIntegral_div_nonneg` the truncation at `0` in the definition loses nothing.
When the divergence is `∞` both sides are `0`. -/
theorem toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) :
    (renyiDiv α P Q).toReal = Real.log (hellingerIntegral α P Q).toReal / (α - 1) := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [(renyiDiv_eq_top_iff hα₀.ne' hα₁).mpr h, ENNReal.toReal_top]
    rcases h with h | h <;> simp [h]
  obtain ⟨h0, htop⟩ := not_or.mp h
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀.ne' hα₁ h0 htop,
    ENNReal.toReal_ofReal (log_toReal_hellingerIntegral_div_nonneg hα₀.le)]

/-- For probability measures and an order `α > 0`, `α ≠ 1`, the Rényi divergence is
`(α - 1)⁻¹ * log H` for `H` the Hellinger integral and `log` the extended logarithm, including the
cases `H = 0` and `H = ∞`. -/
theorem renyiDiv_eq_toENNReal_inv_mul_log [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 < α) (hα₁ : α ≠ 1) :
    renyiDiv α P Q =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral α P Q) : EReal).toENNReal := by
  by_cases h0 : hellingerIntegral α P Q = 0
  · -- The Hellinger integral of an order `α ≥ 1` does not vanish, since `P ≠ 0`.
    have hα1 : α < 1 := by
      by_contra! hα1
      exact IsProbabilityMeasure.ne_zero P ((hellingerIntegral_eq_zero_iff_of_one_le hα1).1 h0)
    rw [(renyiDiv_eq_top_iff hα.ne' hα₁).mpr (.inl h0), h0, ENNReal.log_zero,
      EReal.coe_mul_bot_of_neg (inv_lt_zero.2 (by linarith)), EReal.toENNReal_top]
  by_cases htop : hellingerIntegral α P Q = ∞
  · -- The Hellinger integral of an order `0 ≤ α ≤ 1` is finite.
    have hα1 : 1 < α := by
      by_contra! hα1
      exact (hellingerIntegral_lt_top hα.le hα1).ne htop
    rw [(renyiDiv_eq_top_iff hα.ne' hα₁).mpr (.inr htop), htop, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.2 (by linarith)), EReal.toENNReal_top]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα.ne' hα₁ h0 htop,
    ENNReal.log_pos_real h0 htop, ← EReal.coe_mul, EReal.real_coe_toENNReal, div_eq_inv_mul]

/-- For probability measures and `α > 0`, `(1 - α) D_α(P ‖ Q)`, with the divergence read as a real
number, is `-log H.toReal` with `H` the Hellinger integral of order `α`. When the divergence is `∞`
both sides are `0`. -/
theorem one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 < α) :
    (1 - α) * (renyiDiv α P Q).toReal = -Real.log (hellingerIntegral α P Q).toReal := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  rw [toReal_renyiDiv hα hα₁]
  field_simp [sub_ne_zero.mpr hα₁]
  ring

/-- For probability measures and `α > 0`, a finite Rényi divergence determines the Hellinger
integral: `H = exp ((α - 1) D_α(P ‖ Q))`. -/
theorem hellingerIntegral_eq_ofReal_exp [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hα : 0 < α) (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q = ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α P Q).toReal)) := by
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  obtain ⟨h0, htop⟩ := (renyiDiv_ne_top_iff hα.ne' hα1).mp h
  rw [toReal_renyiDiv hα hα1, mul_div_cancel₀ _ (sub_ne_zero.mpr hα1),
    Real.exp_log (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]

/-- For probability measures, an order `α > 1` and `c ≠ ∞`, the bound `D_α(P ‖ Q) ≤ c` says that
the Hellinger integral is at most `exp ((α - 1) c)`. -/
theorem renyiDiv_le_iff_of_one_lt [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα : 1 < α)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : renyiDiv α P Q ≤ c ↔
      hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) := by
  have hα₀ : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have h0 : hellingerIntegral α P Q ≠ 0 :=
    (zero_lt_one.trans_le (one_le_hellingerIntegral hα.le)).ne'
  by_cases htop : hellingerIntegral α P Q = ∞
  · simp [(renyiDiv_eq_top_iff hα₀ hα.ne').mpr (.inr htop), htop, hc]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα.ne' h0 htop,
    ENNReal.ofReal_le_iff_le_toReal hc, div_le_iff₀' (sub_pos.mpr hα),
    Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 htop),
    ENNReal.le_ofReal_iff_toReal_le htop (Real.exp_nonneg _)]

/-- For probability measures, an order `α < 1`, `α ≠ 0`, a finite Hellinger integral and `c ≠ ∞`,
the bound `D_α(P ‖ Q) ≤ c` says that the Hellinger integral is at least `exp ((α - 1) c)`. -/
theorem renyiDiv_le_iff_of_lt_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα₀ : α ≠ 0)
    (hα : α < 1) (htop : hellingerIntegral α P Q ≠ ∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    renyiDiv α P Q ≤ c ↔
      ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) ≤ hellingerIntegral α P Q := by
  by_cases h0 : hellingerIntegral α P Q = 0
  · simp [(renyiDiv_eq_top_iff hα₀ hα.ne).mpr (.inl h0), h0, hc, Real.exp_pos]
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα.ne h0 htop,
    ENNReal.ofReal_le_iff_le_toReal hc, div_le_iff_of_neg' (sub_neg.mpr hα),
    Real.le_log_iff_exp_le (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_le_iff_le_toReal htop]

end SimpleOrders

section InfiniteValues

variable {α : ℝ} {P Q : Measure X}

/-- For finite measures `P` and `Q` and `0 ≤ α < 1`, the Rényi divergence is infinite exactly
when `P` and `Q` are mutually singular (cf. van Erven and Harremoës, Theorem 24). -/
theorem renyiDiv_eq_top_iff_mutuallySingular [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hα0 : 0 ≤ α) (hα1 : α < 1) : renyiDiv α P Q = ∞ ↔ P ⟂ₘ Q := by
  rcases hα0.eq_or_lt with rfl | hα0
  · obtain ⟨d, hd₀, -, hQ⟩ := Q.exists_inv_measure_univ_smul_eq_smul
    -- The divergence is infinite exactly when the set of positive density is `Q`-null.
    have htop : renyiDiv 0 P Q = ∞ ↔ Q {x | 0 < P.rnDeriv Q x} = 0 := by
      rw [Measure.renyiDiv_zero_def, EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff,
        ENNReal.log_eq_bot_iff, hQ]
      simp [hd₀]
    have hnull : P.rnDeriv Q =ᵐ[Q] 0 ↔ Q {x | 0 < P.rnDeriv Q x} = 0 := by
      simp [Filter.EventuallyEq, ae_iff, pos_iff_ne_zero]
    rw [htop, ← hnull, Measure.rnDeriv_eq_zero]
  · have hfinite : hellingerIntegral α P Q ≠ ∞ := (hellingerIntegral_lt_top hα0.le hα1.le).ne
    rw [renyiDiv_eq_top_iff hα0.ne' hα1.ne, or_iff_left hfinite,
      hellingerIntegral_eq_zero_iff hα0 hα1]

/-- The case of finite measures of `renyiDiv_eq_top_of_not_absolutelyContinuous`. -/
private lemma renyiDiv_eq_top_of_not_absolutelyContinuous_of_isFiniteMeasure [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hα : 1 ≤ α) (hPQ : ¬P ≪ Q) : renyiDiv α P Q = ∞ := by
  rcases hα.eq_or_lt with rfl | hα
  · obtain ⟨c, hc₀, -, hP⟩ := P.exists_inv_measure_univ_smul_eq_smul
    rw [Measure.renyiDiv_one_def, hP]
    exact klDiv_of_not_ac fun h ↦ hPQ <| (Measure.absolutelyContinuous_smul hc₀).trans
      (h.trans Measure.smul_absolutelyContinuous)
  · exact (renyiDiv_eq_top_iff (by linarith) hα.ne').mpr
      (.inr (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ))

/-- The Rényi divergence of the zero measure from any measure is `∞` at every order except `1`. At
order `1` it is the total mass of the normalization of `Q`
(`MeasureTheory.Measure.renyiDiv_one_zero_measure_left`). -/
@[simp]
theorem renyiDiv_zero_measure_left (hα : α ≠ 1) (Q : Measure X) : renyiDiv α 0 Q = ∞ := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · have h : ((Q univ)⁻¹ • Q) {x | 0 < (0 : Measure X).rnDeriv Q x} = 0 := by
      refine Measure.smul_absolutelyContinuous (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [Measure.rnDeriv_zero Q] with x hx
      simp [hx]
    rw [Measure.renyiDiv_zero_def, h, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]
  · rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀, smul_zero]
    exact (renyiDiv_eq_top_iff hα₀ hα).mpr (hellingerIntegral_zero_left_eq_zero_or_eq_top hα₀ _)

/-- The case of finite measures of `renyiDiv_eq_top_of_mutuallySingular`. -/
private lemma renyiDiv_eq_top_of_mutuallySingular_of_isFiniteMeasure [IsFiniteMeasure P] [NeZero P]
    [IsFiniteMeasure Q] (α : ℝ) (hPQ : P ⟂ₘ Q) : renyiDiv α P Q = ∞ := by
  rcases lt_or_ge α 0 with hα0 | hα0
  · have hα₁ : α ≠ 1 := by linarith
    rw [renyiDiv_eq_top_iff hα0.ne hα₁]
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact hellingerIntegral_zero_right_eq_zero_or_eq_top hα₁ P
    refine .inr ?_
    rw [← hellingerIntegral_one_sub]
    exact hellingerIntegral_eq_top_of_not_absolutelyContinuous (by linarith) fun hac ↦
      hQ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hPQ.symm)
  rcases lt_or_ge α 1 with hα1 | hα1
  · exact (renyiDiv_eq_top_iff_mutuallySingular hα0 hα1).mpr hPQ
  · exact renyiDiv_eq_top_of_not_absolutelyContinuous_of_isFiniteMeasure hα1 fun hac ↦
      NeZero.ne P (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hPQ)

/-- The Rényi divergence of a nonzero finite measure from the zero measure is `∞` at every
order. -/
@[simp]
theorem renyiDiv_zero_measure_right (α : ℝ) (P : Measure X) [IsFiniteMeasure P] [NeZero P] :
    renyiDiv α P 0 = ∞ :=
  renyiDiv_eq_top_of_mutuallySingular_of_isFiniteMeasure α .zero_right

/-- The Rényi divergence of a nonzero finite measure from an infinite measure is `∞` at every
order: the normalization of an infinite measure is `0`. -/
theorem renyiDiv_eq_top_of_measure_univ_eq_top (α : ℝ) (P : Measure X) [IsFiniteMeasure P]
    [NeZero P] (hQ : Q univ = ∞) : renyiDiv α P Q = ∞ := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp [Measure.renyiDiv_zero_def, hQ]
  rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀, hQ, ENNReal.inv_top, zero_smul,
    renyiDiv_zero_measure_right]

/-- At an order `α ≠ 0, 1`, a finite Rényi divergence from `P` to `Q` forces both measures to be
finite and nonzero. -/
theorem isFiniteMeasure_and_neZero_of_renyiDiv_ne_top (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : renyiDiv α P Q ≠ ∞) : IsFiniteMeasure P ∧ NeZero P ∧ IsFiniteMeasure Q ∧ NeZero Q := by
  have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.mpr fun hP ↦ h <| by
    rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀, hP, ENNReal.inv_top, zero_smul,
      renyiDiv_zero_measure_left hα₁]⟩
  have : NeZero P := ⟨fun hP ↦ h (hP ▸ renyiDiv_zero_measure_left hα₁ Q)⟩
  have : IsFiniteMeasure Q :=
    ⟨lt_top_iff_ne_top.mpr fun hQ ↦ h (renyiDiv_eq_top_of_measure_univ_eq_top α P hQ)⟩
  exact ⟨‹_›, ‹_›, ‹_›, ⟨fun hQ ↦ h (hQ ▸ renyiDiv_zero_measure_right α P)⟩⟩

/-- For a finite measure `P ≠ 0`, a finite Rényi divergence from `P` to `Q` forces the Hellinger
integral of that order to be neither `0` nor `∞`. -/
theorem hellingerIntegral_ne_zero_ne_top_of_renyiDiv_ne_top [IsFiniteMeasure P] [NeZero P]
    (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  have : IsFiniteMeasure Q :=
    ⟨lt_top_iff_ne_top.mpr fun hQ ↦ h (renyiDiv_eq_top_of_measure_univ_eq_top α P hQ)⟩
  rcases eq_or_ne α 0 with rfl | hα₀
  · have : NeZero Q := ⟨fun hQ ↦ h (by rw [hQ, renyiDiv_zero_measure_right])⟩
    rw [hellingerIntegral_zero]
    exact ⟨Measure.measure_univ_ne_zero.mpr (NeZero.ne Q), measure_ne_top Q univ⟩
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [hellingerIntegral_one]
    exact ⟨Measure.measure_univ_ne_zero.mpr (NeZero.ne P), measure_ne_top P univ⟩
  · exact (renyiDiv_ne_top_iff hα₀ hα₁).mp h

/-- For `α ≥ 1`, the Rényi divergence of a finite measure `P` is `∞` unless `P` is absolutely
continuous with respect to `Q`. The converse fails: a finite divergence is not implied by
`P ≪ Q`. -/
theorem renyiDiv_eq_top_of_not_absolutelyContinuous [IsFiniteMeasure P] (hα : 1 ≤ α)
    (hPQ : ¬P ≪ Q) : renyiDiv α P Q = ∞ := by
  have : NeZero P := ⟨fun h ↦ hPQ (h ▸ Measure.AbsolutelyContinuous.zero Q)⟩
  rcases eq_or_ne (Q univ) ∞ with hQ | hQ
  · exact renyiDiv_eq_top_of_measure_univ_eq_top α P hQ
  have : IsFiniteMeasure Q := ⟨hQ.lt_top⟩
  exact renyiDiv_eq_top_of_not_absolutelyContinuous_of_isFiniteMeasure hα hPQ

/-- The Rényi divergence of a nonzero finite measure `P` from a measure `Q` with `P ⟂ₘ Q` is `∞`
for every order. The first measure must be nonzero: `renyiDiv 1 0 Q` is `klDiv 0 Q = 1` for a
probability measure `Q`. -/
theorem renyiDiv_eq_top_of_mutuallySingular [IsFiniteMeasure P] [NeZero P] (α : ℝ)
    (hPQ : P ⟂ₘ Q) : renyiDiv α P Q = ∞ := by
  rcases eq_or_ne (Q univ) ∞ with hQ | hQ
  · exact renyiDiv_eq_top_of_measure_univ_eq_top α P hQ
  have : IsFiniteMeasure Q := ⟨hQ.lt_top⟩
  exact renyiDiv_eq_top_of_mutuallySingular_of_isFiniteMeasure α hPQ

end InfiniteValues

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Reduction to probability measures: for a finite measure `P ≠ 0`, either the Rényi divergence of
`P` from `Q` is `∞` at every order, or it is at every order that of a pair of probability measures,
the normalizations of `P` and `Q`. -/
theorem forall_renyiDiv_eq_top_or_exists_isProbabilityMeasure (P Q : Measure X) [IsFiniteMeasure P]
    [NeZero P] : (∀ α, renyiDiv α P Q = ∞) ∨ ∃ P' Q' : Measure X, IsProbabilityMeasure P' ∧
      IsProbabilityMeasure Q' ∧ ∀ α, renyiDiv α P Q = renyiDiv α P' Q' := by
  by_cases hQtop : Q univ = ∞
  · exact .inl fun α ↦ renyiDiv_eq_top_of_measure_univ_eq_top α P hQtop
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  rcases eq_zero_or_neZero Q with rfl | hQ
  · exact .inl fun α ↦ renyiDiv_zero_measure_right α P
  exact .inr ⟨(P univ)⁻¹ • P, (Q univ)⁻¹ • Q, inferInstance, inferInstance,
    fun α ↦ (renyiDiv_inv_measure_univ_smul α P Q).symm⟩

end MeasureTheory.Measure

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

section Zero

variable {α : ℝ} {P Q : Measure X}

/-- The Rényi divergence of a nonzero finite measure from itself is `0`, for every order. -/
@[simp]
theorem renyiDiv_self (α : ℝ) (P : Measure X) [IsFiniteMeasure P] [NeZero P] :
    renyiDiv α P P = 0 := by
  rw [← renyiDiv_inv_measure_univ_smul]
  generalize hP' : (P univ)⁻¹ • P = P'
  have : IsProbabilityMeasure P' := hP' ▸ inferInstance
  rcases eq_or_ne α 0 with rfl | hα₀
  · have h : P' {x | 0 < P'.rnDeriv P' x} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_lt measurable_const (P'.measurable_rnDeriv P'))).mp <|
        by filter_upwards [P'.rnDeriv_self] with x hx; simp [hx]
    simp [Measure.renyiDiv_zero, h]
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  · simp [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (P := P') (Q := P') hα₀ hα₁]

/-- For probability measures and an order `α > 0`, `α ≠ 1`, the Rényi divergence vanishes exactly
when the Hellinger integral is `1`. -/
theorem renyiDiv_eq_zero_iff_hellingerIntegral_eq_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    renyiDiv α P Q = 0 ↔ hellingerIntegral α P Q = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hellingerIntegral_eq_ofReal_exp hα₀ (h ▸ ENNReal.zero_ne_top), h]
    simp
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀.ne' hα₁ (h ▸ one_ne_zero)
    (h ▸ ENNReal.one_ne_top), h]
  simp

/-- Positivity of the Rényi divergence: for probability measures and an order `α > 0`,
`D_α(P ‖ Q) = 0` exactly when `P = Q`. For the order `0` see `renyiDiv_zero_eq_zero_iff`. -/
theorem renyiDiv_eq_zero_iff [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hα : 0 < α) :
    renyiDiv α P Q = 0 ↔ P = Q := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · rw [Measure.renyiDiv_one, klDiv_eq_zero_iff]
  · rw [renyiDiv_eq_zero_iff_hellingerIntegral_eq_one hα hα₁, hellingerIntegral_eq_one_iff hα hα₁]

/-- The Rényi divergence of order `0` from `P`, with a Lebesgue decomposition with respect to `Q`,
to a finite measure `Q ≠ 0` vanishes exactly when `Q` is absolutely continuous with respect to
`P`. -/
@[simp]
theorem renyiDiv_zero_eq_zero_iff [P.HaveLebesgueDecomposition Q] [IsFiniteMeasure Q] [NeZero Q] :
    renyiDiv 0 P Q = 0 ↔ Q ≪ P := by
  have hm : MeasurableSet {x | 0 < P.rnDeriv Q x} :=
    measurableSet_lt measurable_const (P.measurable_rnDeriv Q)
  have hzero : renyiDiv 0 P Q = 0 ↔ 1 ≤ ((Q univ)⁻¹ • Q) {x | 0 < P.rnDeriv Q x} := by
    rw [Measure.renyiDiv_zero_def, EReal.toENNReal_eq_zero_iff, EReal.neg_le_zero,
      ENNReal.zero_le_log_iff]
  -- A probability at least `1` means that the set has full measure.
  have hfull : 1 ≤ ((Q univ)⁻¹ • Q) {x | 0 < P.rnDeriv Q x} ↔
      ∀ᵐ x ∂((Q univ)⁻¹ • Q), 0 < P.rnDeriv Q x := by
    rw [one_le_prob_iff, ← mem_ae_iff_prob_eq_one hm, Filter.Eventually]
  rw [hzero, hfull,
    Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (measure_ne_top Q univ)),
    Measure.absolutelyContinuous_iff_ae_rnDeriv_pos]

end Zero

/-- If the Rényi divergence of order `α ≠ 1` of a σ-finite measure `P` from `Q` is finite, then
`(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` is a probability measure. -/
theorem isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity {α : ℝ} {P Q : Measure X}
    [SigmaFinite P] (hα : α ≠ 1) (hD : renyiDiv α P Q ≠ ∞) :
    IsProbabilityMeasure
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
  -- A finite divergence forces `Q` to be finite and the Hellinger integral to be nonzero and
  -- finite.
  obtain ⟨_, h0, htop⟩ :
      IsFiniteMeasure Q ∧ hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
    rcases eq_or_ne α 0 with rfl | hα₀
    · have : IsFiniteMeasure Q := ⟨lt_top_iff_ne_top.mpr fun hQ ↦
        hD (Measure.renyiDiv_zero_eq_top_of_measure_univ_eq_top P hQ)⟩
      refine ⟨this, fun h ↦ hD ?_, by simp⟩
      rw [hellingerIntegral_zero, Measure.measure_univ_eq_zero] at h
      simp [Measure.renyiDiv_zero_def, h]
    obtain ⟨_, _, hQ, _⟩ := isFiniteMeasure_and_neZero_of_renyiDiv_ne_top hα₀ hα hD
    exact ⟨hQ, (renyiDiv_ne_top_iff hα₀ hα).mp hD⟩
  constructor
  rw [smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
    ← hellingerIntegral_eq_lintegral_rnDeriv_rpow
      (lt_one_or_absolutelyContinuous_of_hellingerIntegral_ne_top hα htop),
    ENNReal.inv_mul_cancel h0 htop]

section Additivity

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {α : ℝ}

/-- If the Hellinger integral of order `α ≠ 0, 1` of a pair `P`, `Q` of probability measures is the
product of the Hellinger integrals of two pairs of probability measures, and the Rényi divergence
of the first pair is infinite, then so is the Rényi divergence of `P` from `Q`. -/
private lemma renyiDiv_eq_top_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂)
    (h₁ : renyiDiv α P₁ Q₁ = ∞) : renyiDiv α P Q = ∞ := by
  -- The Hellinger integral of the first pair is `0`, and then so is the product, or `∞`, and then
  -- the second factor is at least `1` and the product is `∞`.
  rw [renyiDiv_eq_top_iff hα₀ hα₁, h]
  rcases (renyiDiv_eq_top_iff hα₀ hα₁).mp h₁ with ha | ha
  · exact .inl (by rw [ha, zero_mul])
  · -- An infinite Hellinger integral of probability measures forces `α < 0` or `α > 1`.
    have h1 : 1 ≤ hellingerIntegral α P₂ Q₂ := by
      rcases le_or_gt α 0 with hα | hα
      · exact one_le_hellingerIntegral_of_nonpos hα
      rcases le_or_gt α 1 with hα1 | hα1
      · exact absurd ha (hellingerIntegral_lt_top hα.le hα1).ne
      · exact one_le_hellingerIntegral hα1.le
    exact .inr (by rw [ha, ENNReal.top_mul (zero_lt_one.trans_le h1).ne'])

/-- If the Hellinger integral of order `α` of a pair `P`, `Q` of probability measures is the product
of the Hellinger integrals of two pairs of probability measures, then the Rényi divergence of `P`
from `Q` is the sum of their Rényi divergences, for every real `α ≠ 0, 1`. -/
theorem renyiDiv_eq_add_of_hellingerIntegral_eq_mul {P Q : Measure X} {P₁ Q₁ : Measure Y}
    {P₂ Q₂ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (h : hellingerIntegral α P Q = hellingerIntegral α P₁ Q₁ * hellingerIntegral α P₂ Q₂) :
    renyiDiv α P Q = renyiDiv α P₁ Q₁ + renyiDiv α P₂ Q₂ := by
  by_cases h₁ : renyiDiv α P₁ Q₁ = ∞
  · rw [h₁, top_add, renyiDiv_eq_top_of_hellingerIntegral_eq_mul hα₀ hα₁ h h₁]
  by_cases h₂ : renyiDiv α P₂ Q₂ = ∞
  · rw [h₂, add_top, renyiDiv_eq_top_of_hellingerIntegral_eq_mul hα₀ hα₁
      (h.trans (mul_comm _ _)) h₂]
  -- Finite summands: the logarithm of the product is the sum of the logarithms.
  obtain ⟨ha0, hatop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp h₁
  obtain ⟨hb0, hbtop⟩ := (renyiDiv_ne_top_iff hα₀ hα₁).mp h₂
  have h0 : hellingerIntegral α P Q ≠ 0 := by rw [h]; exact mul_ne_zero ha0 hb0
  have htop : hellingerIntegral α P Q ≠ ∞ := by rw [h]; exact ENNReal.mul_ne_top hatop hbtop
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ h0 htop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ ha0 hatop,
    renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hα₀ hα₁ hb0 hbtop, h, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos ha0 hatop).ne' (ENNReal.toReal_pos hb0 hbtop).ne', add_div]
  rcases le_or_gt 0 α with hα | hα
  · exact ENNReal.ofReal_add (log_toReal_hellingerIntegral_div_nonneg hα)
      (log_toReal_hellingerIntegral_div_nonneg hα)
  -- For `α < 0` both Hellinger integrals are at least `1`, and all three terms are `0`.
  have hle (H : ℝ≥0∞) (h1 : 1 ≤ H) (hH : H ≠ ∞) : Real.log H.toReal / (α - 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg (by simpa using ENNReal.toReal_mono hH h1)) (by linarith)
  have ha := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₁) (Q := Q₁) hα.le) hatop
  have hb := hle _ (one_le_hellingerIntegral_of_nonpos (P := P₂) (Q := Q₂) hα.le) hbtop
  simp [ENNReal.ofReal_of_nonpos, ha, hb, add_nonpos ha hb]

end Additivity

end TauCeti
