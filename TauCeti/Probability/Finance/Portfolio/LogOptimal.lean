/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.StdSimplex.DotProduct

/-!
# Log-optimal portfolios and the Kuhn-Tucker conditions

A market of one period with assets indexed by a finite type `ι` is a random vector
`X : Ω → ι → ℝ` of nonnegative price relatives under a probability measure `P`. A portfolio is a
point `b` of the probability simplex `TauCeti.simplex ι`, and its return is `b ⬝ᵥ X`.

Since `Real.log 0 = 0` and the Bochner integral of a non-integrable function is `0`, growth rates
are compared only between admissible portfolios: portfolios whose return is almost surely
positive and whose logarithmic return relative to the total `∑ j, X j` is integrable.

## Main definitions

* `TauCeti.Finance.relGrowthRate P X b`: the expectation of `log (b ⬝ᵥ X / ∑ j, X j)`.
* `TauCeti.Finance.growthRate P X b`: the expectation of `log (b ⬝ᵥ X)`.
* `TauCeti.Finance.IsAdmissible P X b`: `b` is a portfolio, its return is almost surely
  positive, and its relative logarithmic return is integrable.
* `TauCeti.Finance.IsLogOptimal P X b`: `b` is admissible, and its relative growth rate is at
  least that of every admissible portfolio.
* `TauCeti.Finance.score P X b j`: the expected score `E[X j / b ⬝ᵥ X]` of asset `j`, a lower
  integral in `ℝ≥0∞`, where `x / 0 = ∞` for `x ≠ 0`.

## Main statements

* `TauCeti.Finance.isLogOptimal_iff_score_le_one`: if the price relatives are almost surely
  nonnegative with almost surely positive total, then `b` is log-optimal if and only if `b` is a
  portfolio and every score at `b` is at most `1`; at a log-optimal `b` the score of every asset
  with `0 < b j` is `1` (the Kuhn-Tucker conditions).
* `TauCeti.Finance.IsAdmissible.integral_log_dotProduct_div`: the difference of the relative
  growth rates of two admissible portfolios is the expected logarithm of their return ratio.
* `TauCeti.Finance.integral_dotProduct_div`: if every score at `b` is finite, then the expected
  return ratio `b' ⬝ᵥ X / b ⬝ᵥ X` is the `b'`-weighted sum of the scores at `b`.

## References

* Paul H. Algoet and Thomas M. Cover, *Asymptotic optimality and asymptotic equipartition
  properties of log-optimum investment*, Annals of Probability 16 (1988), no. 2, 876-898,
  doi:10.1214/aop/1176991793. Definition (15) and Theorem 1, p. 881.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Matrix
open scoped ENNReal Topology

namespace TauCeti.Finance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The growth rate of the portfolio `b` relative to the total of the price relatives: the
expectation of `log (b ⬝ᵥ X / ∑ j, X j)`. -/
def relGrowthRate (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) : ℝ :=
  ∫ ω, Real.log (b ⬝ᵥ X ω / ∑ j, X ω j) ∂P

/-- The growth rate of the portfolio `b`: the expectation of `log (b ⬝ᵥ X)`. -/
def growthRate (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) : ℝ :=
  ∫ ω, Real.log (b ⬝ᵥ X ω) ∂P

/-- An admissible portfolio: a portfolio whose return is almost surely positive and whose
logarithmic return relative to the total of the price relatives is integrable. -/
def IsAdmissible (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) : Prop :=
  b ∈ simplex ι ∧ (∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω) ∧
    Integrable (fun ω ↦ Real.log (b ⬝ᵥ X ω / ∑ j, X ω j)) P

/-- A log-optimal portfolio: an admissible portfolio whose relative growth rate is at least the
relative growth rate of every admissible portfolio. -/
def IsLogOptimal (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) : Prop :=
  IsAdmissible P X b ∧ ∀ b', IsAdmissible P X b' → relGrowthRate P X b' ≤ relGrowthRate P X b

/-- The expected score `E[X j / b ⬝ᵥ X]` of the asset `j` at the portfolio `b`, a lower integral
in `ℝ≥0∞`. -/
def score (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) (j : ι) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (X ω j) / ENNReal.ofReal (b ⬝ᵥ X ω) ∂P

/-- The relative growth rate is the expectation of the relative logarithmic return. -/
theorem relGrowthRate_def (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) :
    relGrowthRate P X b = ∫ ω, Real.log (b ⬝ᵥ X ω / ∑ j, X ω j) ∂P := (rfl)

/-- The growth rate is the expectation of the logarithmic return. -/
theorem growthRate_def (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) :
    growthRate P X b = ∫ ω, Real.log (b ⬝ᵥ X ω) ∂P := (rfl)

/-- The score is the lower integral of `ofReal (X j) / ofReal (b ⬝ᵥ X)`. -/
theorem score_def (P : Measure Ω) (X : Ω → ι → ℝ) (b : ι → ℝ) (j : ι) :
    score P X b j = ∫⁻ ω, ENNReal.ofReal (X ω j) / ENNReal.ofReal (b ⬝ᵥ X ω) ∂P := (rfl)

variable {P : Measure Ω} {X : Ω → ι → ℝ} {b b' : ι → ℝ}

/-- The defining conditions of an admissible portfolio. -/
theorem isAdmissible_iff : IsAdmissible P X b ↔ b ∈ simplex ι ∧ (∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω) ∧
    Integrable (fun ω ↦ Real.log (b ⬝ᵥ X ω / ∑ j, X ω j)) P := Iff.rfl

/-- The defining conditions of a log-optimal portfolio. -/
theorem isLogOptimal_iff : IsLogOptimal P X b ↔ IsAdmissible P X b ∧
    ∀ b', IsAdmissible P X b' → relGrowthRate P X b' ≤ relGrowthRate P X b := Iff.rfl

/-- An admissible portfolio is a portfolio. -/
theorem IsAdmissible.mem_simplex (hb : IsAdmissible P X b) : b ∈ simplex ι :=
  (isAdmissible_iff.1 hb).1

/-- An admissible portfolio has almost surely positive return. -/
theorem IsAdmissible.ae_pos (hb : IsAdmissible P X b) : ∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω :=
  (isAdmissible_iff.1 hb).2.1

/-- An admissible portfolio has integrable relative logarithmic return. -/
theorem IsAdmissible.integrable (hb : IsAdmissible P X b) :
    Integrable (fun ω ↦ Real.log (b ⬝ᵥ X ω / ∑ j, X ω j)) P :=
  (isAdmissible_iff.1 hb).2.2

/-- A log-optimal portfolio is admissible. -/
theorem IsLogOptimal.isAdmissible (hb : IsLogOptimal P X b) : IsAdmissible P X b :=
  (isLogOptimal_iff.1 hb).1

/-- A log-optimal portfolio has a relative growth rate at least that of every admissible
portfolio. -/
theorem IsLogOptimal.relGrowthRate_le (hb : IsLogOptimal P X b) (hb' : IsAdmissible P X b') :
    relGrowthRate P X b' ≤ relGrowthRate P X b :=
  (isLogOptimal_iff.1 hb).2 b' hb'

private lemma aestronglyMeasurable_log_div_sum (hXm : AEMeasurable X P) (c : ι → ℝ) :
    AEStronglyMeasurable (fun ω ↦ Real.log (c ⬝ᵥ X ω / ∑ j, X ω j)) P :=
  ((by fun_prop : Measurable fun x : ι → ℝ ↦ Real.log (c ⬝ᵥ x / ∑ j, x j)).comp_aemeasurable
    hXm).aestronglyMeasurable

private lemma aemeasurable_score_integrand (hXm : AEMeasurable X P) (j : ι) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (X ω j) / ENNReal.ofReal (b ⬝ᵥ X ω)) P :=
  (by fun_prop : Measurable fun x : ι → ℝ ↦ ENNReal.ofReal (x j) / ENNReal.ofReal (b ⬝ᵥ x)
    ).comp_aemeasurable hXm

private lemma aestronglyMeasurable_div_dotProduct (hXm : AEMeasurable X P) (j : ι) :
    AEStronglyMeasurable (fun ω ↦ X ω j / b ⬝ᵥ X ω) P :=
  ((by fun_prop : Measurable fun x : ι → ℝ ↦ x j / b ⬝ᵥ x).comp_aemeasurable
    hXm).aestronglyMeasurable

/-- Integrating `ofReal (b' ⬝ᵥ X) / ofReal (b ⬝ᵥ X)` gives the `b'`-weighted sum of the scores
at `b`. -/
theorem lintegral_ofReal_dotProduct_div (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb' : ∀ j, 0 ≤ b' j) :
    ∫⁻ ω, ENNReal.ofReal (b' ⬝ᵥ X ω) / ENNReal.ofReal (b ⬝ᵥ X ω) ∂P =
      ∑ j, ENNReal.ofReal (b' j) * score P X b j := by
  calc _ = ∫⁻ ω, ∑ j, ENNReal.ofReal (b' j) *
        (ENNReal.ofReal (X ω j) / ENNReal.ofReal (b ⬝ᵥ X ω)) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hX] with ω hω
        rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hb' j) (hω j),
          ENNReal.sum_div]
        exact sum_congr rfl fun j _ ↦ by rw [ENNReal.ofReal_mul (hb' j), mul_div_assoc]
    _ = _ := by
        rw [lintegral_finsetSum' _ fun j _ ↦ (aemeasurable_score_integrand hXm j).const_mul _]
        exact sum_congr rfl fun j _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- At a nonnegative vector `b` with almost surely positive return, the scores weighted by `b`
sum to `1`. -/
theorem sum_ofReal_mul_score [IsProbabilityMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : ∀ j, 0 ≤ b j) (hpos : ∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω) :
    ∑ j, ENNReal.ofReal (b j) * score P X b j = 1 := by
  rw [← lintegral_ofReal_dotProduct_div hXm hX hb]
  calc _ = ∫⁻ _, 1 ∂P := lintegral_congr_ae <| hpos.mono fun ω h ↦
        ENNReal.div_self (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top
    _ = 1 := by simp

/-- Where the return of `b` is not positive, an asset with finite score at `b` almost surely has
a nonpositive price relative. -/
theorem ae_nonpos_of_score_ne_top (hXm : AEMeasurable X P) {j : ι} (hj : score P X b j ≠ ∞) :
    ∀ᵐ ω ∂P, b ⬝ᵥ X ω ≤ 0 → X ω j ≤ 0 := by
  filter_upwards [ae_lt_top' (aemeasurable_score_integrand hXm j) hj] with ω hlt hle
  by_contra! hne
  rw [ENNReal.ofReal_of_nonpos hle, ENNReal.div_zero (ENNReal.ofReal_pos.2 hne).ne'] at hlt
  exact lt_irrefl _ hlt

/-- If every score at `b` is finite and the total of the price relatives is almost surely
positive, then the return of `b` is almost surely positive. -/
theorem ae_pos_dotProduct_of_score_ne_top (hXm : AEMeasurable X P)
    (hsum : ∀ᵐ ω ∂P, 0 < ∑ j, X ω j) (hscore : ∀ j, score P X b j ≠ ∞) :
    ∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω := by
  have h := ae_all_iff.2 fun j ↦ ae_nonpos_of_score_ne_top hXm (hscore j)
  filter_upwards [h, hsum] with ω h0 hS
  by_contra! hle
  exact (sum_nonpos fun j _ ↦ h0 j hle).not_gt hS

/-- If the score of asset `j` at `b` is finite, then almost surely `X j / b ⬝ᵥ X` is nonnegative
and `ofReal (X j / b ⬝ᵥ X) = ofReal (X j) / ofReal (b ⬝ᵥ X)`. -/
private lemma ae_ofReal_div_dotProduct (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) {j : ι} (hj : score P X b j ≠ ∞) :
    ∀ᵐ ω ∂P, 0 ≤ X ω j / b ⬝ᵥ X ω ∧
      ENNReal.ofReal (X ω j / b ⬝ᵥ X ω) = ENNReal.ofReal (X ω j) / ENNReal.ofReal (b ⬝ᵥ X ω) := by
  filter_upwards [ae_nonpos_of_score_ne_top hXm hj, hX] with ω h0 hω
  rcases lt_or_ge 0 (b ⬝ᵥ X ω) with h | h
  · exact ⟨div_nonneg (hω j) h.le, ENNReal.ofReal_div_of_pos h⟩
  · simp [le_antisymm (h0 h) (hω j)]

/-- If the score of asset `j` at `b` is finite, then `X j / b ⬝ᵥ X` is integrable. -/
theorem integrable_div_dotProduct (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    {j : ι} (hj : score P X b j ≠ ∞) : Integrable (fun ω ↦ X ω j / b ⬝ᵥ X ω) P := by
  have h := ae_ofReal_div_dotProduct hXm hX hj
  refine (lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_div_dotProduct hXm j)
    (h.mono fun _ h ↦ h.1)).1 ?_
  rw [lintegral_congr_ae (h.mono fun _ h ↦ h.2), ← score_def]
  exact hj

/-- If the score of asset `j` at `b` is finite, then it is the expectation of `X j / b ⬝ᵥ X`. -/
theorem integral_div_dotProduct (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    {j : ι} (hj : score P X b j ≠ ∞) :
    ∫ ω, X ω j / b ⬝ᵥ X ω ∂P = (score P X b j).toReal := by
  have h := ae_ofReal_div_dotProduct hXm hX hj
  rw [integral_eq_lintegral_of_nonneg_ae (h.mono fun _ h ↦ h.1)
    (aestronglyMeasurable_div_dotProduct hXm j), lintegral_congr_ae (h.mono fun _ h ↦ h.2),
    score_def]

/-- A return ratio is the `b'`-weighted sum of the ratios of the coordinates. -/
private lemma dotProduct_div_eq_sum (b' x : ι → ℝ) (c : ℝ) :
    b' ⬝ᵥ x / c = ∑ j, b' j * (x j / c) := by
  rw [dotProduct, sum_div]
  simp only [mul_div_assoc]

/-- If every score at `b` is finite, then the return ratio `b' ⬝ᵥ X / b ⬝ᵥ X` is integrable. -/
theorem integrable_dotProduct_div (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    (hscore : ∀ j, score P X b j ≠ ∞) (b' : ι → ℝ) :
    Integrable (fun ω ↦ b' ⬝ᵥ X ω / b ⬝ᵥ X ω) P := by
  simp_rw [dotProduct_div_eq_sum b']
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_div_dotProduct hXm hX (hscore j)).const_mul (b' j)

/-- If every score at `b` is finite, then the expected return ratio `b' ⬝ᵥ X / b ⬝ᵥ X` is the
`b'`-weighted sum of the scores at `b`. -/
theorem integral_dotProduct_div (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    (hscore : ∀ j, score P X b j ≠ ∞) (b' : ι → ℝ) :
    ∫ ω, b' ⬝ᵥ X ω / b ⬝ᵥ X ω ∂P = ∑ j, b' j * (score P X b j).toReal := by
  simp_rw [dotProduct_div_eq_sum b']
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_div_dotProduct hXm hX (hscore j)).const_mul (b' j)]
  simp only [integral_const_mul, integral_div_dotProduct hXm hX (hscore _)]

/-- On the event where a portfolio `b` has positive return, the relative logarithmic returns
of two portfolios differ by the logarithm of their return ratio. -/
private lemma ae_eq_log_div_dotProduct (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : b ∈ simplex ι)
    (hpos : ∀ᵐ ω ∂P, 0 < b ⬝ᵥ X ω) (hpos' : ∀ᵐ ω ∂P, 0 < b' ⬝ᵥ X ω) :
    (fun ω ↦ Real.log (b' ⬝ᵥ X ω / b ⬝ᵥ X ω)) =ᵐ[P]
      fun ω ↦ Real.log (b' ⬝ᵥ X ω / ∑ j, X ω j) - Real.log (b ⬝ᵥ X ω / ∑ j, X ω j) := by
  filter_upwards [hX, hpos, hpos'] with ω hω h h'
  have hS : 0 < ∑ j, X ω j := h.trans_le (dotProduct_le_sum_of_mem_simplex hb hω)
  rw [Real.log_div h'.ne' h.ne', Real.log_div h'.ne' hS.ne', Real.log_div h.ne' hS.ne']
  ring

/-- For admissible portfolios `b` and `b'`, the logarithm of the return ratio
`b' ⬝ᵥ X / b ⬝ᵥ X` is integrable. -/
theorem IsAdmissible.integrable_log_dotProduct_div (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    (hb : IsAdmissible P X b) (hb' : IsAdmissible P X b') :
    Integrable (fun ω ↦ Real.log (b' ⬝ᵥ X ω / b ⬝ᵥ X ω)) P :=
  (hb'.integrable.sub hb.integrable).congr
    (ae_eq_log_div_dotProduct hX hb.mem_simplex hb.ae_pos hb'.ae_pos).symm

/-- For admissible portfolios `b` and `b'`, the difference of the relative growth rates is the
expected logarithm of the return ratio `b' ⬝ᵥ X / b ⬝ᵥ X`. -/
theorem IsAdmissible.integral_log_dotProduct_div (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j)
    (hb : IsAdmissible P X b) (hb' : IsAdmissible P X b') :
    ∫ ω, Real.log (b' ⬝ᵥ X ω / b ⬝ᵥ X ω) ∂P = relGrowthRate P X b' - relGrowthRate P X b := by
  rw [integral_congr_ae (ae_eq_log_div_dotProduct hX hb.mem_simplex hb.ae_pos hb'.ae_pos),
    integral_sub hb'.integrable hb.integrable, relGrowthRate_def, relGrowthRate_def]

/-- A portfolio whose return is almost surely at least a positive multiple of the return of an
admissible portfolio is admissible. -/
theorem IsAdmissible.mono [IsFiniteMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : IsAdmissible P X b) (hb' : b' ∈ simplex ι) {c : ℝ}
    (hc : 0 < c) (hle : ∀ᵐ ω ∂P, c * b ⬝ᵥ X ω ≤ b' ⬝ᵥ X ω) : IsAdmissible P X b' := by
  refine isAdmissible_iff.2 ⟨hb', ?_, ((integrable_const |Real.log c|).add hb.integrable.abs).mono'
    (aestronglyMeasurable_log_div_sum hXm b') ?_⟩
  · filter_upwards [hb.ae_pos, hle] with ω h1 h2
    exact (mul_pos hc h1).trans_le h2
  filter_upwards [hb.ae_pos, hle, hX] with ω h1 h2 hω
  have hS := dotProduct_le_sum_of_mem_simplex hb' hω
  have h0 : 0 < c * b ⬝ᵥ X ω := mul_pos hc h1
  have hS0 : 0 < ∑ j, X ω j := h0.trans_le (h2.trans hS)
  have hlow : Real.log c + Real.log (b ⬝ᵥ X ω / ∑ j, X ω j) ≤
      Real.log (b' ⬝ᵥ X ω / ∑ j, X ω j) := by
    rw [← Real.log_mul hc.ne' (div_pos h1 hS0).ne', ← mul_div_assoc]
    exact Real.log_le_log (div_pos h0 hS0) (div_le_div_of_nonneg_right h2 hS0.le)
  have hup : Real.log (b' ⬝ᵥ X ω / ∑ j, X ω j) ≤ 0 :=
    Real.log_nonpos (div_nonneg (h0.trans_le h2).le hS0.le) ((div_le_one hS0).2 hS)
  rw [Real.norm_eq_abs, abs_of_nonpos hup, Pi.add_apply]
  linarith [neg_abs_le (Real.log c), neg_abs_le (Real.log (b ⬝ᵥ X ω / ∑ j, X ω j))]

/-- If every score at the portfolio `b` is finite, the total of the price relatives is almost
surely positive and `b` is a portfolio, then `b` is admissible. -/
theorem isAdmissible_of_score_ne_top (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hsum : ∀ᵐ ω ∂P, 0 < ∑ j, X ω j) (hb : b ∈ simplex ι)
    (hscore : ∀ j, score P X b j ≠ ∞) : IsAdmissible P X b := by
  have hpos := ae_pos_dotProduct_of_score_ne_top hXm hsum hscore
  refine isAdmissible_iff.2 ⟨hb, hpos, (integrable_dotProduct_div hXm hX hscore 1).mono'
    (aestronglyMeasurable_log_div_sum hXm b) ?_⟩
  filter_upwards [hX, hpos] with ω hω h
  have hS := dotProduct_le_sum_of_mem_simplex hb hω
  have hy : 0 < b ⬝ᵥ X ω / ∑ j, X ω j := div_pos h (h.trans_le hS)
  have hinv : (∑ j, X ω j) / b ⬝ᵥ X ω = (b ⬝ᵥ X ω / ∑ j, X ω j)⁻¹ := (inv_div _ _).symm
  rw [one_dotProduct, hinv, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Real.one_sub_inv_le_log_of_pos hy],
    (Real.log_nonpos hy.le ((div_le_one (h.trans_le hS)).2 hS)).trans (inv_pos.2 hy).le⟩

/-- If every score at the portfolio `b` is at most `1` and the total of the price relatives is
almost surely positive, then `b` is log-optimal. -/
theorem isLogOptimal_of_score_le_one [IsProbabilityMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hsum : ∀ᵐ ω ∂P, 0 < ∑ j, X ω j) (hb : b ∈ simplex ι)
    (hscore : ∀ j, score P X b j ≤ 1) : IsLogOptimal P X b := by
  have hfin (j : ι) : score P X b j ≠ ∞ := ((hscore j).trans_lt ENNReal.one_lt_top).ne
  have hadm := isAdmissible_of_score_ne_top hXm hX hsum hb hfin
  refine isLogOptimal_iff.2 ⟨hadm, fun b' hb' ↦ ?_⟩
  have hb'0 := (mem_simplex_iff.1 hb'.mem_simplex).1
  have hq := integrable_dotProduct_div hXm hX hfin b'
  have hle : ∫ ω, b' ⬝ᵥ X ω / b ⬝ᵥ X ω ∂P ≤ 1 := by
    rw [integral_dotProduct_div hXm hX hfin, ← (mem_simplex_iff.1 hb'.mem_simplex).2]
    refine sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hb'0 j) ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hscore j)
  have hmono : ∫ ω, Real.log (b' ⬝ᵥ X ω / b ⬝ᵥ X ω) ∂P ≤
      ∫ ω, (b' ⬝ᵥ X ω / b ⬝ᵥ X ω - 1) ∂P := by
    refine integral_mono_ae (hadm.integrable_log_dotProduct_div hX hb')
      (hq.sub (integrable_const 1)) ?_
    filter_upwards [hadm.ae_pos, hb'.ae_pos] with ω h h'
    exact Real.log_le_sub_one_of_pos (div_pos h' h)
  rw [hadm.integral_log_dotProduct_div hX hb', integral_sub hq (integrable_const 1),
    integral_const, probReal_univ, one_smul] at hmono
  linarith

/-- For `0 ≤ z` and `2 ≤ t`, the quantity `t * log (1 + (z - 1) / t)` is at least `-2`. -/
private lemma neg_two_le_mul_log_one_add_div {z t : ℝ} (hz : 0 ≤ z) (ht : 2 ≤ t) :
    -2 ≤ t * Real.log (1 + (z - 1) / t) := by
  have ht0 : 0 < t := by linarith
  have h1 : -1 / t ≤ (z - 1) / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  have h2 : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos ht
  have hy : 1 / 2 ≤ 1 + (z - 1) / t := by linarith [neg_div t (1 : ℝ)]
  have hty : t * ((1 + (z - 1) / t) - 1) = z - 1 := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ ht0.ne']
  set y := 1 + (z - 1) / t
  have hy0 : 0 < y := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hy0
  have hkey : t * (1 - y⁻¹) = (z - 1) * y⁻¹ := by
    rw [← hty, mul_assoc, sub_mul, mul_inv_cancel₀ hy0.ne', one_mul]
  have hinv : y⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hy0 two_pos]
    linarith
  have hinv0 : 0 ≤ y⁻¹ := (inv_pos.2 hy0).le
  nlinarith [mul_le_mul_of_nonneg_left hlog ht0.le]

/-- At a log-optimal portfolio `b`, for `1 < t`, the expectation of
`log (1 + (X j / b ⬝ᵥ X - 1) / t)` is at most `0`: this is the comparison of `b` with the
portfolio `(1 - t⁻¹) • b + t⁻¹ • Pi.single j 1`. -/
private lemma integral_log_one_add_div_le [IsFiniteMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : IsLogOptimal P X b) (j : ι) {t : ℝ} (ht : 1 < t) :
    Integrable (fun ω ↦ Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / t)) P ∧
      ∫ ω, Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / t) ∂P ≤ 0 := by
  classical
  set c : ι → ℝ := (1 - t⁻¹) • b + t⁻¹ • Pi.single j 1 with hc
  have hdot (x : ι → ℝ) : c ⬝ᵥ x = (1 - t⁻¹) * (b ⬝ᵥ x) + t⁻¹ * x j := by
    rw [hc, add_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct,
      smul_eq_mul, smul_eq_mul]
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hs : 0 < 1 - t⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ ht)
  have hmem : c ∈ simplex ι := convex_simplex ι hb.isAdmissible.mem_simplex
    (single_mem_simplex j) hs.le (inv_nonneg.2 ht0.le) (sub_add_cancel 1 t⁻¹)
  have hadm : IsAdmissible P X c := hb.isAdmissible.mono hXm hX hmem hs <| by
    filter_upwards [hX] with ω hω
    rw [hdot]
    linarith [mul_nonneg (inv_nonneg.2 ht0.le) (hω j)]
  have heq : (fun ω ↦ Real.log (c ⬝ᵥ X ω / b ⬝ᵥ X ω)) =ᵐ[P]
      fun ω ↦ Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / t) := by
    filter_upwards [hb.isAdmissible.ae_pos] with ω h
    rw [hdot]
    congr 1
    field_simp
    ring
  refine ⟨(hb.isAdmissible.integrable_log_dotProduct_div hX hadm).congr heq, ?_⟩
  rw [← integral_congr_ae heq, hb.isAdmissible.integral_log_dotProduct_div hX hadm]
  linarith [hb.relGrowthRate_le hadm]

/-- At a log-optimal portfolio `b`, for every `n : ℕ` the function
`(n + 2) * log (1 + (X j / b ⬝ᵥ X - 1) / (n + 2)) + 2` has lower integral of its positive part
at most `2`. -/
private lemma lintegral_ofReal_mul_log_add_two_le [IsProbabilityMeasure P]
    (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : IsLogOptimal P X b) (j : ι)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((n : ℝ) + 2) *
      Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2) ∂P ≤ ENNReal.ofReal 2 := by
  have ht : (2 : ℝ) ≤ n + 2 := le_add_of_nonneg_left n.cast_nonneg
  obtain ⟨hi, hle⟩ := integral_log_one_add_div_le hXm hX hb j (t := n + 2) (by linarith)
  have hi' : Integrable (fun ω ↦ ((n : ℝ) + 2) *
      Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2) P :=
    (hi.const_mul _).add (integrable_const 2)
  have hn0 : ∀ᵐ ω ∂P, 0 ≤ ((n : ℝ) + 2) *
      Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2 := by
    filter_upwards [hX, hb.isAdmissible.ae_pos] with ω hω h
    linarith [neg_two_le_mul_log_one_add_div (div_nonneg (hω j) h.le) ht]
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (hi.const_mul _) (integrable_const 2), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  nlinarith

/-- The Kuhn-Tucker inequalities: at a log-optimal portfolio every score is at most `1`. -/
theorem IsLogOptimal.score_le_one [IsProbabilityMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : IsLogOptimal P X b) (j : ι) : score P X b j ≤ 1 := by
  have hpos := hb.isAdmissible.ae_pos
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (((n : ℝ) + 2) *
      Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2)) P :=
    (by fun_prop : Measurable fun x : ι → ℝ ↦ ENNReal.ofReal (((n : ℝ) + 2) *
      Real.log (1 + (x j / b ⬝ᵥ x - 1) / ((n : ℝ) + 2)) + 2)).comp_aemeasurable hXm
  -- The functions of `hmeas` tend to `X j / b ⬝ᵥ X + 1`, so Fatou's lemma bounds its integral.
  have hlim : ∀ᵐ ω ∂P, liminf (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 2) *
      Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2)) atTop =
      ENNReal.ofReal (X ω j / b ⬝ᵥ X ω) + 1 := by
    filter_upwards [hX, hpos] with ω hω h
    have hz : 0 ≤ X ω j / b ⬝ᵥ X ω := div_nonneg (hω j) h.le
    have he : X ω j / b ⬝ᵥ X ω + 1 = X ω j / b ⬝ᵥ X ω - 1 + 2 := by ring
    refine Tendsto.liminf_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hz zero_le_one, he]
    exact ENNReal.tendsto_ofReal (((Real.tendsto_mul_log_one_add_div_atTop _).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).add_const 2)
  have hscore : score P X b j = ∫⁻ ω, ENNReal.ofReal (X ω j / b ⬝ᵥ X ω) ∂P :=
    lintegral_congr_ae <| hpos.mono fun ω h1 ↦ (ENNReal.ofReal_div_of_pos h1).symm
  have hle : score P X b j + 1 ≤ 1 + 1 := by
    calc score P X b j + 1 = ∫⁻ ω, (ENNReal.ofReal (X ω j / b ⬝ᵥ X ω) + 1) ∂P := by
          rw [hscore, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
            mul_one]
      _ = ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 2) *
            Real.log (1 + (X ω j / b ⬝ᵥ X ω - 1) / ((n : ℝ) + 2)) + 2)) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun ω h ↦ h.symm)
      _ ≤ _ := lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal 2 := liminf_le_of_frequently_le' (Frequently.of_forall
          (lintegral_ofReal_mul_log_add_two_le hXm hX hb j))
      _ = 1 + 1 := by rw [ENNReal.ofReal_ofNat, one_add_one_eq_two]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hle

/-- The Kuhn-Tucker equalities: at a log-optimal portfolio `b`, every asset with `0 < b j` has
score `1`. -/
theorem IsLogOptimal.score_eq_one [IsProbabilityMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hb : IsLogOptimal P X b) {j : ι} (hj : 0 < b j) :
    score P X b j = 1 := by
  classical
  have hle := hb.score_le_one hXm hX
  refine le_antisymm (hle j) (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨hb0, hb1⟩ := mem_simplex_iff.1 hb.isAdmissible.mem_simplex
  have hlt' : ∑ i, ENNReal.ofReal (b i) * score P X b i < ∑ i, ENNReal.ofReal (b i) := by
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
    refine ENNReal.add_lt_add_of_lt_of_le (ENNReal.sum_ne_top.2 fun i _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hle i).trans_lt ENNReal.one_lt_top).ne) ?_
      (sum_le_sum fun i _ ↦ mul_le_of_le_one_right' (hle i))
    simpa only [mul_one] using
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hj).ne' ENNReal.ofReal_ne_top).2 hlt
  rw [sum_ofReal_mul_score hXm hX hb0 hb.isAdmissible.ae_pos,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hb0 i, hb1, ENNReal.ofReal_one] at hlt'
  exact lt_irrefl _ hlt'

/-- **The Kuhn-Tucker conditions for log-optimality.** If the price relatives are almost surely
nonnegative and their total is almost surely positive, then `b` is log-optimal if and only if
`b` is a portfolio and every score at `b` is at most `1`; at a log-optimal `b` every asset with
`0 < b j` has score `1`. -/
theorem isLogOptimal_iff_score_le_one [IsProbabilityMeasure P] (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X ω j) (hsum : ∀ᵐ ω ∂P, 0 < ∑ j, X ω j) :
    (IsLogOptimal P X b ↔ b ∈ simplex ι ∧ ∀ j, score P X b j ≤ 1) ∧
      (IsLogOptimal P X b → ∀ j, 0 < b j → score P X b j = 1) :=
  ⟨⟨fun hb ↦ ⟨hb.isAdmissible.mem_simplex, hb.score_le_one hXm hX⟩,
    fun h ↦ isLogOptimal_of_score_le_one hXm hX hsum h.1 h.2⟩,
    fun hb _ hj ↦ hb.score_eq_one hXm hX hj⟩

end TauCeti.Finance
