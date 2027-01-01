/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Finance.Portfolio.LogOptimal
public import TauCeti.Probability.Finance.Portfolio.Universal
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Convex.StdSimplex.DotProduct
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Product.Basic
import TauCeti.Probability.Process.Filtration.Draw

/-!
# Asymptotic optimality of log-optimal investment

A market is a sequence `X t : Ω → ι → ℝ` of random vectors of nonnegative price relatives, and a
strategy is a sequence `b t : Ω → ι → ℝ` of random portfolios. The strategy is nonanticipating for
a filtration `ℱ` if every `b t` is `ℱ t`-measurable; the vector `X t` is known at time `t + 1`.

If `bstar` satisfies the Kuhn-Tucker conditions conditionally on `ℱ`, then the wealth of any
nonanticipating strategy divided by the wealth of `bstar` is a nonnegative supermartingale, so no
nonanticipating strategy exceeds `bstar` to first order in the exponent. For independent,
identically distributed price relatives the constant log-optimal portfolio is such a `bstar`.

## Main definitions

* `TauCeti.Finance.wealth b X n`: the wealth of the strategy `b` after `n` periods.
* `TauCeti.Finance.IsCondKuhnTucker P ℱ X bstar`: the conditional Kuhn-Tucker conditions.

## Main statements

* `TauCeti.Finance.IsCondKuhnTucker.supermartingale_wealth_div`: the wealth ratio is a
  supermartingale; `TauCeti.Finance.IsCondKuhnTucker.integral_wealth_div_le_one`: its mean is at
  most `1`.
* `TauCeti.Finance.IsCondKuhnTucker.exists_integrable_ae_tendsto_wealth_div`: the wealth ratio
  converges almost surely to an integrable limit of mean at most `1`.
* `TauCeti.Finance.IsCondKuhnTucker.ae_forall_eventually_wealth_le`: almost surely, for every
  `ε > 0`, the wealth of `b` is at most `exp (ε n)` times the wealth of `bstar` for all large `n`.
* `TauCeti.Finance.IsLogOptimal.ae_forall_eventually_wealth_le`: **Breiman's theorem**, the same
  bound for independent, identically distributed price relatives and a constant log-optimal `bstar`.
* `TauCeti.Finance.IsAdmissible.ae_tendsto_log_wealth_div`: for pairwise independent, identically
  distributed price relatives with `log (∑ j, X 0 j)` integrable, `(1 / n) log` of the wealth of a
  constant admissible portfolio tends almost surely to its growth rate.

## References

* Paul H. Algoet and Thomas M. Cover, *Asymptotic optimality and asymptotic equipartition
  properties of log-optimum investment*, Annals of Probability 16 (1988), no. 2, 876-898,
  doi:10.1214/aop/1176991793. Theorem 5, p. 888, for a strategy that is log-optimal given the past;
  its proof uses only the conditional Kuhn-Tucker conditions, which are the hypothesis here. The
  exponential bound is deduced here from the convergence of the wealth ratio, without Markov's
  inequality. Section 6, equation (41), p. 889, for the growth rate.
* Leo Breiman, *Optimal gambling systems for favorable games*, Proceedings of the Fourth
  Berkeley Symposium on Mathematical Statistics and Probability, vol. 1 (1961), 65-78.
  Theorem 2, p. 72, and Proposition 3 with (2.6), p. 68, for finitely many outcomes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology

namespace TauCeti.Finance

variable {Ω ι : Type*} [Fintype ι]

/-! ### Wealth -/

/-- The wealth after `n` periods of the strategy `b` in the market `X`, from initial wealth `1`:
the product of the returns `b t ω ⬝ᵥ X t ω` over the periods `t < n`. -/
def wealth (b X : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ range n, b t ω ⬝ᵥ X t ω

/-- The wealth of a strategy is the product of its returns. -/
theorem wealth_def (b X : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    wealth b X n ω = ∏ t ∈ range n, b t ω ⬝ᵥ X t ω := (rfl)

/-- Before the first period the wealth is the initial wealth `1`. -/
@[simp]
theorem wealth_zero (b X : ℕ → Ω → ι → ℝ) (ω : Ω) : wealth b X 0 ω = 1 := by
  rw [wealth_def, range_zero, prod_empty]

/-- In period `n` the wealth is multiplied by the return of that period. -/
theorem wealth_succ (b X : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    wealth b X (n + 1) ω = wealth b X n ω * (b n ω ⬝ᵥ X n ω) := by
  rw [wealth_def, wealth_def, prod_range_succ]

/-- The wealth of a constant strategy is the wealth of the constant rebalanced portfolio on the
realized market sequence. -/
theorem wealth_const (b : ι → ℝ) (X : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    wealth (fun _ _ ↦ b) X n ω = crpWealth (X · ω) n b := by
  rw [wealth_def, crpWealth_def]

/-- The ratio of the wealths of two strategies is the product of their return ratios. -/
theorem wealth_div_wealth (b b' X : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) :
    wealth b X n ω / wealth b' X n ω =
      ∏ t ∈ range n, b t ω ⬝ᵥ X t ω / b' t ω ⬝ᵥ X t ω := by
  rw [wealth_def, wealth_def, prod_div_distrib]

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X b bstar : ℕ → Ω → ι → ℝ}

/-- If the returns at `ω` in the periods `t < n` are nonnegative, so is the wealth at `ω`. -/
theorem wealth_nonneg {n : ℕ} {ω : Ω} (h : ∀ t < n, 0 ≤ b t ω ⬝ᵥ X t ω) : 0 ≤ wealth b X n ω := by
  rw [wealth_def]
  exact prod_nonneg fun t ht ↦ h t (mem_range.1 ht)

/-- If the returns at `ω` in the periods `t < n` are positive, so is the wealth at `ω`. -/
theorem wealth_pos {n : ℕ} {ω : Ω} (h : ∀ t < n, 0 < b t ω ⬝ᵥ X t ω) : 0 < wealth b X n ω := by
  rw [wealth_def]
  exact prod_pos fun t ht ↦ h t (mem_range.1 ht)

/-- If every `b t` and every `X t` is `ℱ (t + 1)`-measurable, the wealth is adapted to `ℱ`. -/
theorem stronglyAdapted_wealth (hb : ∀ t, Measurable[ℱ (t + 1)] (b t))
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) : StronglyAdapted ℱ (wealth b X) := by
  rw [funext₂ (wealth_def b X)]
  refine MeasureTheory.stronglyAdapted_prod_range fun t ↦ Measurable.stronglyMeasurable ?_
  have := hb t
  have := hX t
  fun_prop

/-! ### The asymptotic optimality principle -/

/-- The conditional Kuhn-Tucker conditions on a strategy `bstar` in the market `X`, for a
filtration `ℱ`: every return `bstar t ⬝ᵥ X t` is almost surely positive, and every quotient
`X t j / bstar t ⬝ᵥ X t` is integrable with conditional expectation given `ℱ t` at most `1`.
Only `ℱ (t + 1)`-measurability of `bstar t` is required, and `bstar t` need not be a portfolio. -/
structure IsCondKuhnTucker (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X bstar : ℕ → Ω → ι → ℝ) :
    Prop where
  /-- The vector `bstar t` is known at the end of period `t`. -/
  measurable (t : ℕ) : Measurable[ℱ (t + 1)] (bstar t)
  /-- Every return is almost surely positive. -/
  ae_pos (t : ℕ) : ∀ᵐ ω ∂P, 0 < bstar t ω ⬝ᵥ X t ω
  /-- Every quotient `X t j / bstar t ⬝ᵥ X t` is integrable. -/
  integrable (t : ℕ) (j : ι) : Integrable (fun ω ↦ X t ω j / bstar t ω ⬝ᵥ X t ω) P
  /-- The conditional expectation of `X t j / bstar t ⬝ᵥ X t` given `ℱ t` is at most `1`. -/
  condExp_le_one (t : ℕ) (j : ι) : P[fun ω ↦ X t ω j / bstar t ω ⬝ᵥ X t ω | ℱ t] ≤ᵐ[P] 1

namespace IsCondKuhnTucker

/-- If `b t` is `ℱ t`-measurable and almost surely a portfolio, then the return ratio
`b t ⬝ᵥ X t / bstar t ⬝ᵥ X t` is integrable, and its conditional expectation given `ℱ t` is almost
surely at most `1`. -/
private lemma integrable_and_condExp_dotProduct_div_le_one (h : IsCondKuhnTucker P ℱ X bstar)
    {t : ℕ} (hb : Measurable[ℱ t] (b t)) (hbs : ∀ᵐ ω ∂P, b t ω ∈ simplex ι) :
    Integrable (fun ω ↦ b t ω ⬝ᵥ X t ω / bstar t ω ⬝ᵥ X t ω) P ∧
      P[fun ω ↦ b t ω ⬝ᵥ X t ω / bstar t ω ⬝ᵥ X t ω | ℱ t] ≤ᵐ[P] 1 := by
  -- Average the `q j` with the bounded weights `b t j`, and pull these out of the expectation.
  set q : ι → Ω → ℝ := fun j ω ↦ X t ω j / bstar t ω ⬝ᵥ X t ω
  have hsum : (fun ω ↦ b t ω ⬝ᵥ X t ω / bstar t ω ⬝ᵥ X t ω) = ∑ j, (b t · j) * q j := by
    ext ω
    simp only [q, dotProduct, sum_div, mul_div_assoc, Finset.sum_apply, Pi.mul_apply]
  have hbm (j : ι) : StronglyMeasurable[ℱ t] (b t · j) :=
    ((measurable_pi_apply j).comp hb).stronglyMeasurable
  have hint (j : ι) : Integrable ((b t · j) * q j) P :=
    (h.integrable t j).bdd_mul (c := 1) ((hbm j).mono (ℱ.le t)).aestronglyMeasurable <|
      hbs.mono fun ω hω ↦ by
        obtain ⟨h0, h1⟩ := mem_simplex_iff.1 hω
        rw [Real.norm_of_nonneg (h0 j), ← h1]
        exact single_le_sum (fun i _ ↦ h0 i) (mem_univ j)
  rw [hsum]
  refine ⟨integrable_finsetSum' _ fun j _ ↦ hint j, ?_⟩
  have hpull := ae_all_iff.2 fun j ↦
    condExp_mul_of_stronglyMeasurable_left (m := ℱ t) (hbm j) (hint j) (h.integrable t j)
  filter_upwards [condExp_finsetSum (fun j _ ↦ hint j) (ℱ t), hpull, hbs,
    ae_all_iff.2 (h.condExp_le_one t)] with ω h₁ h₂ hω h₃
  obtain ⟨h0, h1⟩ := mem_simplex_iff.1 hω
  rw [h₁, Finset.sum_apply, Pi.one_apply, ← h1]
  refine sum_le_sum fun j _ ↦ ?_
  rw [h₂, Pi.mul_apply]
  exact mul_le_of_le_one_right (h0 j) (h₃ j)

private lemma ae_nonneg_dotProduct_div (h : IsCondKuhnTucker P ℱ X bstar)
    (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j) (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) (t : ℕ) :
    0 ≤ᵐ[P] fun ω ↦ b t ω ⬝ᵥ X t ω / bstar t ω ⬝ᵥ X t ω := by
  filter_upwards [h.ae_pos t, hX0 t, hbs t] with ω h₁ h₂ h₃
  exact div_nonneg (le_dotProduct_of_mem_simplex h₃ h₂) h₁.le

private lemma ae_nonneg_wealth_div (h : IsCondKuhnTucker P ℱ X bstar)
    (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j) (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) (n : ℕ) :
    0 ≤ᵐ[P] fun ω ↦ wealth b X n ω / wealth bstar X n ω := by
  filter_upwards [ae_all_iff.2 (h.ae_nonneg_dotProduct_div hX0 hbs)] with ω hω
  rw [wealth_div_wealth]
  exact prod_nonneg fun t _ ↦ hω t

/-- **The wealth ratio is a supermartingale.** Let `P` be a finite measure, let `X t` be
`ℱ (t + 1)`-measurable and almost surely nonnegative, and let `bstar` satisfy the conditional
Kuhn-Tucker conditions. If every `b t` is `ℱ t`-measurable and almost surely a portfolio, then the
ratio of the wealth of `b` to the wealth of `bstar` is a supermartingale for `ℱ`. -/
theorem supermartingale_wealth_div [IsFiniteMeasure P] (h : IsCondKuhnTucker P ℱ X bstar)
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j)
    (hb : ∀ t, Measurable[ℱ t] (b t)) (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) :
    Supermartingale (fun n ω ↦ wealth b X n ω / wealth bstar X n ω) ℱ P := by
  have hdot : Measurable fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2 := by fun_prop
  have hQ (t : ℕ) := h.integrable_and_condExp_dotProduct_div_le_one (hb t) (hbs t)
  simp only [wealth_div_wealth]
  refine MeasureTheory.supermartingale_prod_range (fun t ↦ ?_) (h.ae_nonneg_dotProduct_div hX0 hbs)
    (fun t ↦ (hQ t).1) fun t ↦ (hQ t).2
  exact ((hdot.comp (((hb t).mono (ℱ.mono t.le_succ) le_rfl).prodMk (hX t))).div
    (hdot.comp ((h.measurable t).prodMk (hX t)))).stronglyMeasurable

/-- Under a probability measure and the hypotheses of `supermartingale_wealth_div`, the ratio of the
wealth of `b` to the wealth of `bstar` has mean at most `1` after every number of periods. -/
theorem integral_wealth_div_le_one [IsProbabilityMeasure P] (h : IsCondKuhnTucker P ℱ X bstar)
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j)
    (hb : ∀ t, Measurable[ℱ t] (b t)) (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) (n : ℕ) :
    ∫ ω, wealth b X n ω / wealth bstar X n ω ∂P ≤ 1 := by
  simpa using (h.supermartingale_wealth_div hX hX0 hb hbs).setIntegral_le n.zero_le
    MeasurableSet.univ

/-- Under a probability measure and the hypotheses of `supermartingale_wealth_div`, the wealth of
`b` over that of `bstar` converges almost surely to an integrable limit of mean at most `1`. -/
theorem exists_integrable_ae_tendsto_wealth_div [IsProbabilityMeasure P]
    (h : IsCondKuhnTucker P ℱ X bstar) (hX : ∀ t, Measurable[ℱ (t + 1)] (X t))
    (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j) (hb : ∀ t, Measurable[ℱ t] (b t))
    (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) : ∃ Y : Ω → ℝ, Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ 1 ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ wealth b X n ω / wealth bstar X n ω) atTop (𝓝 (Y ω)) := by
  simpa using (h.supermartingale_wealth_div hX hX0 hb hbs).exists_integrable_ae_tendsto_of_nonneg
    (h.ae_nonneg_wealth_div hX0 hbs)

/-- **Asymptotic optimality principle.** Under the hypotheses of `supermartingale_wealth_div`,
almost surely, for every `ε > 0`, the wealth of `b` after `n` periods is at most `exp (ε n)` times
the wealth of `bstar` for all large `n`. -/
theorem ae_forall_eventually_wealth_le [IsFiniteMeasure P] (h : IsCondKuhnTucker P ℱ X bstar)
    (hX : ∀ t, Measurable[ℱ (t + 1)] (X t)) (hX0 : ∀ t, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X t ω j)
    (hb : ∀ t, Measurable[ℱ t] (b t)) (hbs : ∀ t, ∀ᵐ ω ∂P, b t ω ∈ simplex ι) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      wealth b X n ω ≤ Real.exp (ε * n) * wealth bstar X n ω := by
  obtain ⟨Y, -, -, hY⟩ := (h.supermartingale_wealth_div hX hX0 hb
    hbs).exists_integrable_ae_tendsto_of_nonneg (h.ae_nonneg_wealth_div hX0 hbs)
  filter_upwards [hY, ae_all_iff.2 h.ae_pos] with ω hω hpos ε hε
  -- The ratio converges, so it is eventually below `Y ω + 1`, and `exp (ε n)` is eventually above.
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (ε * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  filter_upwards [hω.eventually_le_const (lt_add_one _), hexp.eventually_ge_atTop (Y ω + 1)]
    with n h₁ h₂
  exact (div_le_iff₀ (wealth_pos fun t _ ↦ hpos t)).1 (h₁.trans h₂)

end IsCondKuhnTucker

/-! ### Independent, identically distributed price relatives -/

/-- Let `c` be log-optimal for the almost surely nonnegative random vector `Z`. If every `X t` is
measurable, independent of `ℱ t` and distributed as `Z`, then the constant strategy `c` satisfies
the conditional Kuhn-Tucker conditions in the market `X`. -/
theorem IsLogOptimal.isCondKuhnTucker [IsProbabilityMeasure P] {Z : Ω → ι → ℝ} {c : ι → ℝ}
    (hc : IsLogOptimal P Z c) (hZ : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Z ω j) (hX : ∀ t, Measurable (X t))
    (hind : ∀ t, Indep (.comap (X t) inferInstance) (ℱ t) P)
    (hid : ∀ t, IdentDistrib (X t) Z P P) : IsCondKuhnTucker P ℱ X fun _ _ ↦ c := by
  have hZm := (hid 0).aemeasurable_snd
  have hle := hc.score_le_one hZm hZ
  have hne (j : ι) : score P Z c j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle j)
  have hq (j : ι) : Measurable fun x : ι → ℝ ↦ x j / c ⬝ᵥ x := by fun_prop
  refine ⟨fun _ ↦ measurable_const, fun t ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
  · exact (hid t).symm.ae_snd (p := fun x ↦ 0 < c ⬝ᵥ x)
      (measurableSet_lt measurable_const (by fun_prop)) hc.isAdmissible.ae_pos
  · exact ((hid t).comp (hq j)).integrable_iff.2 (integrable_div_dotProduct hZm hZ (hne j))
  · -- By independence the conditional expectation is the score of the asset `j`.
    refine (condExp_indep_eq (hX t).comap_le (ℱ.le t)
      ((hq j).comp (comap_measurable (X t))).stronglyMeasurable (hind t)).trans_le
      (.of_forall fun _ ↦ ?_)
    calc ∫ ω, X t ω j / c ⬝ᵥ X t ω ∂P = ∫ ω, Z ω j / c ⬝ᵥ Z ω ∂P :=
          ((hid t).comp (hq j)).integral_eq
      _ = (score P Z c j).toReal := integral_div_dotProduct hZm hZ (hne j)
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle j)

/-- **Breiman's theorem.** Let the price relatives `X t` be independent and identically distributed,
almost surely nonnegative, and let `c` be log-optimal for `X 0`. Let a competing strategy hold in
period `t` the vector `g t (X 0, …, X (t - 1))`, where `g t` is measurable and this vector is almost
surely a portfolio. Then almost surely, for every `ε > 0` and all large `n`, the wealth of the
competitor after `n` periods is at most `exp (ε n)` times that of the constant strategy `c`. -/
theorem IsLogOptimal.ae_forall_eventually_wealth_le {c : ι → ℝ} (hc : IsLogOptimal P (X 0) c)
    (hind : iIndepFun X P) (hid : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hX0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X 0 ω j) {g : (t : ℕ) → (Fin t → ι → ℝ) → ι → ℝ}
    (hgm : ∀ t, Measurable (g t)) (hg : ∀ t, ∀ᵐ ω ∂P, g t (fun s ↦ X s ω) ∈ simplex ι) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      wealth (fun t ω ↦ g t fun s ↦ X s ω) X n ω ≤
        Real.exp (ε * n) * wealth (fun _ _ ↦ c) X n ω := by
  have := hind.isProbabilityMeasure
  -- Pass to measurable versions `X'`, whose past generates a filtration.
  obtain ⟨X', hX', hXX', hind', -, hid'⟩ := hind.exists_measurable_ae_eq_of_identDistrib hid
  have hid0 (t : ℕ) : IdentDistrib (X' t) (X 0) P P := (hid' t).trans (hid t)
  have hnonneg (t : ℕ) : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X' t ω j := ae_all_iff.2 fun j ↦
    (hid0 t).symm.ae_snd (measurableSet_le measurable_const (measurable_pi_apply j))
      (hX0.mono fun ω h ↦ h j)
  have hall := ae_all_iff.2 hXX'
  have hpast {ω : Ω} (hω : ∀ t, X t ω = X' t ω) (t : ℕ) :
      g t (fun s ↦ X s ω) = g t (fun s ↦ X' s ω) := congrArg (g t) (funext fun s ↦ hω s)
  have hKT := hc.isCondKuhnTucker (ℱ := Probability.drawFiltration X' hX') hX0 hX'
    (fun t ↦ hind'.indep_comap_drawFiltration hX' le_rfl) hid0
  filter_upwards [hall, hKT.ae_forall_eventually_wealth_le (b := fun t ω ↦ g t fun s ↦ X' s ω)
    (fun t ↦ Probability.measurable_drawFiltration hX' t.lt_succ_self) hnonneg
    (fun t ↦ (hgm t).comp (.of_comap_le (Probability.drawFiltration_eq_comap X' hX' t).ge))
    fun t ↦ by filter_upwards [hall, hg t] with ω hω h using hpast hω t ▸ h] with ω hω h
  simpa only [wealth_def, hpast hω, hω] using h

/-- Let the price relatives `X t` be pairwise independent and identically distributed, and let the
return `c ⬝ᵥ X 0` be almost surely nonzero with integrable logarithm. Then almost surely
`(1 / n) log` of the wealth of the constant strategy `c` at time `n` tends to its growth rate. -/
theorem ae_tendsto_log_wealth_div {c : ι → ℝ} (hind : Pairwise fun s t ↦ X s ⟂ᵢ[P] X t)
    (hid : ∀ t, IdentDistrib (X t) (X 0) P P) (hne : ∀ᵐ ω ∂P, c ⬝ᵥ X 0 ω ≠ 0)
    (hlog : Integrable (fun ω ↦ Real.log (c ⬝ᵥ X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (wealth (fun _ _ ↦ c) X n ω) / n) atTop
      (𝓝 (growthRate P (X 0) c)) := by
  have hdot : Measurable fun x : ι → ℝ ↦ c ⬝ᵥ x := by fun_prop
  have hne' (t : ℕ) : ∀ᵐ ω ∂P, c ⬝ᵥ X t ω ≠ 0 :=
    (hid t).symm.ae_snd (hdot (measurableSet_singleton 0).compl) hne
  filter_upwards [ae_all_iff.2 hne', strong_law_ae_real (fun t ω ↦ Real.log (c ⬝ᵥ X t ω)) hlog
    (fun _ _ hij ↦ (hind hij).comp hdot.log hdot.log) fun t ↦ (hid t).comp hdot.log] with ω h₁ h₂
  simpa only [wealth_def, Real.log_prod fun t _ ↦ h₁ t, growthRate_def] using h₂

/-- **Growth rate of a constant portfolio.** Let the price relatives `X t` be pairwise independent
and identically distributed, almost surely nonnegative, with `log (∑ j, X 0 j)` integrable. For
every admissible portfolio `c`, in particular for a log-optimal one, almost surely `(1 / n) log` of
the wealth of the constant strategy `c` after `n` periods tends to the growth rate of `c`. -/
theorem IsAdmissible.ae_tendsto_log_wealth_div {c : ι → ℝ} (hc : IsAdmissible P (X 0) c)
    (hind : Pairwise fun s t ↦ X s ⟂ᵢ[P] X t) (hid : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hX0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X 0 ω j)
    (hlog : Integrable (fun ω ↦ Real.log (∑ j, X 0 ω j)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (wealth (fun _ _ ↦ c) X n ω) / n) atTop
      (𝓝 (growthRate P (X 0) c)) :=
  TauCeti.Finance.ae_tendsto_log_wealth_div hind hid (hc.ae_pos.mono fun _ h ↦ h.ne')
    (hc.integrable_log_dotProduct hX0 hlog)

/-! ### Examples -/

/-- The positivity of the return in the conditional Kuhn-Tucker conditions cannot be dropped. With
price relatives `(0, 1)` the strategy `(1, 0)` satisfies the other conditions, since `x / 0 = 0`,
but its wealth is `0` after the first period, while the strategy `(0, 1)` keeps wealth `1`. -/
example [IsFiniteMeasure P] :
    (∀ (t : ℕ) (j : Fin 2),
      P[fun _ ↦ (![0, 1] : Fin 2 → ℝ) j / ![1, 0] ⬝ᵥ ![0, 1] | ℱ t] ≤ᵐ[P] 1) ∧
    ∀ (ε : ℝ) (n : ℕ) (ω : Ω), Real.exp (ε * ↑(n + 1)) *
      wealth (fun _ _ ↦ ![1, 0]) (fun _ _ ↦ ![0, 1]) (n + 1) ω <
        wealth (fun _ _ ↦ ![0, 1]) (fun _ _ ↦ ![0, 1]) (n + 1) ω :=
  ⟨fun t j ↦ .of_forall fun ω ↦ by simp [condExp_const (ℱ.le t)],
    fun ε n ω ↦ by simp [wealth_def]⟩

section CashAndStock

/-! In the next two examples the first asset is cash, and the second is a stock whose price doubles
with probability `2 / 5` and falls to `3 / 5` of its value with probability `3 / 5`. -/

variable {X : ℕ → Ω → Fin 2 → ℝ} (hX : AEMeasurable (X 0) P)
  (hlaw : P.map (X 0) = ENNReal.ofReal (2 / 5) • Measure.dirac ![1, 2] +
    ENNReal.ofReal (3 / 5) • Measure.dirac ![1, 3 / 5])

include hX hlaw

private lemma ae_of_cashAndStock {p : (Fin 2 → ℝ) → Prop} (h₁ : p ![1, 2]) (h₂ : p ![1, 3 / 5]) :
    ∀ᵐ ω ∂P, p (X 0 ω) := by
  refine ae_of_ae_map hX ?_
  rw [hlaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h₁) _,
    Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h₂) _⟩

/-- The portfolio `(3 / 5, 2 / 5)` is log-optimal. -/
example [IsProbabilityMeasure P] : IsLogOptimal P (X 0) ![3 / 5, 2 / 5] := by
  refine isLogOptimal_of_score_le_one hX
    (ae_of_cashAndStock hX hlaw (p := fun x ↦ ∀ j, 0 ≤ x j) (by norm_num) (by norm_num))
    (ae_of_cashAndStock hX hlaw (p := fun x ↦ 0 < ∑ j, x j) (by norm_num) (by norm_num))
    (mem_simplex_iff.2 ⟨by norm_num [Fin.forall_fin_two], by norm_num⟩) fun j ↦ ?_
  rw [score_def, ← lintegral_map' (f := fun x : Fin 2 → ℝ ↦
    ENNReal.ofReal (x j) / ENNReal.ofReal (![3 / 5, 2 / 5] ⬝ᵥ x))
    (Measurable.aemeasurable (by fun_prop)) hX, hlaw, lintegral_add_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, vec2_dotProduct]
  fin_cases j <;>
    rw [← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_one] <;> norm_num

/-- If the periods are independent with this law, every constant portfolio has an explicit rate. -/
example (hind : iIndepFun X P) (hid : ∀ t, IdentDistrib (X t) (X 0) P P) {c : Fin 2 → ℝ}
    (hc : c ∈ simplex (Fin 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (wealth (fun _ _ ↦ c) X n ω) / n) atTop
      (𝓝 (2 / 5 * Real.log (c 0 + 2 * c 1) + 3 / 5 * Real.log (c 0 + 3 / 5 * c 1))) := by
  obtain ⟨h0, h1⟩ := mem_simplex_iff.1 hc
  rw [Fin.sum_univ_two] at h1
  have hm : Measurable fun x : Fin 2 → ℝ ↦ Real.log (c ⬝ᵥ x) := by fun_prop
  have hi (x : Fin 2 → ℝ) (r : ℝ) : Integrable (fun x ↦ Real.log (c ⬝ᵥ x))
      (ENNReal.ofReal r • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have hint := (integrable_map_measure hm.aestronglyMeasurable hX).1
    (hlaw ▸ (hi _ _).add_measure (hi _ _))
  have hrate : growthRate P (X 0) c =
      2 / 5 * Real.log (c 0 + 2 * c 1) + 3 / 5 * Real.log (c 0 + 3 / 5 * c 1) := by
    rw [growthRate_def, ← integral_map (f := fun x ↦ Real.log (c ⬝ᵥ x)) hX hm.aestronglyMeasurable,
      hlaw, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rw [← hrate]
  refine ae_tendsto_log_wealth_div (fun _ _ hij ↦ hind.indepFun hij) hid
    (ae_of_cashAndStock hX hlaw (p := fun x ↦ c ⬝ᵥ x ≠ 0) ?_ ?_) hint
  all_goals
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    linarith [h0 0, h0 1]

end CashAndStock

end TauCeti.Finance
