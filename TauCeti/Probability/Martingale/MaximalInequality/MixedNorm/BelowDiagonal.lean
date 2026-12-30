/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.Submartingale
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.Basic
import TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.Dual

/-!
# Doob's inequality in mixed norms below the diagonal

Let `ℱ` be a filtration indexed by a linear order on a measure space whose measure is σ-finite on
every level, and write `E[· | ℱ i]` for Mathlib's nonnegative conditional expectation
`MeasureTheory.condLExp`. For `1 < p ≤ q < ∞` and a countable family of nonnegative processes,
each `ℱ j`-measurable at every time `j ≤ n` and dominated by its value at the time `n` in set
integrals over the conditioning sets (nonnegative submartingales, and the norms of Banach-valued
martingales on a cover), this file proves

`‖(∑ₖ (uₖ★) ^ q) ^ (1 / q)‖ₚ ≤ p / (p - 1) ‖(∑ₖ (uₖ,ₙ) ^ q) ^ (1 / q)‖ₚ`,

where `uₖ★ = ⨆ j ≤ n, uₖ,ⱼ` is the running maximum, over countably many times `j ≤ n`. The constant
is that of the scalar Doob inequality and does not depend on the family, the filtration or the
measure. The measure may be infinite, the past before `n` unbounded, and no integrability is
assumed. The range `1 < q ≤ p` is `TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le`; together the two
give a bound for all `1 < p, q < ∞` with a constant depending only on `p` and `q`
(`TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_max`).

## Main results

* `TauCeti.eLpNorm_sum_iSup_condLExp_rpow_rpow_inv_le_of_le_exponent`: Doob's inequality in
  `Lᵖ(ℓ^q)` for `1 < p ≤ q`, for finitely many coordinates and the maxima over a finite set of
  times of conditional expectations, for any linearly ordered time set.
* `TauCeti.eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent`: the same for the running
  maxima `⨆ j ≤ n, E[g k | ℱ j]` of a countable family.
* `TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent`: the same for processes dominated
  by their values at time `n` in set integrals.
* `TauCeti.eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le_of_le_exponent`: the same for real
  submartingales on a cover, through their positive parts.
* `TauCeti.eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le_of_le_exponent`: the same for the norms of
  Banach-valued martingales on a cover.
* `TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_max`,
  `TauCeti.eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le_max`: both ranges together, for
  `1 < p, q < ∞`, for processes dominated by their values at time `n` and for real submartingales
  on a cover.

## Implementation notes

The proof is by duality with the dual Doob inequality in mixed norms
`TauCeti.eLpNorm_sum_sum_condLExp_rpow_rpow_inv_le` of
`TauCeti.Probability.Martingale.MaximalInequality.MixedNorm.Dual`. On a finite set of times write
`Nₖ = ⨆ᵢ E[gₖ | ℱ i]`, `N = (∑ₖ Nₖ ^ q) ^ (1 / q)` and `G = (∑ₖ gₖ ^ q) ^ (1 / q)`. If `‖G‖ₚ` is
infinite there is nothing to prove. Otherwise scalar Doob in each coordinate makes `‖N‖ₚ` finite,
so `N` is finite almost everywhere, and the following identities hold almost everywhere.
Splitting a test function `φₖ` among the times at which the maximum `Nₖ` is attained (ties
broken by an arbitrary ranking) linearizes the maximum, and self-adjointness of `E[· | ℱ i]`
moves the conditional expectations onto the pieces `aₖᵢ` of `φₖ`:
`∫ ∑ₖ φₖ Nₖ = ∫ ∑ₖ gₖ ∑ᵢ E[aₖᵢ | ℱ i]`. This is the scalar
pairing `TauCeti.MeasureTheory.exists_sum_eq_lintegral_sum_condLExp_mul_eq`, built on
`TauCeti.firstMaxSet` and used in the same way in the sharpness proof
`TauCeti.exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp`, applied in each coordinate. The test
functions are `φₖ = N ^ (p - 1) wₖ` for the weights `wₖ` that norm `(Nₖ)ₖ` in `ℓ^q`
(`ENNReal.sum_mul_rpow_sub_one_mul_inv_eq`), so `∑ₖ φₖ Nₖ = N ^ p` and the `ℓ^{q'}` norm of
`(φₖ)ₖ` is at most `N ^ (p - 1)`, with `q' = q / (q - 1)` and `p' = p / (p - 1)`
(`ENNReal.sum_rpow_mul_mul_eq`, `ENNReal.sum_rpow_mul_rpow_le`). Hölder's
inequality and the dual inequality at `q' ≤ p'` then bound `∫ N ^ p` by `p' ‖G‖ₚ ‖N‖ₚ ^ (p - 1)`,
and the finite factor `‖N‖ₚ ^ (p - 1)` cancels. Monotone convergence passes to countable families
and an unbounded past.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} [SigmaFiniteFiltration μ ℱ]

/-- For `1 < p` and `1 ≤ q`, scalar Doob in each coordinate shows that
`N = (∑ₖ (⨆ᵢ E[g k | ℱ i]) ^ q) ^ (1 / q)` has finite `Lᵖ` seminorm when
`G = (∑ₖ g k ^ q) ^ (1 / q)` has. -/
private theorem eLpNorm_sum_iSup_condLExp_rpow_rpow_inv_ne_top {t : Finset κ}
    {s : Finset ι} {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hq : 1 ≤ q)
    (hG : eLpNorm (fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≠ ∞) :
    eLpNorm (fun ω ↦ (∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≠
      ∞ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set Nk : κ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ i ∈ s, μ⁻[g k | ℱ i] ω
  have hNk (k : κ) : Measurable (Nk k) :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  -- Each coordinate is controlled by scalar Doob.
  have hNG (k : κ) (hk : k ∈ t) : eLpNorm (Nk k) (ENNReal.ofReal p) μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG)
      ((eLpNorm_iSup_mem_condLExp_le s (hg k hk) hp).trans (mul_le_mul_right
        (eLpNorm_mono_eNorm (hg k hk).aestronglyMeasurable fun ω ↦ ?_) _))
    simp only [eNorm_eq_self]
    calc g k ω = (g k ω ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq0.ne' _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ g j ω ^ q)
          (fun j _ ↦ zero_le) hk) (inv_nonneg.2 hq0.le)
  -- The `ℓ^q` norm is at most the `ℓ¹` norm.
  have hN : Measurable fun ω ↦ (∑ k ∈ t, Nk k ω ^ q) ^ q⁻¹ :=
    (Finset.measurable_sum _ fun k _ ↦ (hNk k).pow_const q).pow_const _
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hNG) ((eLpNorm_mono_eNorm
    hN.aestronglyMeasurable fun ω ↦ ?_).trans (eLpNorm_sum_le (s := t) (f := Nk)
      (ENNReal.one_le_ofReal.2 hp.le)))
  simp only [eNorm_eq_self, Finset.sum_apply]
  refine (ENNReal.rpow_sum_le_sum_rpow t (fun k ↦ Nk k ω ^ q) (inv_pos.2 hq0)
    (inv_le_one_of_one_le₀ hq)).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact ENNReal.rpow_rpow_inv hq0.ne' _

/-- Linearizing the maxima at maximizing times (ties broken arbitrarily) and moving the conditional
expectations onto the test functions: for measurable `ψ k` there are measurable `a k i` with
`∑ᵢ a k i = ψ k` and `∫ ∑ₖ ψ k ⨆ᵢ E[g k | ℱ i] = ∫ ∑ₖ g k ∑ᵢ E[a k i | ℱ i]`. This is the
scalar pairing `TauCeti.MeasureTheory.exists_sum_eq_lintegral_sum_condLExp_mul_eq` in each
coordinate. -/
private theorem exists_lintegral_sum_mul_iSup_condLExp_eq {t : Finset κ} {s : Finset ι}
    (hs : s.Nonempty) {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ)
    {ψ : κ → Ω → ℝ≥0∞} (hψ : ∀ k, Measurable (ψ k)) :
    ∃ a : κ → ι → Ω → ℝ≥0∞, (∀ k ∈ t, ∀ i, Measurable (a k i)) ∧
      (∀ k ∈ t, (fun ω ↦ ∑ i ∈ s, a k i ω) = ψ k) ∧
      ∫⁻ ω, ∑ k ∈ t, ψ k ω * ⨆ i ∈ s, μ⁻[g k | ℱ i] ω ∂μ =
        ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ := by
  choose! a ha hsum hpair using fun k (hk : k ∈ t) ↦
    MeasureTheory.exists_sum_eq_lintegral_sum_condLExp_mul_eq (fun i _ ↦ ℱ.le i)
      (fun i _ ↦ inferInstance) hs (hg k hk) (hψ k)
  refine ⟨a, ha, hsum, ?_⟩
  have hN (k : κ) : Measurable fun ω ↦ ⨆ i ∈ s, μ⁻[g k | ℱ i] ω :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  rw [lintegral_finsetSum' _ fun k _ ↦ (hψ k).aemeasurable.fun_mul (hN k).aemeasurable,
    lintegral_finsetSum' _ fun k hk ↦ (hg k hk).fun_mul (Finset.measurable_sum _
      fun i _ ↦ measurable_condLExp' _ _ _).aemeasurable]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← hpair k hk]
  simp_rw [mul_comm (g k _)]

/-- Hölder's inequality and the dual Doob inequality at the conjugate exponents
`q / (q - 1) ≤ p / (p - 1)` bound the pairing of the `g k` with the sums `∑ᵢ E[a k i | ℱ i]`. -/
private theorem lintegral_sum_mul_sum_condLExp_le {t : Finset κ} {s : Finset ι}
    {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {a : κ → ι → Ω → ℝ≥0∞}
    (ha : ∀ k ∈ t, ∀ i ∈ s, AEMeasurable (a k i) μ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ ≤
      (∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ) ^ (1 / p) *
        (ENNReal.ofReal (p / (p - 1)) ^ (p / (p - 1)) * ∫⁻ ω,
          (∑ k ∈ t, (∑ i ∈ s, a k i ω) ^ (q / (q - 1))) ^ (p / (p - 1) / (q / (q - 1))) ∂μ) ^
            (1 / (p / (p - 1))) := by
  have hq : 1 < q := hp.trans_le hpq
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hpp' : p.HolderConjugate p' := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqq' : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hq'p' : q' ≤ p' := by
    rw [div_le_div_iff₀ hqq'.sub_one_pos hpp'.sub_one_pos]
    nlinarith
  set A : κ → Ω → ℝ≥0∞ := fun k ω ↦ ∑ i ∈ s, μ⁻[a k i | ℱ i] ω
  have hG : AEMeasurable (fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) μ :=
    (Finset.aemeasurable_fun_sum _ fun k hk ↦ (hg k hk).pow_const q).pow_const _
  set Aq : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, A k ω ^ q') ^ (1 / q')
  have hAq : Measurable Aq := (Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _
    fun i _ ↦ measurable_condLExp' _ _ _).pow_const _).pow_const _
  have hdual := lintegral_sum_sum_condLExp_rpow_rpow_le (μ := μ) (ℱ := ℱ) (t := t) (s := s)
    (g := a) ha hqq'.symm.lt.le ((one_le_div hqq'.symm.pos).2 hq'p')
  rw [mul_div_cancel₀ _ hqq'.symm.ne_zero] at hdual
  calc ∫⁻ ω, ∑ k ∈ t, g k ω * A k ω ∂μ
      ≤ ∫⁻ ω, ((fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) * Aq) ω ∂μ := lintegral_mono fun ω ↦ by
        simpa only [Pi.mul_apply, Aq, one_div] using
          ENNReal.inner_le_Lp_mul_Lq t (fun k ↦ g k ω) (fun k ↦ A k ω) hqq'
    _ ≤ (∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ) ^ (1 / p) *
          (∫⁻ ω, Aq ω ^ p' ∂μ) ^ (1 / p') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpp' hG hAq.aemeasurable
    _ ≤ _ := by
        gcongr
        calc ∫⁻ ω, Aq ω ^ p' ∂μ = ∫⁻ ω, (∑ k ∈ t, A k ω ^ q') ^ (p' / q') ∂μ :=
              lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
          _ ≤ _ := hdual

/-- The duality step of Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal: where
`N = (∑ₖ (⨆ᵢ E[g k | ℱ i]) ^ q) ^ (1 / q)` is finite almost everywhere,
`∫ N ^ p ≤ p' ‖G‖ₚ (∫ N ^ p) ^ (1 - 1 / p)` with `G = (∑ₖ g k ^ q) ^ (1 / q)`. -/
private theorem lintegral_rpow_sum_iSup_condLExp_rpow_le_mul {t : Finset κ} {s : Finset ι}
    (hs : s.Nonempty) {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q)
    (hfin : ∀ᵐ ω ∂μ, ∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q ≠ ∞) :
    ∫⁻ ω, ((∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ) ^ p⁻¹ *
        (∫⁻ ω, ((∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p ∂μ) ^ (1 - p⁻¹) := by
  have hq : 1 < q := hp.trans_le hpq
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hpp' : p.HolderConjugate p' := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  set Nk : κ → Ω → ℝ≥0∞ := fun k ω ↦ ⨆ i ∈ s, μ⁻[g k | ℱ i] ω
  set N : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, Nk k ω ^ q) ^ q⁻¹
  set I := ∫⁻ ω, N ω ^ p ∂μ
  set J := ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ
  have hNk (k : κ) : Measurable (Nk k) :=
    Measurable.biSup _ s.countable_toSet fun i _ ↦ measurable_condLExp' _ _ _
  have hS : Measurable fun ω ↦ ∑ k ∈ t, Nk k ω ^ q :=
    Finset.measurable_sum _ fun k _ ↦ (hNk k).pow_const q
  -- Test against `φₖ = N ^ (p - 1) wₖ`, for the weights `wₖ` that norm `(Nₖ)ₖ` in `ℓ^q`.
  obtain ⟨a, ha, hsum, heq⟩ := exists_lintegral_sum_mul_iSup_condLExp_eq (ℱ := ℱ) hs hg
    (ψ := fun k ω ↦ N ω ^ (p - 1) * (Nk k ω ^ (q - 1) * ((∑ j ∈ t, Nk j ω ^ q) ^ (1 / q'))⁻¹))
    fun k ↦ ((hS.pow_const _).pow_const _).mul
      (((hNk k).pow_const _).mul ((hS.pow_const _).inv))
  calc I ≤ ∫⁻ ω, ∑ k ∈ t, N ω ^ (p - 1) *
        (Nk k ω ^ (q - 1) * ((∑ j ∈ t, Nk j ω ^ q) ^ (1 / q'))⁻¹) * Nk k ω ∂μ :=
        lintegral_mono_ae (hfin.mono fun ω hω ↦
          (ENNReal.sum_rpow_mul_mul_eq t (Nk · ω) hp.le hq hω).ge)
    _ = ∫⁻ ω, ∑ k ∈ t, g k ω * ∑ i ∈ s, μ⁻[a k i | ℱ i] ω ∂μ := heq
    _ ≤ J ^ (1 / p) * (ENNReal.ofReal p' ^ p' *
          ∫⁻ ω, (∑ k ∈ t, (∑ i ∈ s, a k i ω) ^ q') ^ (p' / q') ∂μ) ^ (1 / p') :=
        lintegral_sum_mul_sum_condLExp_le hg (fun k hk i _ ↦ (ha k hk i).aemeasurable) hp hpq
    _ ≤ J ^ (1 / p) * (ENNReal.ofReal p' ^ p' * I) ^ (1 / p') := by
        gcongr
        refine lintegral_mono fun ω ↦ ?_
        rw [Finset.sum_congr rfl fun k hk ↦ by rw [congrFun (hsum k hk) ω]]
        exact ENNReal.sum_rpow_mul_rpow_le t (Nk · ω) hp hq
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpp'.symm.ne_zero, ENNReal.rpow_one, one_div, one_div,
          hpp'.one_sub_inv]
        ring

/-- Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal, for finitely many coordinates and a finite
set of times, in integrated form. -/
private theorem lintegral_rpow_sum_iSup_condLExp_rpow_le {t : Finset κ}
    {s : Finset ι} {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    ∫⁻ ω, ((∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0),
      ENNReal.zero_rpow_of_pos hp0]
  set N : Ω → ℝ≥0∞ := fun ω ↦ (∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹
  set I := ∫⁻ ω, N ω ^ p ∂μ with hI_eq
  set J := ∫⁻ ω, ((∑ k ∈ t, g k ω ^ q) ^ q⁻¹) ^ p ∂μ
  have hS : Measurable fun ω ↦ ∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q :=
    Finset.measurable_sum _ fun k _ ↦ (Measurable.biSup _ s.countable_toSet fun i _ ↦
      measurable_condLExp' _ _ _).pow_const q
  rcases eq_or_ne J ∞ with hJ | hJ
  · rw [hJ, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos hp0
      (by linarith))) ENNReal.ofReal_ne_top).ne']
    exact le_top
  -- Scalar Doob makes `I` finite, so `N` is finite almost everywhere.
  have hI : I ≠ ∞ := by
    rw [hI_eq, lintegral_rpow_eq_eLpNorm_ofReal_rpow (f := N) (hS.pow_const _).aemeasurable hp0]
    refine ENNReal.rpow_ne_top_of_nonneg hp0.le
      (eLpNorm_sum_iSup_condLExp_rpow_rpow_inv_ne_top hg hp (hp.le.trans hpq)
        fun h ↦ hJ ?_)
    exact (lintegral_rpow_eq_eLpNorm_ofReal_rpow ((Finset.aemeasurable_fun_sum _ fun k hk ↦
      (hg k hk).pow_const q).pow_const _) hp0).trans (by rw [h, ENNReal.top_rpow_of_pos hp0])
  have hfin : ∀ᵐ ω ∂μ, ∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q ≠ ∞ := by
    filter_upwards [ae_lt_top ((hS.pow_const _).pow_const p) hI] with ω hω htop
    simp only [htop, ENNReal.top_rpow_of_pos (inv_pos.2 hq0), ENNReal.top_rpow_of_pos hp0,
      lt_self_iff_false] at hω
  -- Cancel the finite factor `I ^ (1 - 1 / p)`.
  refine (ENNReal.le_rpow_of_le_mul_rpow_one_sub_inv hp0 hI
    (lintegral_rpow_sum_iSup_condLExp_rpow_le_mul hs hg hp hpq hfin)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` below the diagonal, over finite sets.** For
`1 < p ≤ q < ∞` and finitely many nonnegative functions `g k`, the `Lᵖ` seminorm of the `ℓ^q` norm
of the maxima `⨆ i ∈ s, E[g k | ℱ i]` over a finite set `s` of times is at most `p / (p - 1)` times
that of the `ℓ^q` norm of the `g k`, on a σ-finite filtration. The time set need not be countable,
the measure may be infinite and no integrability is assumed. -/
theorem eLpNorm_sum_iSup_condLExp_rpow_rpow_inv_le_of_le_exponent {t : Finset κ}
    {s : Finset ι} {g : κ → Ω → ℝ≥0∞} (hg : ∀ k ∈ t, AEMeasurable (g k) μ) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑ k ∈ t, (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑ k ∈ t, g k ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le hc ENNReal.ofReal_ne_top
    ((Finset.measurable_sum _ fun k _ ↦ (Measurable.biSup _ s.countable_toSet fun i _ ↦
      measurable_condLExp' _ _ _).pow_const q).pow_const _).aestronglyMeasurable ?_
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.ofReal_rpow_of_nonneg hc hp0.le]
  exact lintegral_rpow_sum_iSup_condLExp_rpow_le hg hp hpq

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` below the diagonal, for conditional
expectations.** For `1 < p ≤ q < ∞` and a countable family of nonnegative functions `g k`, the
`Lᵖ` seminorm of the `ℓ^q` norm of the running maxima `⨆ j ≤ n, E[g k | ℱ j]` is at most
`p / (p - 1)` times that of the `ℓ^q` norm of the `g k`, on a σ-finite filtration indexed by a
linear order with countably many times `j ≤ n`. The measure may be infinite, the past before `n`
unbounded, and no integrability is assumed. -/
theorem eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent [Countable κ]
    {g : κ → Ω → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) (n : ι) [Countable (Iic n)]
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' k, g k ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hc : 0 ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
  -- The value on finitely many coordinates and the times of a finite set up to `n`.
  set F : Finset κ × Finset (Iic n) → Ω → ℝ≥0∞ := fun ts ω ↦
    ((∑ k ∈ ts.1, (⨆ i ∈ ts.2, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p
  have hmono (k : κ) (ω : Ω) :
      Monotone fun s : Finset (Iic n) ↦ (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q :=
    fun s s' h ↦ ENNReal.rpow_le_rpow (biSup_mono fun _ ↦ Finset.mem_of_subset h) hq0.le
  have hFm (ts : Finset κ × Finset (Iic n)) : Measurable (F ts) :=
    ((Finset.measurable_sum _ fun k _ ↦ (Measurable.biSup _ (Finset.countable_toSet _)
      fun i _ ↦ measurable_condLExp' _ _ _).pow_const q).pow_const _).pow_const _
  have hFmono : Monotone F := fun ts ts' h ω ↦ by
    refine ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hq0.le)) hp0.le
    exact (Finset.sum_le_sum fun k _ ↦ hmono k ω h.2).trans
      (Finset.sum_le_sum_of_subset h.1)
  have hwin (k : κ) (ω : Ω) : ⨆ j ≤ n, μ⁻[g k | ℱ j] ω =
      ⨆ s : Finset (Iic n), ⨆ i ∈ s, μ⁻[g k | ℱ i] ω := by
    rw [← iSup_eq_iSup_finset fun i : Iic n ↦ μ⁻[g k | ℱ i] ω]
    simp only [iSup_subtype, mem_Iic]
  have hsup (ω : Ω) : ((∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) ^ p = ⨆ ts, F ts ω := by
    calc ((∑' k, (⨆ j ≤ n, μ⁻[g k | ℱ j] ω) ^ q) ^ q⁻¹) ^ p
        = ((⨆ T : Finset κ, ∑ k ∈ T,
            ⨆ s : Finset (Iic n), (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p := by
          simp_rw [hwin, ENNReal.iSup_rpow_of_pos hq0]
          rw [tsum_eq_iSup_sum]
      _ = ((⨆ T : Finset κ, ⨆ s : Finset (Iic n), ∑ k ∈ T,
            (⨆ i ∈ s, μ⁻[g k | ℱ i] ω) ^ q) ^ q⁻¹) ^ p := by
          congr 2
          exact iSup_congr fun T ↦ ENNReal.finsetSum_iSup_of_monotone fun k ↦ hmono k ω
      _ = ⨆ T : Finset κ, ⨆ s : Finset (Iic n), F (T, s) ω := by
          simp only [ENNReal.iSup_rpow_of_pos (inv_pos.2 hq0), ENNReal.iSup_rpow_of_pos hp0, F]
      _ = ⨆ ts, F ts ω := (iSup_prod (f := fun ts ↦ F ts ω)).symm
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le hc ENNReal.ofReal_ne_top
    ((Measurable.tsum fun k ↦ (Measurable.biSup (Iic n) (to_countable _) fun j _ ↦
      measurable_condLExp' _ _ _).pow_const q).pow_const _).aestronglyMeasurable ?_
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  rw [lintegral_congr hsup, lintegral_iSup_directed (fun ts ↦ (hFm ts).aemeasurable)
    fun a b ↦ ⟨(a.1 ∪ b.1, a.2 ∪ b.2), hFmono ⟨Finset.subset_union_left,
      Finset.subset_union_left⟩, hFmono ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩,
    ← ENNReal.ofReal_rpow_of_nonneg hc hp0.le]
  refine iSup_le fun ts ↦ ?_
  have h := lintegral_rpow_sum_iSup_condLExp_rpow_le (ℱ := ℱ) (t := ts.1)
    (s := ts.2.image Subtype.val) (fun k _ ↦ hg k) hp hpq
  simp only [Finset.iSup_finset_image] at h
  refine h.trans (mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _)
  exact ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (sum_le_tsum _)
    (inv_nonneg.2 hq0.le)) hp0.le

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` below the diagonal.** Let `(u i)` be a countable
family of processes with values in `[0, ∞]`, each measurable at every time `j ≤ n` and dominated
by its value at `n` in set integrals over the conditioning sets of time `j`, on a σ-finite
filtration indexed by a linear order with countably many times `j ≤ n`. For `1 < p ≤ q < ∞`, the
`Lᵖ` seminorm of the `ℓ^q` norm of the running maxima up to `n` is at most `p / (p - 1)` times the
`Lᵖ` seminorm of the `ℓ^q` norm of the values at `n`. The constant does not depend on the family,
the measure may be infinite and the past before `n` unbounded. The range `q ≤ p` is
`TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le`, with the same hypotheses. -/
theorem eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent [Countable κ] {n : ι}
    [Countable (Iic n)] {u : κ → ι → Ω → ℝ≥0∞} (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, u i j ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' i, u i n ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  have hq0 : 0 < q := (zero_lt_one.trans hp).trans_le hpq
  -- Each value before `n` lies below the conditional expectation of the value at `n`.
  have hle : ∀ᵐ ω ∂μ, ∀ i, ∀ j : Iic n, u i j ω ≤ μ⁻[u i n | ℱ j] ω :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (MeasureTheory.ae_le_condLExp_iff_forall_setLIntegral_le (ℱ.le j)
        (hu i j j.property)).2 (hsub i j j.property)
  refine (eLpNorm_mono_eNorm_ae ((Measurable.tsum fun i ↦ (Measurable.biSup (Iic n)
    (to_countable _) fun j hj ↦ (hu i j hj).mono (ℱ.le j) le_rfl).pow_const q).pow_const
      _).aestronglyMeasurable (hle.mono fun ω hω ↦ ?_)).trans
    (eLpNorm_tsum_biSup_condLExp_rpow_rpow_inv_le_of_le_exponent (ℱ := ℱ)
      (fun i ↦ ((hu i n le_rfl).mono (ℱ.le n) le_rfl).aemeasurable) n hp hpq)
  simp only [eNorm_eq_self]
  exact ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow
    (iSup₂_mono fun j hj ↦ hω i ⟨j, hj⟩) hq0.le) (inv_nonneg.2 hq0.le)

/-- **Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal for submartingales.** For a countable family
of real submartingales on a cover over a σ-finite filtration indexed by a linear order with
countably many times `j ≤ n`, and `1 < p ≤ q < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the
running maxima up to `n` of the positive parts is at most `p / (p - 1)` times the `Lᵖ` seminorm of
the `ℓ^q` norm of the positive parts at time `n`. The range `q ≤ p` is
`TauCeti.eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le`. -/
theorem eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le_of_le_exponent [Countable κ]
    {u : κ → ι → Ω → ℝ} (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (n : ι) [Countable (Iic n)]
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ENNReal.ofReal (u i j ω)) ^ q) ^ q⁻¹)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' i, ENNReal.ofReal (u i n ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent (u := fun i j ω ↦ ENNReal.ofReal (u i j ω))
    (fun i j _ ↦ ((hu i).stronglyAdapted j).measurable.ennreal_ofReal)
    (fun i _ hj _ hs ↦ (hu i).setLIntegral_ofReal_le hj hs) hp hpq

/-- **Doob's inequality in `Lᵖ(ℓ^q)` below the diagonal for Banach-valued martingales.** For a
countable family of martingales on a cover over a σ-finite filtration indexed by a linear order
with countably many times `j ≤ n`, and `1 < p ≤ q < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the
running maxima up to `n` of their norms is at most `p / (p - 1)` times the `Lᵖ` seminorm of the
`ℓ^q` norm of their norms at time `n`. The range `q ≤ p` is
`TauCeti.eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le`. -/
theorem eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le_of_le_exponent [Countable κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : κ → ι → Ω → E}
    (hf : ∀ i, MartingaleOnCover (f i) ℱ μ) (n : ι) [Countable (Iic n)] {p q : ℝ} (hp : 1 < p)
    (hpq : p ≤ q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ‖f i j ω‖ₑ) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω ↦ (∑' i, ‖f i n ω‖ₑ ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent
    (fun i j _ ↦ ((hf i).stronglyAdapted j).eNorm)
    (fun i _ hj _ hs ↦ (hf i).setLIntegral_eNorm_le hj hs) hp hpq

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)` for all finite exponents.** Let `(u i)` be a
countable family of processes with values in `[0, ∞]`, each measurable at every time `j ≤ n` and
dominated by its value at `n` in set integrals over the conditioning sets of time `j`, on a
σ-finite filtration indexed by a linear order with countably many times `j ≤ n`. For
`1 < p, q < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the running maxima up to `n` is at most
`max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))` times that of the `ℓ^q` norm of the values at
`n`. The constant depends only on `p` and `q`; the two terms are the constants of
`TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent` (`p ≤ q`) and
`TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le` (`q ≤ p`). -/
theorem eLpNorm_tsum_biSup_rpow_rpow_inv_le_max [Countable κ] {n : ι}
    [Countable (Iic n)] {u : κ → ι → Ω → ℝ≥0∞} (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, u i j ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1)) (q / (q - 1) * (p / q) ^ q⁻¹)) *
        eLpNorm (fun ω ↦ (∑' i, u i n ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  rcases le_total p q with hpq | hqp
  · refine (eLpNorm_tsum_biSup_rpow_rpow_inv_le_of_le_exponent hu hsub hp hpq).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (eLpNorm_tsum_biSup_rpow_rpow_inv_le hu hsub hq hqp).trans ?_
    gcongr
    exact le_max_right _ _

/-- **Doob's inequality in `Lᵖ(ℓ^q)` for submartingales, for all finite exponents.** For a countable
family of real submartingales on a cover over a σ-finite filtration indexed by a linear order
with countably many times `j ≤ n`, and `1 < p, q < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the
running maxima up to `n` of the positive parts is at most
`max (p / (p - 1)) (q / (q - 1) · (p / q) ^ (1 / q))` times that of the `ℓ^q` norm of the positive
parts at time `n`. The constant depends only on `p` and `q`. For nonnegative submartingales the
positive parts are the submartingales themselves. -/
theorem eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le_max [Countable κ]
    {u : κ → ι → Ω → ℝ} (hu : ∀ i, SubmartingaleOnCover (u i) ℱ μ) (n : ι) [Countable (Iic n)]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ENNReal.ofReal (u i j ω)) ^ q) ^ q⁻¹)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (p / (p - 1)) (q / (q - 1) * (p / q) ^ q⁻¹)) *
        eLpNorm (fun ω ↦ (∑' i, ENNReal.ofReal (u i n ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le_max (u := fun i j ω ↦ ENNReal.ofReal (u i j ω))
    (fun i j _ ↦ ((hu i).stronglyAdapted j).measurable.ennreal_ofReal)
    (fun i _ hj _ hs ↦ (hu i).setLIntegral_ofReal_le hj hs) hp hq

end TauCeti
