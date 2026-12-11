/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.Probability.Process.JohnNirenberg.Centered
public import TauCeti.Probability.Process.JohnNirenberg.Inequality
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average.PowerMean

/-!
# The terminal conditional oscillation and martingale BMO

Let `ℱ` be a filtration indexed by `ℤ`, `f : ℤ → Ω → E` a sequence and `g : Ω → E` a function,
thought of as the terminal value of `f`. The **terminal conditional `p`-oscillation**
`TauCeti.terminalConditionalOscillation μ ℱ f g p` is the supremum, over times `n` and
`ℱₙ`-measurable sets `A` of positive finite measure, of the `p`-th power mean
`(⨍_A ‖g - fₙ‖ ^ p) ^ (1 / p)`. When `fₙ` is a conditional expectation of `g` given `ℱₙ`, this is
the martingale `BMO_p` norm of `g`: on an `ℱₙ`-measurable set it measures the oscillation of `g`
about its conditional expectation. On the dyadic filtration of a cube it is the supremum of the mean
`p`-oscillations `(⨍_D ‖g - g_D‖ ^ p) ^ (1 / p)` over dyadic subcubes `D`, so it is at most the
Euclidean `BMO_p` seminorm of `g`.

The terminal oscillation increases with the exponent
(`TauCeti.terminalConditionalOscillation_le_terminalConditionalOscillation_of_exponent_le`). This
file proves the converse on regular filtrations, the John–Nirenberg inequality for martingale
`BMO`. Suppose that every `ℱₖ`-measurable set `A` of positive finite measure lies in an
`ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A` (for the dyadic filtration of `ℝᵈ`, `K = 2ᵈ`), that
the levels of `ℱ` are σ-finite, that `f` is strongly adapted and that `fₙ → g` almost everywhere.
Write `κ(p, q) = TauCeti.johnNirenbergFactor p q` for the constant of the John–Nirenberg inequality
for adapted sequences. Then for `p > 0`:

* `T_p ≤ κ(p, q) (1 + K) ^ (1 / q) T_q` for `0 < q ≤ 1`
  (`TauCeti.terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_le_one`);
* `T_p ≤ κ(p, q) K ^ (1 / q) T_q` for `q ≥ 1`, if moreover each `fₙ` is a relative conditional
  expectation of `g` given `ℱₙ`
  (`TauCeti.terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_one_le`).

The proof compares the terminal oscillation with the conditional oscillations of `f`
(`TauCeti.conditionalOscillation`, `TauCeti.maximalConditionalOscillation`), which are linked by
`TauCeti.maximalConditionalOscillation_le_johnNirenbergFactor_mul`:

* if `fₙ → g` almost everywhere, then `‖g - fₙ‖` is at most the running oscillation
  `⨆ m > n, ‖fₘ - fₙ‖`, so the terminal `p`-oscillation is at most the maximal conditional
  `p`-oscillation `B_p` (`TauCeti.terminalConditionalOscillation_le_maximalConditionalOscillation`);
* for `q ≥ 1` and `fₙ` the conditional expectations of `g`, conditional Jensen bounds
  `∫_A ‖fₙ - fₖ‖ ^ q` by `∫_A ‖g - fₖ‖ ^ q` for `A ∈ ℱₖ` and `k < n`, so the centered conditional
  `q`-oscillation is at most `T_q`
  (`TauCeti.centeredConditionalOscillation_le_terminalConditionalOscillation`), and regularity gives
  `A_q ≤ K ^ (1 / q) T_q`
  (`TauCeti.conditionalOscillation_le_mul_terminalConditionalOscillation`);
* for `q ≤ 1`, the subadditivity of `t ↦ t ^ q` splits `‖fₙ - fₖ₋₁‖ ^ q` into
  `‖fₙ - g‖ ^ q + ‖g - fₖ₋₁‖ ^ q`; the first term is controlled on `A` itself and the second on the
  `ℱₖ₋₁`-measurable set `G ⊇ A`, which gives `A_q ≤ (1 + K) ^ (1 / q) T_q` without any martingale
  property (`TauCeti.conditionalOscillation_le_one_add_mul_terminalConditionalOscillation`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Section 3.2, pp. 187–191 and 196–199.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section Seminormed

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {g : Ω → E} {p q : ℝ} {n : ℤ} {A : Set Ω}

/-- The terminal conditional `p`-oscillation of `g` about a sequence `f` indexed by `ℤ`: the
supremum, over times `n` and `ℱₙ`-measurable sets `A` of positive finite measure, of the `p`-th
power mean over `A` of `‖g - fₙ‖`. When each `fₙ` is a conditional expectation of `g` given `ℱₙ`,
this is the martingale `BMO_p` norm of `g`. -/
noncomputable def terminalConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (g : Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℤ) (A : Set Ω) (_ : MeasurableSet[F n] A) (_ : 0 < μ A) (_ : μ A < ∞),
    (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The terminal conditional oscillation is at most `c` exactly when every test of it is. -/
theorem terminalConditionalOscillation_le_iff {c : ℝ≥0∞} :
    terminalConditionalOscillation μ F f g p ≤ c ↔ ∀ (n : ℤ) (A : Set Ω), MeasurableSet[F n] A →
      0 < μ A → μ A < ∞ → (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [terminalConditionalOscillation, iSup_le_iff]

/-- Each test of the terminal conditional oscillation is bounded by it. -/
theorem le_terminalConditionalOscillation (hA : MeasurableSet[F n] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) :
    (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ terminalConditionalOscillation μ F f g p :=
  terminalConditionalOscillation_le_iff.1 le_rfl n A hA h₀ h_top

/-- The terminal conditional oscillation increases with the exponent: `T_p ≤ T_r` for
`0 < p ≤ r`, since power means do. -/
theorem terminalConditionalOscillation_le_terminalConditionalOscillation_of_exponent_le {r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) :
    terminalConditionalOscillation μ F f g p ≤ terminalConditionalOscillation μ F f g r :=
  terminalConditionalOscillation_le_iff.2 fun _ _ hA h₀ h_top ↦
    (laverage_rpow_rpow_inv_le_of_exponent_le hp hpr).trans
      (le_terminalConditionalOscillation hA h₀ h_top)

/-- A test of the terminal conditional `q`-oscillation, written as a set integral: for an
`ℱₙ`-measurable set `A` of finite measure, `∫_A ‖g - fₙ‖^q ≤ T_q^q μ(A)`. -/
theorem setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation (hq : 0 ≤ q)
    (hA : MeasurableSet[F n] A) (hA_top : μ A ≠ ∞) :
    ∫⁻ ω in A, ‖g ω - f n ω‖ₑ ^ q ∂μ ≤ terminalConditionalOscillation μ F f g q ^ q * μ A := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases eq_or_ne (μ A) 0 with h₀ | h₀
  · simp [setLIntegral_measure_zero _ _ h₀, h₀]
  rw [← measure_mul_setLAverage _ hA_top, mul_comm]
  gcongr
  exact (ENNReal.rpow_inv_le_iff hq).1
    (le_terminalConditionalOscillation hA (pos_iff_ne_zero.2 h₀) hA_top.lt_top)

/-- If `fₙ → g` almost everywhere, the terminal conditional `p`-oscillation is at most the maximal
conditional `p`-oscillation `B_p`: the distance `‖g - fₙ‖` is the limit of `‖fₘ - fₙ‖`, which is at
most the running oscillation `⨆ m > n, ‖fₘ - fₙ‖`, and an `ℱₙ`-measurable set is a test of `B_p`
at time `n + 1`. -/
theorem terminalConditionalOscillation_le_maximalConditionalOscillation
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    terminalConditionalOscillation μ F f g p ≤ maximalConditionalOscillation μ F f p := by
  refine terminalConditionalOscillation_le_iff.2 fun n A hA h₀ h_top ↦ ?_
  have h := le_maximalConditionalOscillation (f := f) (p := p)
    (F.mono (le_add_of_nonneg_right zero_le_one) _ hA) h₀ h_top
  rw [add_sub_cancel_right] at h
  refine le_trans ?_ h
  have hle : ∀ᵐ ω ∂μ, ‖g ω - f n ω‖ₑ ≤ ⨆ m ≥ n + 1, ‖f m ω - f n ω‖ₑ := by
    refine hlim.mono fun ω hω ↦ ?_
    refine le_of_tendsto ((hω.sub_const (f n ω)).eNorm) ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    exact le_iSup₂_of_le (f := fun m (_ : m ≥ n + 1) ↦ ‖f m ω - f n ω‖ₑ) k hk le_rfl
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · -- For a negative exponent both powers reverse the order.
    exact ENNReal.rpow_le_rpow_of_nonpos (setLAverage_mono_ae _ <| hle.mono fun ω hω ↦
      ENNReal.rpow_le_rpow_of_nonpos hω hp.le) (inv_lt_zero.2 hp).le
  · simp
  · exact ENNReal.rpow_le_rpow (setLAverage_mono_ae _ <| hle.mono fun ω hω ↦
      ENNReal.rpow_le_rpow hω hp.le) (inv_nonneg.2 hp.le)

/-- **Regular filtrations, exponents at most one.** Suppose that every `ℱₖ`-measurable set `A` of
positive finite measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. For
`0 ≤ q ≤ 1`, the conditional `q`-oscillation of `f` is at most `(1 + K) ^ (1 / q)` times the
terminal conditional `q`-oscillation of `g` about `f`. No relation between `f` and `g` is
needed. -/
theorem conditionalOscillation_le_one_add_mul_terminalConditionalOscillation
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤
      (1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  rcases hq.eq_or_lt with rfl | hq
  · -- For `q = 0` every power mean is `1`.
    simpa using le_terminalConditionalOscillation (f := f) (g := g) (p := 0) hA h₀ h_top
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have hG_top : μ G ≠ ∞ := (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)).ne
  set T := terminalConditionalOscillation μ F f g q
  -- Split the increment at the terminal value; the first part is a test on `A` at time `n`, the
  -- second a test on `G ⊇ A` at time `k - 1`.
  have hsplit : ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      ∫⁻ ω in A, ‖g ω - f n ω‖ₑ ^ q ∂μ + ∫⁻ ω in A, ‖g ω - f (k - 1) ω‖ₑ ^ q ∂μ := by
    have hm : AEMeasurable (fun ω ↦ ‖g ω - f n ω‖ₑ ^ q) (μ.restrict A) :=
      ((hg.sub (hf n)).eNorm.pow_const q).restrict
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow ?_ hq.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1)
    rw [← sub_sub_sub_cancel_left (f (k - 1) ω) (f n ω) (g ω), add_comm]
    exact eNorm_sub_le
  have hint : ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤ (1 + K) * T ^ q * μ A :=
    calc ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ
        ≤ T ^ q * μ A + T ^ q * μ G := hsplit.trans (add_le_add
          (setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation hq.le
            (F.mono hkn _ hA) h_top.ne)
          ((lintegral_mono_set hAG).trans
            (setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation hq.le hG hG_top)))
      _ ≤ T ^ q * μ A + T ^ q * (K * μ A) := by gcongr
      _ = (1 + K) * T ^ q * μ A := by ring
  rw [setLAverage_eq, ← ENNReal.rpow_rpow_inv hq.ne' T,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le)]
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hint) (inv_nonneg.2 hq.le)

/-- **The John–Nirenberg inequality for terminal oscillations, exponents `q ≤ 1`.** Let `f` be
strongly adapted to a filtration indexed by `ℤ` with σ-finite levels, with `fₙ → g` almost
everywhere. Suppose that every `ℱₖ`-measurable set `A` of positive finite measure lies in an
`ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. Then for `p > 0` and `0 < q ≤ 1`, the terminal
conditional oscillations satisfy `T_p ≤ κ(p, q) (1 + K) ^ (1 / q) T_q`, with
`κ(p, q) = TauCeti.johnNirenbergFactor p q`. No martingale property is needed. -/
theorem terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_le_one
    [SigmaFiniteFiltration μ F] (hfa : StronglyAdapted F f)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) (hp : 0 < p) (hq : 0 < q)
    (hq1 : q ≤ 1) :
    terminalConditionalOscillation μ F f g p ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
      (1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  have hfm (n : ℤ) : AEStronglyMeasurable (f n) μ := ((hfa n).mono (F.le n)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae _ hfm hlim
  calc terminalConditionalOscillation μ F f g p
      ≤ maximalConditionalOscillation μ F f p :=
        terminalConditionalOscillation_le_maximalConditionalOscillation hlim
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) * conditionalOscillation μ F f q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul hfa hp hq
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          ((1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q) := by
        gcongr
        exact conditionalOscillation_le_one_add_mul_terminalConditionalOscillation hfm hgm hq.le
          hq1 hK
    _ = _ := (mul_assoc _ _ _).symm

end Seminormed

section Normed

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} {F : Filtration ℤ m} {f : ℤ → Ω → E} {g : Ω → E} {p q : ℝ}

/-- **Martingales generated by a function.** If each `fₙ` is a relative conditional expectation of
`g` given `ℱₙ`, on a filtration with σ-finite levels, then for `q ≥ 1` the centered conditional
`q`-oscillation of `f` is at most the terminal conditional `q`-oscillation of `g` about `f`: for
`k < n` and `A ∈ ℱₖ`, conditional Jensen bounds `∫_A ‖fₙ - fₖ‖ ^ q` by `∫_A ‖g - fₖ‖ ^ q`. -/
theorem centeredConditionalOscillation_le_terminalConditionalOscillation
    [SigmaFiniteFiltration μ F] (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n))
    (hg : ∀ n, SigmaIntegrable (F n) g μ) (hq : 1 ≤ q) :
    centeredConditionalOscillation μ F f q ≤ terminalConditionalOscillation μ F f g q := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  refine le_trans ?_ (le_terminalConditionalOscillation hA h₀ h_top)
  have hkn' : F k ≤ F n := F.mono hkn.le
  -- `fₙ - fₖ` is a relative conditional expectation of `g - fₖ` given `ℱₙ`.
  have hfk : SigmaIntegrable (F n) (f k) μ := (hf k).sigmaIntegrable.mono_measurableSpace hkn'
  have hrel : IsRelativeCondExp (F.le n) μ (g - f k) (f n - f k) :=
    (hf n).sub (hfk.isRelativeCondExp_self ((hf k).aestronglyMeasurable.mono hkn')) (hg n) hfk
  have hint : ∫⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ q ∂μ ≤ ∫⁻ ω in A, ‖g ω - f k ω‖ₑ ^ q ∂μ :=
    hrel.setLIntegral_eNorm_rpow_le
      ((hg n).aestronglyMeasurable.sub ((hf k).aestronglyMeasurable.mono (F.le k)))
      (hkn' _ hA) hq
  rw [setLAverage_eq, setLAverage_eq]
  gcongr

/-- **Regular filtrations, exponents at least one.** Suppose that every `ℱₖ`-measurable set `A` of
positive finite measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`, and that each `fₙ`
is a relative conditional expectation of `g` given `ℱₙ`, on a filtration with σ-finite levels. Then
for `q ≥ 1` the conditional `q`-oscillation of `f` is at most `K ^ (1 / q)` times the terminal
conditional `q`-oscillation of `g` about `f`. -/
theorem conditionalOscillation_le_mul_terminalConditionalOscillation
    [SigmaFiniteFiltration μ F] (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n))
    (hg : ∀ n, SigmaIntegrable (F n) g μ) (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤ (K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q :=
  (conditionalOscillation_le_mul_centeredConditionalOscillation (zero_le_one.trans hq) hK).trans
    (by gcongr; exact centeredConditionalOscillation_le_terminalConditionalOscillation hf hg hq)

/-- **The John–Nirenberg inequality for martingale `BMO`, exponents `q ≥ 1`.** Let `f` be strongly
adapted to a filtration indexed by `ℤ` with σ-finite levels, with each `fₙ` a relative conditional
expectation of `g` given `ℱₙ` and `fₙ → g` almost everywhere. Suppose that every `ℱₖ`-measurable
set `A` of positive finite measure lies in an `ℱₖ₋₁`-measurable set `G` with `μ G ≤ K μ A`. Then
for `p > 0` and `q ≥ 1`, the terminal conditional oscillations satisfy
`T_p ≤ κ(p, q) K ^ (1 / q) T_q`, with `κ(p, q) = TauCeti.johnNirenbergFactor p q`. -/
theorem terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_one_le
    [SigmaFiniteFiltration μ F] (hfa : StronglyAdapted F f)
    (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n)) (hg : ∀ n, SigmaIntegrable (F n) g μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) (hp : 0 < p) (hq : 1 ≤ q) :
    terminalConditionalOscillation μ F f g p ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
      (K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  calc terminalConditionalOscillation μ F f g p
      ≤ maximalConditionalOscillation μ F f p :=
        terminalConditionalOscillation_le_maximalConditionalOscillation hlim
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) * conditionalOscillation μ F f q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul hfa hp
          (zero_lt_one.trans_le hq)
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          ((K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q) := by
        gcongr
        exact conditionalOscillation_le_mul_terminalConditionalOscillation hf hg hq hK
    _ = _ := (mul_assoc _ _ _).symm

end Normed

end TauCeti
