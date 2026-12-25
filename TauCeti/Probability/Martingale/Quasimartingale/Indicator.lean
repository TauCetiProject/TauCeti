/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
public import TauCeti.Probability.Process.Alternation
import TauCeti.MeasureTheory.Integral.Bochner.LevelSet
import TauCeti.Order.Interval.Finite
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Process.SimpleProcess.IndicatorGrid
import TauCeti.Probability.Process.SimpleProcess.Map
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# Real quasimartingales and elementary predictable sets

A real quasimartingale is an adapted integrable process `X` for which the mean gains of all
strategies with values in `[-1, 1]` are bounded above at each time. This file proves that it is
enough to bound the mean gains of the strategies that hold one unit of `X` or nothing, that is, the
expectations `E[(1_S ● X)_t] = E[∑_{k < n} 1_{A_k} (X_{s_{k+1}} - X_{s_k})]` over the elementary
predictable sets `S` (`TauCeti.isQuasimartingale_iff_integral_indicator_le`). Their supremum over
`S`, in `[0, ∞]`, is the *variation bound* `TauCeti.variationBound X 𝓕 P t`.

The bound is quantitative: if `E[(1_S ● X)_t] ≤ C` for every `S`, then
`E[(V ● X)_t] ≤ 2 C - E[X_t - X_⊥]` for every simple process `V` with values in `[-1, 1]`
(`TauCeti.SimpleProcess.integral_integral_le_two_mul_sub`). Along a grid adapted to `V`, the
integral of `W = (V + 1) / 2` is a sum of products of weights with values in `[0, 1]` and increments
of `X`. Each weight is an average of indicators of its level sets, up to a small uniform error, so
replacing it by the best of them does not decrease the expectation by more than this error. This
uses neither conditional expectations nor any finiteness of the measure.

The variation bound vanishes at every time exactly for supermartingales, and it is
`E[X_t] - E[X_⊥]` for a submartingale. So real submartingales and supermartingales are
quasimartingales. Applied to grids, the bound on mean gains is the hypothesis of the upcrossing and
maximal inequalities for real processes, so that along a countable set of times almost every path of
a real quasimartingale is bounded up to each time and has finitely many alternations between any two
rational numbers (`TauCeti.IsQuasimartingale.ae_mem_regularitySet`).

## Main definitions

* `TauCeti.variationBound X 𝓕 P t`: the supremum of `E[(1_S ● X)_t]` over the elementary
  predictable sets `S`.

## Main statements

* `TauCeti.isQuasimartingale_iff_integral_indicator_le`,
  `TauCeti.isQuasimartingale_iff_variationBound_ne_top`: the characterizations of real
  quasimartingales by elementary predictable sets.
* `TauCeti.IsQuasimartingale.exists_integral_sum_indicator_sub_le`: the bound on the mean gains of a
  real quasimartingale along grids of times.
* `MeasureTheory.StronglyAdapted.supermartingale_iff_variationBound_eq_zero`: the supermartingales
  are the adapted integrable processes with zero variation bound.
* `MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le`,
  `MeasureTheory.Submartingale.variationBound_eq`: the case of a submartingale.
* `MeasureTheory.Submartingale.isQuasimartingale`,
  `MeasureTheory.Supermartingale.isQuasimartingale`: real submartingales and supermartingales are
  quasimartingales.
* `TauCeti.IsQuasimartingale.ae_mem_regularitySet`: regularity of the paths of a real
  quasimartingale along a countable set of times.

## References

* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§8–9.
* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → ℝ} {P : Measure Ω} {t : ι} {C : ℝ}

/-! ### The variation bound -/

/-- The **variation bound** at time `t` of a real process `X`: the supremum, in `[0, ∞]`, of the
expected elementary integrals `E[(1_S ● X)_t]` over the elementary predictable sets `S`. These are
the mean gains at time `t` of the strategies that hold one unit of `X` or nothing, and trade at
finitely many dates. -/
def variationBound (X : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (t : ι) : ℝ≥0∞ :=
  ⨆ S : ElementaryPredictableSet 𝓕, ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P)

theorem variationBound_def (X : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (t : ι) :
    variationBound X 𝓕 P t = ⨆ S : ElementaryPredictableSet 𝓕,
      ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P) := (rfl)

/-- The variation bound is at most `C ≥ 0` if and only if all the expected elementary integrals of
indicators of elementary predictable sets are at most `C`. -/
theorem variationBound_le_ofReal_iff (hC : 0 ≤ C) :
    variationBound X 𝓕 P t ≤ ENNReal.ofReal C ↔
      ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C := by
  simp only [variationBound, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]

/-- If the variation bound is finite, it bounds the expected elementary integrals of indicators of
elementary predictable sets. -/
theorem integral_indicator_le_toReal_variationBound (h : variationBound X 𝓕 P t ≠ ∞)
    (S : ElementaryPredictableSet 𝓕) :
    ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ (variationBound X 𝓕 P t).toReal :=
  (variationBound_le_ofReal_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h).ge S

/-- The variation bound is finite if and only if the expected elementary integrals of indicators of
elementary predictable sets are bounded above. -/
theorem variationBound_ne_top_iff : variationBound X 𝓕 P t ≠ ∞ ↔
    ∃ C, ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C := by
  refine ⟨fun h ↦ ⟨_, integral_indicator_le_toReal_variationBound h⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    (variationBound_le_ofReal_iff (le_max_right C 0)).2 fun S ↦ (hC S).trans (le_max_left C 0)

/-- The variation bound increases with time. -/
theorem variationBound_mono : Monotone (variationBound X 𝓕 P) := by
  intro s t hst
  by_cases h : variationBound X 𝓕 P t = ∞
  · exact h ▸ le_top
  -- a grid before `s` is a grid before `t`
  have hgrid := ElementaryPredictableSet.forall_integral_integral_indicator_le_iff.1
    (integral_indicator_le_toReal_variationBound h)
  rw [← ENNReal.ofReal_toReal h, variationBound_le_ofReal_iff ENNReal.toReal_nonneg,
    ElementaryPredictableSet.forall_integral_integral_indicator_le_iff]
  exact fun n u A hu hus hA ↦ hgrid n u A hu (hus.trans hst) hA

/-- The variation bound of a sum of integrable processes is at most the sum of their variation
bounds. -/
theorem variationBound_add_le (hX : ∀ s ≤ t, Integrable (X s) P)
    (hY : ∀ s ≤ t, Integrable (Y s) P) :
    variationBound (X + Y) 𝓕 P t ≤ variationBound X 𝓕 P t + variationBound Y 𝓕 P t := by
  refine iSup_le fun S ↦ ?_
  rw [SimpleProcess.integral_add_right, Pi.add_apply,
    integral_add' (SimpleProcess.integrable_integral_apply _ hX)
      (SimpleProcess.integrable_integral_apply _ hY)]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup (fun S : ElementaryPredictableSet 𝓕 ↦
      ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P)) S)
    (le_iSup (fun S : ElementaryPredictableSet 𝓕 ↦
      ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● Y) t ω ∂P)) S))

/-! ### From elementary predictable sets to bounded simple processes -/

/-- If the sums of the integrals of `Z k` over `m k`-measurable sets are at most `C`, then so are
the sums of the integrals of `w k * Z k`, for `m k`-measurable weights `w k` with values in
`[0, 1]`. -/
private theorem sum_integral_mul_le_of_forall_sum_setIntegral_le {m : ℕ → MeasurableSpace Ω}
    {n : ℕ} (hm : ∀ k, m k ≤ mΩ) {Z w : ℕ → Ω → ℝ} (hZ : ∀ k, Integrable (Z k) P)
    (h : ∀ A : ℕ → Set Ω, (∀ k, MeasurableSet[m k] (A k)) →
      ∑ k ∈ range n, ∫ ω in A k, Z k ω ∂P ≤ C)
    (hw : ∀ k < n, Measurable[m k] (w k)) (h0 : ∀ k, 0 ≤ w k) (h1 : ∀ k, w k ≤ 1) :
    ∑ k ∈ range n, ∫ ω, w k ω * Z k ω ∂P ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (n + 1) := by positivity
  have hA (k : ℕ) : ∃ A, MeasurableSet[m k] A ∧
      (k < n → ∫ ω, w k ω * Z k ω ∂P ≤ ∫ ω in A, Z k ω ∂P + ε / (n + 1)) := by
    by_cases hk : k < n
    · obtain ⟨A, hA, hle⟩ := exists_measurableSet_integral_mul_le_setIntegral_add (hm k) (hw k hk)
        (h0 k) (h1 k) (hZ k) hε'
      exact ⟨A, hA, fun _ ↦ hle⟩
    · exact ⟨∅, @MeasurableSet.empty _ (m k), fun h ↦ absurd h hk⟩
  choose A hA hle using hA
  calc ∑ k ∈ range n, ∫ ω, w k ω * Z k ω ∂P
      ≤ ∑ k ∈ range n, (∫ ω in A k, Z k ω ∂P + ε / (n + 1)) :=
        sum_le_sum fun k hk ↦ hle k (mem_range.1 hk)
    _ ≤ C + ε := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        refine add_le_add (h A hA) ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **From indicators to bounded simple processes.** If the expected elementary integrals at time
`t` of the indicators of elementary predictable sets are at most `C`, then the expected elementary
integral at time `t` of a real simple process with values in `[-1, 1]` is at most
`2 C - E[X_t - X_⊥]`. If `C` is the supremum over the sets `S`, this constant is the best possible,
as the processes `V = 2 1_S - 1` show. -/
theorem SimpleProcess.integral_integral_le_two_mul_sub (hX : ∀ s ≤ t, Integrable (X s) P)
    (hC : ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C)
    (V : SimpleProcess ℝ 𝓕) (hV : ∀ s ω, |V s ω| ≤ 1) :
    ∫ ω, (V ● X) t ω ∂P ≤ 2 * C - (∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P) := by
  obtain ⟨n, τ, hτ, hτ0, rfl, havoid⟩ :=
    V.endpoints.exists_strictMonoOn_Iic_forall_notMem_Ioo (bot_le (a := t))
  -- freeze the grid after `n`
  set s : ℕ → ι := fun k ↦ τ (min k n)
  have hsk (k : ℕ) (hk : k ≤ n) : s k = τ k := by simp only [s, min_eq_left hk]
  have hs : Monotone s := fun j k hjk ↦ hτ.monotoneOn (Set.mem_Iic.2 (min_le_right _ _))
    (Set.mem_Iic.2 (min_le_right _ _)) (min_le_min_right n hjk)
  have hsn (k : ℕ) : s k ≤ τ n :=
    hτ.monotoneOn (Set.mem_Iic.2 (min_le_right _ _)) Set.self_mem_Iic (min_le_right _ _)
  let Z (k : ℕ) (ω : Ω) : ℝ := X (s (k + 1)) ω - X (s k) ω
  have hZ (k : ℕ) : Integrable (Z k) P := (hX _ (hsn _)).sub (hX _ (hsn _))
  let w (k : ℕ) (ω : Ω) : ℝ := (V (τ (k + 1)) ω + 1) / 2
  have hw (k : ℕ) (hk : k < n) : Measurable[𝓕 (s k)] (w k) := by
    rw [hsk k hk.le]
    exact ((V.stronglyMeasurable_apply_of_notMem_Ioo (havoid k hk)).measurable.add_const 1
      ).div_const 2
  have hwZ (k : ℕ) (hk : k ∈ range n) : Integrable (fun ω ↦ w k ω * Z k ω) P :=
    (hZ k).bdd_mul (c := 1) ((hw k (mem_range.1 hk)).mono (𝓕.le _) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have h := abs_le.1 (hV (τ (k + 1)) ω)
        exact abs_le.2 ⟨by simp only [w]; linarith, by simp only [w]; linarith⟩)
  have hle : ∑ k ∈ range n, ∫ ω, w k ω * Z k ω ∂P ≤ C := by
    refine sum_integral_mul_le_of_forall_sum_setIntegral_le (fun k ↦ 𝓕.le (s k)) hZ
      (fun A hA ↦ ?_) hw (fun k ω ↦ ?_) fun k ω ↦ ?_
    · have h := ElementaryPredictableSet.forall_integral_integral_indicator_le_iff.1 hC n s A hs
        (hsn n) hA
      rw [integral_finsetSum _ fun k _ ↦ (hZ k).indicator (𝓕.le _ _ (hA k))] at h
      simpa only [integral_indicator (𝓕.le _ _ (hA _))] using h
    · have h := abs_le.1 (hV (τ (k + 1)) ω)
      simp only [w, Pi.zero_apply]; linarith
    · have h := abs_le.1 (hV (τ (k + 1)) ω)
      simp only [w, Pi.one_apply]; linarith
  -- `V = 2 w - 1` on the grid, and the increments of `X` add up to `X t - X ⊥`
  have hVX (ω : Ω) : (V ● X) (τ n) ω =
      2 * ∑ k ∈ range n, w k ω * Z k ω - (X (τ n) ω - X ⊥ ω) := by
    have htel := sum_range_sub (fun k ↦ X (s k) ω) n
    rw [hsk n le_rfl, hsk 0 n.zero_le, hτ0] at htel
    rw [V.integral_apply_eq_sum X hτ.monotoneOn hτ0 havoid, ← htel, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk := mem_range.1 hk
    simp only [Z, w, hsk k hk.le, hsk (k + 1) hk, ContinuousLinearMap.mul_apply']
    ring
  have hXX : Integrable (fun ω ↦ X (τ n) ω - X ⊥ ω) P := (hX _ le_rfl).sub (hX _ bot_le)
  simp only [hVX]
  rw [integral_sub ((integrable_finsetSum _ hwZ).const_mul 2) hXX,
    integral_const_mul, integral_finsetSum _ hwZ, integral_sub (hX _ le_rfl) (hX _ bot_le)]
  linarith

/-! ### The indicator form of real quasimartingales -/

/-- The expected elementary integrals of the indicators of elementary predictable sets against a
real quasimartingale are bounded above at each time. -/
theorem IsQuasimartingale.exists_integral_indicator_le (hX : IsQuasimartingale 𝓕 X P) (t : ι) :
    ∃ C, ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C := by
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  refine ⟨C, fun S ↦ (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_le
    (hC (S.indicator (ContinuousLinearMap.id ℝ ℝ)) fun s ω ↦ ?_)⟩
  · simp [SimpleProcess.integralEval, ElementaryPredictableSet.integral_indicator_apply]
  · rw [S.indicator_apply]
    exact (norm_indicator_le_norm_self _ _).trans ContinuousLinearMap.norm_id_le

/-- An adapted integrable real process is a quasimartingale if, at each time, the expected
elementary integrals of the indicators of elementary predictable sets against it are bounded
above. -/
theorem IsQuasimartingale.of_integral_indicator_le (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P)
    (h : ∀ t, ∃ C, ∀ S : ElementaryPredictableSet 𝓕,
      ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C) :
    IsQuasimartingale 𝓕 X P where
  stronglyAdapted := hX
  integrable := hint
  boundedVariation t := by
    obtain ⟨C, hC⟩ := h t
    refine ⟨2 * C - (∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P), fun V hV ↦ ?_⟩
    -- the dual of `ℝ` is `ℝ`, by evaluation at `1`
    have hVX : (V ●L X) = (V.map (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ● X) := by
      rw [SimpleProcess.integral_map]
      refine congrArg (fun B ↦ (V ●[B] X)) ?_
      ext φ
      simp
    rw [hVX]
    refine SimpleProcess.integral_integral_le_two_mul_sub (fun s _ ↦ hint s) hC _ fun s ω ↦ ?_
    simpa using (V s ω).le_of_opNorm_le (hV s ω) 1

/-- **Indicator form of real quasimartingales.** A real process is a quasimartingale if and only if
it is adapted and integrable, and at each time the expected elementary integrals of the indicators
of elementary predictable sets against it are bounded above. -/
theorem isQuasimartingale_iff_integral_indicator_le :
    IsQuasimartingale 𝓕 X P ↔ StronglyAdapted 𝓕 X ∧ (∀ t, Integrable (X t) P) ∧
      ∀ t, ∃ C, ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C :=
  ⟨fun h ↦ ⟨h.stronglyAdapted, h.integrable, h.exists_integral_indicator_le⟩,
    fun ⟨h, hint, hC⟩ ↦ .of_integral_indicator_le h hint hC⟩

/-- A real process is a quasimartingale if and only if it is adapted and integrable and its
variation bound is finite at each time. -/
theorem isQuasimartingale_iff_variationBound_ne_top :
    IsQuasimartingale 𝓕 X P ↔ StronglyAdapted 𝓕 X ∧ (∀ t, Integrable (X t) P) ∧
      ∀ t, variationBound X 𝓕 P t ≠ ∞ := by
  simp only [isQuasimartingale_iff_integral_indicator_le, variationBound_ne_top_iff]

/-- **A real quasimartingale has bounded mean gains.** At each time `t`, the mean gains of the
strategies that hold one unit of `X` or nothing, along nondecreasing grids of times before `t`, are
bounded above. -/
theorem IsQuasimartingale.exists_integral_sum_indicator_sub_le (hX : IsQuasimartingale 𝓕 X P)
    (t : ι) :
    ∃ C, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → s n ≤ t →
      (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C :=
  let ⟨C, hC⟩ := hX.exists_integral_indicator_le t
  ⟨C, ElementaryPredictableSet.forall_integral_integral_indicator_le_iff.1 hC⟩

/-- **Regularity of the paths of a real quasimartingale along a countable set of times.** Along a
countable set `T` of times, almost every path of a real quasimartingale is bounded up to `t` and has
finitely many alternations between any two rational numbers. By
`TauCeti.isRegularityFamily_regularitySet`, it then has a limit along `T` on each side of every time
before `t`. -/
theorem IsQuasimartingale.ae_mem_regularitySet [IsFiniteMeasure P] (hX : IsQuasimartingale 𝓕 X P)
    {T : Set ι} (hT : T.Countable) (t : ι) : ∀ᵐ ω ∂P, ω ∈ regularitySet T X t :=
  let ⟨_, hC⟩ := hX.exists_integral_sum_indicator_sub_le t
  hX.stronglyAdapted.ae_mem_regularitySet hX.integrable
    (fun n s A hs _ hst hA ↦ hC n s A hs hst hA) hT fun _ _ ↦ Set.mem_Ici.2 bot_le

end TauCeti

/-! ### Submartingales and supermartingales -/

namespace MeasureTheory

open TauCeti

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {P : Measure Ω} [SigmaFiniteFiltration P 𝓕]

/-- The expected elementary integral at time `t` of the indicator of an elementary predictable set
against a real submartingale `X` is at most `E[X_t] - E[X_⊥]`. -/
theorem Submartingale.integral_elementaryPredictableSet_indicator_le (hX : Submartingale X 𝓕 P)
    (S : ElementaryPredictableSet 𝓕) (t : ι) :
    ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ ∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P :=
  ElementaryPredictableSet.forall_integral_integral_indicator_le_iff.2
    (fun _ _ _ hs hst hA ↦ hX.integral_sum_indicator_sub_le hs bot_le hst hA) S

/-- The expected elementary integral of the indicator of an elementary predictable set against a
real supermartingale is nonpositive. -/
theorem Supermartingale.integral_elementaryPredictableSet_indicator_nonpos
    (hX : Supermartingale X 𝓕 P) (S : ElementaryPredictableSet 𝓕) (t : ι) :
    ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ 0 := by
  have h0 (p : ι × ι) : 0 ≤ᵐ[P] (S.indicator (1 : ℝ)).value p := ae_of_all _ fun ω ↦ by
    rw [S.value_indicator]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have h := ((S.indicator (1 : ℝ)).submartingale_integral h0 hX.neg).setIntegral_le
    (bot_le (a := t)) MeasurableSet.univ
  simpa [integral_neg] using h

/-- **Supermartingales are the processes with zero variation bound**: an adapted integrable real
process is a supermartingale if and only if its variation bound vanishes at every time. -/
theorem StronglyAdapted.supermartingale_iff_variationBound_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Supermartingale X 𝓕 P ↔ ∀ t, variationBound X 𝓕 P t = 0 := by
  have hzero (t : ι) : variationBound X 𝓕 P t = 0 ↔
      ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ 0 := by
    rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, variationBound_le_ofReal_iff le_rfl]
  simp only [hzero]
  refine ⟨fun h t S ↦ h.integral_elementaryPredictableSet_indicator_nonpos S t, fun h ↦ ?_⟩
  have hsub : Submartingale (-X) 𝓕 P := by
    refine submartingale_of_setIntegral_le hX.neg (fun t ↦ (hint t).neg) fun s t hst A hA ↦ ?_
    have h := h t (.IocProd s t hA)
    rw [ElementaryPredictableSet.integral_integral_indicator_IocProd hA hst _ fun u _ ↦ hint u] at h
    simp only [ContinuousLinearMap.mul_apply', one_mul] at h
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
    simpa [integral_neg] using h
  simpa using hsub.neg

/-- The variation bound at time `t` of a real submartingale `X` is `E[X_t] - E[X_⊥]`: the best
strategy is to hold one unit up to time `t`. -/
theorem Submartingale.variationBound_eq (hX : Submartingale X 𝓕 P) (t : ι) :
    variationBound X 𝓕 P t = ENNReal.ofReal (∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P) := by
  refine le_antisymm (iSup_le fun S ↦ ENNReal.ofReal_le_ofReal
    (hX.integral_elementaryPredictableSet_indicator_le S t)) ?_
  refine le_iSup_of_le (.IocProd ⊥ t MeasurableSet.univ) (ENNReal.ofReal_le_ofReal ?_)
  rw [ElementaryPredictableSet.integral_integral_indicator_IocProd _ bot_le _
    fun u _ ↦ hX.integrable u, setIntegral_univ]
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  exact (integral_sub (hX.integrable t) (hX.integrable ⊥)).ge

/-- A real submartingale is a quasimartingale. -/
theorem Submartingale.isQuasimartingale (hX : Submartingale X 𝓕 P) : IsQuasimartingale 𝓕 X P :=
  .of_integral_indicator_le hX.stronglyAdapted hX.integrable fun t ↦
    ⟨_, fun S ↦ hX.integral_elementaryPredictableSet_indicator_le S t⟩

/-- A real supermartingale is a quasimartingale. -/
theorem Supermartingale.isQuasimartingale (hX : Supermartingale X 𝓕 P) :
    IsQuasimartingale 𝓕 X P := by
  simpa using hX.neg.isQuasimartingale.neg

end MeasureTheory
