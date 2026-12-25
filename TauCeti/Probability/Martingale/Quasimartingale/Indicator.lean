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
import TauCeti.Order.Monotone.Basic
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
* `MeasureTheory.Submartingale.variationBound_eq`: the case of a submartingale.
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

## Provenance

The definition of `variationBound` and the statements of
`IsQuasimartingale.exists_integral_indicator_le`, `IsQuasimartingale.of_integral_indicator_le`,
`isQuasimartingale_iff_integral_indicator_le` and `Submartingale.isQuasimartingale` have prior
formalizations in brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne), file
`BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean` by Rémy Degenne. There the variation
bound is a real number and the measure is finite. The proofs here were written for this library: the
one of `IsQuasimartingale.of_integral_indicator_le` uses level sets of the heights instead of the
sets on which the conditional increments are positive.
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

/-- Each expected elementary integral of the indicator of an elementary predictable set is a lower
bound for the variation bound. -/
theorem ofReal_integral_indicator_le_variationBound (S : ElementaryPredictableSet 𝓕) :
    ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P) ≤ variationBound X 𝓕 P t :=
  le_iSup (fun S : ElementaryPredictableSet 𝓕 ↦
    ENNReal.ofReal (∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P)) S

/-- The variation bound at time `t` does not change if the process is modified on a null set at each
time `s ≤ t`. -/
theorem variationBound_congr_ae (h : ∀ s ≤ t, X s =ᵐ[P] Y s) :
    variationBound X 𝓕 P t = variationBound Y 𝓕 P t :=
  iSup_congr fun S ↦ congrArg ENNReal.ofReal <|
    integral_congr_ae ((S.indicator (1 : ℝ)).integral_apply_congr_ae h)

/-- The variation bound is at most `C ≥ 0` if and only if all the expected elementary integrals of
indicators of elementary predictable sets are at most `C`. -/
theorem variationBound_le_ofReal_iff (hC : 0 ≤ C) :
    variationBound X 𝓕 P t ≤ ENNReal.ofReal C ↔
      ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ C := by
  simp only [variationBound, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]

/-- The variation bound vanishes if and only if all the expected elementary integrals of indicators
of elementary predictable sets are nonpositive. -/
theorem variationBound_eq_zero_iff : variationBound X 𝓕 P t = 0 ↔
    ∀ S : ElementaryPredictableSet 𝓕, ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂P ≤ 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, variationBound_le_ofReal_iff le_rfl]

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
  exact ENNReal.ofReal_add_le.trans (add_le_add (ofReal_integral_indicator_le_variationBound S)
    (ofReal_integral_indicator_le_variationBound S))

/-! ### From elementary predictable sets to bounded simple processes -/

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
  have hs : Monotone s := hτ.monotoneOn.comp_inf_right
  have hsn (k : ℕ) : s k ≤ τ n := (hs (le_max_left k n)).trans_eq (by simp [s])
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
    refine sum_integral_mul_le_of_forall_sum_setIntegral_le (fun k _ ↦ 𝓕.le (s k))
      (fun k _ ↦ hZ k) (fun A hA ↦ ?_) (fun k hk ↦ hw k (mem_range.1 hk)) (fun k _ ω ↦ ?_)
      fun k _ ω ↦ ?_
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

/-- **Supermartingales are the processes with zero variation bound**: an adapted integrable real
process is a supermartingale if and only if its variation bound vanishes at every time. -/
theorem StronglyAdapted.supermartingale_iff_variationBound_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hint : ∀ t, Integrable (X t) P) :
    Supermartingale X 𝓕 P ↔ ∀ t, variationBound X 𝓕 P t = 0 := by
  simp only [variationBound_eq_zero_iff]
  refine ⟨fun h t S ↦ h.integral_elementaryPredictableSet_indicator_nonpos S t, fun h ↦ ?_⟩
  have hsub : Submartingale (-X) 𝓕 P := by
    refine submartingale_of_setIntegral_le hX.neg (fun t ↦ (hint t).neg) fun s t hst A hA ↦ ?_
    have h := h t (.IocProd s t hA)
    rw [ElementaryPredictableSet.integral_integral_indicator_IocProd hA hst] at h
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
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (ofReal_integral_indicator_le_variationBound (.IocProd ⊥ t MeasurableSet.univ))
  rw [ElementaryPredictableSet.integral_integral_indicator_IocProd _ bot_le, setIntegral_univ]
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
