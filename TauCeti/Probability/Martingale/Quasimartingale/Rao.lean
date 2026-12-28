/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Quasimartingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.EssentialSupremum
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import TauCeti.Probability.Martingale.Quasimartingale.Indicator
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# Rao's decomposition of quasimartingales

Let `X` be a quasimartingale with values in a real normed space `F`, for a measure which is σ-finite
on each σ-algebra of the filtration (`SigmaFiniteFiltration P 𝓕`), and let `T` be a time. The
drifts of all the real processes `φ ∘ X`, for `φ` in the unit ball of the dual, are dominated up to
time `T` by those of one supermartingale: there is a nonnegative supermartingale `U` such that
`U + φ (X (min · T))` is a supermartingale for every `φ` with `‖φ‖ ≤ 1`
(`TauCeti.IsQuasimartingale.exists_supermartingale_add`). The supermartingale `U` depends neither on
`φ` nor on a basis of `F`, which is what makes it possible to control the drift of a process with
values in an infinite-dimensional space. For a real quasimartingale, it gives **Rao's
decomposition** of `X` stopped at `T` into a difference of two nonnegative supermartingales
(`TauCeti.IsQuasimartingale.exists_supermartingale_sub`). Conversely, still for a σ-finite
filtration, real supermartingales are quasimartingales, so this decomposition characterizes the real
quasimartingales among the adapted processes
(`MeasureTheory.StronglyAdapted.isQuasimartingale_iff_exists_supermartingale_sub`).

At time `t`, the variable `U t` is the essential supremum of the conditional expectations
`P[(V ●L X) T | 𝓕 t]` over the simple processes `V`, with values in the unit ball of the dual, whose
intervals start at or after `t`: the best conditional mean gain between `t` and `T` of a bounded
strategy. This family is stable under pasting two strategies along an event known at time `t`, so
its essential supremum is described by its integrals
(`MeasureTheory.exists_isLUB_setIntegral_of_piecewise_mem`). Holding `φ` between `s` and `t` and
following a strategy starting at `t` is a strategy starting at `s`, which gives the supermartingale
property.

## References

* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969), 79–92.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter VIII, §2.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§9–10.

## Provenance

The theorems `IsQuasimartingale.exists_supermartingale_add` and
`IsQuasimartingale.exists_supermartingale_sub`, and the derivation of the second from the first,
follow brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne), file
`BrownianMotion/HilbertSemimartingale/Quasimartingale.lean` by Rémy Degenne. The construction of the
dominating supermartingale is different: the source takes the Radon–Nikodym derivative of the
variation of a content on predictable rectangles. The characterization
`StronglyAdapted.isQuasimartingale_iff_exists_supermartingale_sub` was written for this library.
-/

public section

open MeasureTheory
open scoped TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {𝓕 : Filtration ι mΩ} {X : ι → Ω → F}
  {P : Measure Ω} {s t T : ι}

/-- The gains `(V ●L X) T` at time `T` of the simple processes `V`, with values in the unit ball of
the dual of `F`, whose intervals start at or after `t`. -/
private def gainsAfter (𝓕 : Filtration ι mΩ) (X : ι → Ω → F) (T t : ι) : Set (Ω → ℝ) :=
  {f | ∃ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ p ∈ V.value.support, t ≤ p.1) ∧
    (∀ u ω, ‖V u ω‖ ≤ 1) ∧ (V ●L X) T = f}

private theorem zero_mem_gainsAfter : 0 ∈ gainsAfter 𝓕 X T t :=
  ⟨0, by simp, by simp, by simp [SimpleProcess.integralEval]⟩

/-- The family of gains is stable under pasting along an event known at time `t`. -/
private theorem paste_mem_gainsAfter {f g : Ω → ℝ} (hf : f ∈ gainsAfter 𝓕 X T t)
    (hg : g ∈ gainsAfter 𝓕 X T t) {S : Set Ω} (hS : MeasurableSet[𝓕 t] S) :
    S.indicator f + Sᶜ.indicator g ∈ gainsAfter 𝓕 X T t := by
  classical
  obtain ⟨V, hVt, hV, rfl⟩ := hf
  obtain ⟨W, hWt, hW, rfl⟩ := hg
  refine ⟨SimpleProcess.piecewise hS V W hVt hWt, fun p hp ↦ ?_, fun u ω ↦ ?_, ?_⟩
  · exact (Finset.mem_union.1 (SimpleProcess.support_value_piecewise_subset hS hVt hWt hp)).elim
      (hVt p) (hWt p)
  · rcases eq_or_ne u ⊥ with rfl | hu
    · simp
    rw [SimpleProcess.piecewise_apply_of_ne_bot hS hVt hWt hu]
    by_cases hω : ω ∈ S
    · simpa [hω] using hV u ω
    · simpa [hω] using hW u ω
  · rw [SimpleProcess.integralEval, SimpleProcess.integral_piecewise_apply,
      Set.indicator_add_compl_eq_piecewise]

/-- Holding a functional `φ` of norm at most `1` between `s` and `t`, and following a strategy
starting after `t`, is a strategy starting after `s`. -/
private theorem add_mem_gainsAfter {f : Ω → ℝ} (hf : f ∈ gainsAfter 𝓕 X T t) (hst : s ≤ t)
    {φ : F →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) :
    (fun ω ↦ f ω + φ (X (min t T) ω - X (min s T) ω)) ∈ gainsAfter 𝓕 X T s := by
  classical
  obtain ⟨V, hVt, hV, rfl⟩ := hf
  set S := ElementaryPredictableSet.IocProd (𝓕 := 𝓕) s t MeasurableSet.univ
  have hSI : S.I = {(s, t)} := by simp [S, ElementaryPredictableSet.I_IocProd, hst]
  refine ⟨V + S.indicator φ, fun p hp ↦ ?_, fun u ω ↦ ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hp) with hp | hp
    · exact hst.trans (hVt p hp)
    · have hp := S.support_value_indicator_subset φ hp
      rw [hSI, Finset.mem_singleton] at hp
      exact hp ▸ le_rfl
  · rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, S.indicator_apply]
    by_cases hu : u ∈ Set.Ioc s t
    · -- `V` vanishes on `(s, t]`
      have hV0 : V u ω = 0 := by
        refine congrFun (V.apply_eq_zero_of_forall_ge (bot_le.trans_lt hu.1).ne' fun e he ↦ ?_) ω
        obtain ⟨p, hp, rfl | rfl⟩ := SimpleProcess.mem_endpoints.1 he
        · exact hu.2.trans (hVt p hp)
        · exact (hu.2.trans (hVt p hp)).trans (V.le_of_mem_support_value p hp)
      simpa [hV0, S, hu] using hφ
    · simpa [S, hu] using hV u ω
  · ext ω
    simp [SimpleProcess.integralEval, S.integral_indicator_apply, hSI, S,
      ElementaryPredictableSet.set_IocProd, hst]

namespace IsQuasimartingale

/-- The essential supremum of the conditional expected gains after `t`. -/
private theorem exists_isLUB_gainsAfter [SigmaFiniteFiltration P 𝓕]
    (hX : IsQuasimartingale 𝓕 X P) (T t : ι) :
    ∃ U : Ω → ℝ, StronglyMeasurable[𝓕 t] U ∧ Integrable U P ∧ 0 ≤ U ∧
      ∀ S, MeasurableSet[𝓕 t] S →
        IsLUB ((fun f ↦ ∫ ω in S, f ω ∂P) '' gainsAfter 𝓕 X T t) (∫ ω in S, U ω ∂P) := by
  obtain ⟨C, hC⟩ := hX.boundedVariation T
  obtain ⟨U, hU, hU_int, hU_lub⟩ := exists_isLUB_setIntegral_of_piecewise_mem (𝓕.le t)
    ⟨0, zero_mem_gainsAfter⟩
    (by rintro _ ⟨V, -, -, rfl⟩
        exact V.integrable_integral_apply (t := T) fun s _ ↦ hX.integrable s)
    (fun f hf g hg S hS ↦ paste_mem_gainsAfter (X := X) hf hg hS)
    ⟨C, by rintro _ ⟨_, ⟨V, -, hV, rfl⟩, rfl⟩; exact hC V hV⟩
  -- `U` is nonnegative almost everywhere, since `0` is a possible gain
  have hU0 : 0 ≤ᵐ[P] U :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable (𝓕.le t) hU_int
      hU.aestronglyMeasurable fun S hS _ ↦ (hU_lub S hS).1 ⟨0, zero_mem_gainsAfter, by simp⟩
  have hU_eq : (fun ω ↦ max (U ω) 0) =ᵐ[P] U := hU0.mono fun ω hω ↦ max_eq_left hω
  refine ⟨fun ω ↦ max (U ω) 0, (hU.measurable.max measurable_const).stronglyMeasurable,
    hU_int.congr hU_eq.symm, fun ω ↦ le_max_right _ _, fun S hS ↦ ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae hU_eq)]
  exact hU_lub S hS

/-- **The dominating supermartingale of a quasimartingale**: for a quasimartingale `X` with values
in a real normed space `F` and a time `T`, there is a nonnegative supermartingale `U` such that
`U + φ (X (min · T))` is a supermartingale for every continuous linear functional `φ` on `F` with
`‖φ‖ ≤ 1`. -/
theorem exists_supermartingale_add [SigmaFiniteFiltration P 𝓕] (hX : IsQuasimartingale 𝓕 X P)
    (T : ι) :
    ∃ U : ι → Ω → ℝ, (∀ t ω, 0 ≤ U t ω) ∧ Supermartingale U 𝓕 P ∧
      ∀ φ : F →L[ℝ] ℝ, ‖φ‖ ≤ 1 →
        Supermartingale (fun t ω ↦ U t ω + φ (X (min t T) ω)) 𝓕 P := by
  choose U hU hU_int hU0 hU_lub using hX.exists_isLUB_gainsAfter T
  have hφX_int (φ : F →L[ℝ] ℝ) (t : ι) : Integrable (fun ω ↦ φ (X (min t T) ω)) P :=
    φ.integrable_comp (hX.integrable _)
  have hsuper (φ : F →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :
      Supermartingale (fun t ω ↦ U t ω + φ (X (min t T) ω)) 𝓕 P := by
    have hint (t : ι) : Integrable (fun ω ↦ U t ω + φ (X (min t T) ω)) P :=
      (hU_int t).add (hφX_int φ t)
    have hsub : Submartingale (-fun t ω ↦ U t ω + φ (X (min t T) ω)) 𝓕 P := by
      refine submartingale_of_setIntegral_le (fun t ↦ ((hU t).add
        (φ.continuous.comp_stronglyMeasurable ((hX.stronglyAdapted (min t T)).mono
          (𝓕.mono (min_le_left _ _))))).neg) (fun t ↦ (hint t).neg) fun s t hst S hS ↦ ?_
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
      rw [integral_add (hU_int t).integrableOn (hφX_int φ t).integrableOn,
        integral_add (hU_int s).integrableOn (hφX_int φ s).integrableOn]
      -- it suffices to bound the gains after `t` by the best gain after `s`
      have hle : ∫ ω in S, U t ω ∂P ≤ ∫ ω in S, U s ω ∂P -
          (∫ ω in S, φ (X (min t T) ω) ∂P - ∫ ω in S, φ (X (min s T) ω) ∂P) := by
        refine (hU_lub t S (𝓕.mono hst _ hS)).2 ?_
        rintro _ ⟨f, hf, rfl⟩
        have h := (hU_lub s S hS).1 ⟨_, add_mem_gainsAfter hf hst hφ, rfl⟩
        obtain ⟨V, -, -, rfl⟩ := hf
        simp only [map_sub] at h
        rw [integral_add (g := fun ω ↦ φ (X (min t T) ω) - φ (X (min s T) ω))
          (V.integrable_integral_apply fun u _ ↦ hX.integrable u).integrableOn
          ((hφX_int φ t).sub (hφX_int φ s)).integrableOn,
          integral_sub (hφX_int φ t).integrableOn (hφX_int φ s).integrableOn] at h
        exact le_sub_iff_add_le.2 h
      linarith
    simpa using hsub.neg
  exact ⟨U, hU0, by simpa using hsuper 0 (by simp), hsuper⟩

/-- **Rao's decomposition** of a real quasimartingale: for every time `T`, a real quasimartingale
stopped at `T` is the difference of two nonnegative supermartingales. -/
theorem exists_supermartingale_sub [SigmaFiniteFiltration P 𝓕] {X : ι → Ω → ℝ}
    (hX : IsQuasimartingale 𝓕 X P) (T : ι) :
    ∃ Y Z : ι → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t := by
  obtain ⟨U, hU0, hU, hUX⟩ := hX.exists_supermartingale_add T
  have hUX' : Supermartingale (fun t ω ↦ U t ω + X (min t T) ω) 𝓕 P := by
    simpa using hUX (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le
  -- add to `U + X (min · T)` and to `U` the martingale closed by the negative part of `X T`
  have hN : Integrable (fun ω ↦ max (-X T ω) 0) P := (hX.integrable T).neg_part
  have hM := martingale_condExp (fun ω ↦ max (-X T ω) 0) 𝓕 P
  have hM0 (t : ι) : 0 ≤ᵐ[P] P[fun ω ↦ max (-X T ω) 0 | 𝓕 t] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _)
  have hY := hUX'.add_martingale hM
  refine ⟨_, _, hY, hU.add_martingale hM, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ae_of_all _ fun ω ↦ ?_⟩
  · -- at time `max t T` the first supermartingale is at least `X T + (X T)⁻ ≥ 0`
    have hT : T ≤ max t T := le_max_right t T
    have hM_eq : P[fun ω ↦ max (-X T ω) 0 | 𝓕 (max t T)] = fun ω ↦ max (-X T ω) 0 :=
      condExp_of_stronglyMeasurable (𝓕.le _)
        (((hX.stronglyAdapted T).measurable.neg.max measurable_const).stronglyMeasurable.mono
          (𝓕.mono hT)) hN
    refine (condExp_nonneg (ae_of_all _ fun ω ↦ ?_)).trans (hY.condExp_ae_le (le_max_left t T))
    have h₁ := hU0 (max t T) ω
    have h₂ := le_max_left (-X T ω) 0
    simp only [Pi.add_apply, Pi.zero_apply, hM_eq, min_eq_right hT]
    linarith
  · filter_upwards [hM0 t] with ω h using add_nonneg (hU0 t ω) h
  · simp

end IsQuasimartingale

/-- **Rao's characterization** of real quasimartingales: an adapted real process is a
quasimartingale if and only if, for every time `T`, the process stopped at `T` is the difference of
two nonnegative supermartingales. -/
theorem _root_.MeasureTheory.StronglyAdapted.isQuasimartingale_iff_exists_supermartingale_sub
    [SigmaFiniteFiltration P 𝓕] {X : ι → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) :
    IsQuasimartingale 𝓕 X P ↔ ∀ T, ∃ Y Z : ι → Ω → ℝ, Supermartingale Y 𝓕 P ∧
      Supermartingale Z 𝓕 P ∧ (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧
        ∀ t, X (min t T) =ᵐ[P] Y t - Z t := by
  refine ⟨fun h T ↦ h.exists_supermartingale_sub T, fun h ↦ .of_forall_exists_ae_eq hX fun T ↦ ?_⟩
  obtain ⟨Y, Z, hY, hZ, -, -, hXYZ⟩ := h T
  refine ⟨Y - Z, hY.isQuasimartingale.sub hZ.isQuasimartingale, fun s hs ↦ ?_⟩
  simpa only [min_eq_left hs, Pi.sub_apply] using hXYZ s

end TauCeti
