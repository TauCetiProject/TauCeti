/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Essential suprema of conditional expectations

Let `m` be a sub-σ-algebra of the ambient one, and let `𝒞` be a nonempty family of integrable real
functions which is stable under pasting along `m`: if `f, g ∈ 𝒞` and `S` is `m`-measurable, the
function equal to `f` on `S` and to `g` off `S` is in `𝒞`. The conditional expectations
`μ[f | m]`, `f ∈ 𝒞`, are then directed upwards, and if the integrals of the members of `𝒞` are
bounded above, these conditional expectations have an integrable essential supremum `U`.

The main statement `MeasureTheory.exists_isLUB_setIntegral_of_piecewise_mem` describes `U` by its
integrals: for every `m`-measurable set `S`, the integral of `U` over `S` is the supremum of the
integrals over `S` of the members of `𝒞`. In stochastic control, `𝒞` is a family of
gains of the strategies available after a given time, and `U` is the value of the control problem
at that time.

## References

* J. Neveu, *Discrete-parameter martingales*, North-Holland, 1975, Chapter VI, §1.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional expectation of a function pasted from `f` and `g` along an `m`-measurable set
is pasted from the conditional expectations of `f` and `g`. -/
theorem condExp_piecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Ω → E} {S : Set Ω} [∀ ω, Decidable (ω ∈ S)] (hf : Integrable f μ)
    (hg : Integrable g μ) (hS : MeasurableSet[m] S) :
    μ[S.piecewise f g | m] =ᵐ[μ] S.piecewise (μ[f | m]) (μ[g | m]) := by
  by_cases hm : m ≤ m0
  swap
  · simp only [condExp_of_not_le hm]
    exact ae_of_all _ fun ω ↦ by simp [Set.piecewise]
  simp only [← Set.indicator_add_compl_eq_piecewise]
  exact (condExp_add (hf.indicator (hm _ hS)) (hg.indicator (hm _ hS.compl)) m).trans
    ((condExp_indicator hf hS).add (condExp_indicator hg hS.compl))

section EssentialSupremum

variable {𝒞 : Set (Ω → ℝ)}

/-- Pasting `f` and `g` along the set `{μ[g | m] ≤ μ[f | m]}` gives a function whose conditional
expectation is the maximum of those of `f` and `g`. It is given as a class in `L¹` for the
restriction of `μ` to `m`. -/
private theorem exists_lp_eq_condExp_paste (hm : m ≤ m0) {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] μ[g | m]) :
    ∃ (S : Set Ω) (u : Lp ℝ 1 (μ.trim hm)), MeasurableSet[m] S ∧ 0 ≤ u ∧
      u =ᵐ[μ.trim hm] μ[S.indicator f + Sᶜ.indicator g | m] ∧
      μ[f | m] ≤ᵐ[μ.trim hm] u ∧ μ[g | m] ≤ᵐ[μ.trim hm] u := by
  classical
  have hS : MeasurableSet[m] {ω | μ[g | m] ω ≤ μ[f | m] ω} :=
    measurableSet_le stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
  set S := {ω | μ[g | m] ω ≤ μ[f | m] ω}
  set h := S.indicator f + Sᶜ.indicator g
  have hcond : μ[h | m] =ᵐ[μ] S.piecewise (μ[f | m]) (μ[g | m]) := by
    simpa only [h, Set.indicator_add_compl_eq_piecewise] using condExp_piecewise hf hg hS
  have hle : ∀ᵐ ω ∂μ, 0 ≤ μ[h | m] ω ∧ μ[f | m] ω ≤ μ[h | m] ω ∧ μ[g | m] ω ≤ μ[h | m] ω := by
    filter_upwards [hcond, hg0] with ω hω hω0
    rw [hω]
    by_cases hωS : ω ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hωS]
      exact ⟨hω0.trans hωS, le_rfl, hωS⟩
    · rw [Set.piecewise_eq_of_notMem _ _ _ hωS]
      exact ⟨hω0, (not_le.1 hωS).le, le_rfl⟩
  have hint : Integrable (μ[h | m]) (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  have hu := hint.coeFn_toL1
  have htrim {a : Ω → ℝ} (ha : StronglyMeasurable[m] a) (hah : a ≤ᵐ[μ] μ[h | m]) :
      a ≤ᵐ[μ.trim hm] hint.toL1 _ :=
    (ha.ae_le_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp hah).trans_eq hu.symm
  exact ⟨S, hint.toL1 _, hS,
    (Lp.coeFn_nonneg _).1 (htrim stronglyMeasurable_const (hle.mono fun _ h ↦ h.1)), hu,
    htrim stronglyMeasurable_condExp (hle.mono fun _ h ↦ h.2.1),
    htrim stronglyMeasurable_condExp (hle.mono fun _ h ↦ h.2.2)⟩

/-- `MeasureTheory.exists_isLUB_setIntegral_of_piecewise_mem` for a family containing `0`. -/
private theorem exists_isLUB_setIntegral_of_zero_mem (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (h0 : 0 ∈ 𝒞) (hint : ∀ f ∈ 𝒞, Integrable f μ)
    (hpaste : ∀ f ∈ 𝒞, ∀ g ∈ 𝒞, ∀ S, MeasurableSet[m] S → S.indicator f + Sᶜ.indicator g ∈ 𝒞)
    (hbdd : BddAbove ((fun f ↦ ∫ ω, f ω ∂μ) '' 𝒞)) :
    ∃ U : Ω → ℝ, StronglyMeasurable[m] U ∧ Integrable U μ ∧ ∀ S, MeasurableSet[m] S →
      IsLUB ((fun f ↦ ∫ ω in S, f ω ∂μ) '' 𝒞) (∫ ω in S, U ω ∂μ) := by
  -- The nonnegative classes, for the restriction of `μ` to `m`, of the conditional expectations.
  set F : Set (Lp ℝ 1 (μ.trim hm)) := {g | 0 ≤ g ∧ ∃ f ∈ 𝒞, g =ᵐ[μ.trim hm] μ[f | m]}
  have hF_int {S : Set Ω} (hS : MeasurableSet[m] S) {g : Lp ℝ 1 (μ.trim hm)} {f : Ω → ℝ}
      (hf : f ∈ 𝒞) (hg : g =ᵐ[μ.trim hm] μ[f | m]) :
      ∫ ω in S, g ω ∂μ.trim hm = ∫ ω in S, f ω ∂μ := by
    rw [integral_congr_ae (ae_restrict_of_ae hg),
      ← setIntegral_trim hm stronglyMeasurable_condExp hS, setIntegral_condExp hm (hint f hf) hS]
  have hsup {f g : Ω → ℝ} (hf : f ∈ 𝒞) (hg : g ∈ 𝒞) (hg0 : 0 ≤ᵐ[μ] μ[g | m]) :
      ∃ u ∈ F, μ[f | m] ≤ᵐ[μ.trim hm] u ∧ μ[g | m] ≤ᵐ[μ.trim hm] u := by
    obtain ⟨S, u, hS, hu0, hu, hfu, hgu⟩ :=
      exists_lp_eq_condExp_paste hm (hint f hf) (hint g hg) hg0
    exact ⟨u, ⟨hu0, _, hpaste f hf g hg S hS, hu⟩, hfu, hgu⟩
  have h00 : 0 ≤ᵐ[μ] μ[(0 : Ω → ℝ) | m] := by
    simpa only [condExp_zero] using Filter.EventuallyLE.rfl
  -- The family `F` is directed and bounded in `L¹`, so it has a supremum in its closure.
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨U, hU, hU_mem⟩ := Lp.exists_isLUB_mem_closure_of_directedOn ENNReal.one_ne_top (F := F)
    (let ⟨u, hu, _⟩ := hsup h0 h0 h00; ⟨u, hu⟩)
    (by
      rintro a ⟨-, f, hf, haf⟩ b ⟨hb0, g, hg, hbg⟩
      have hg0 : 0 ≤ᵐ[μ] μ[g | m] :=
        ae_le_of_ae_le_trim (((Lp.coeFn_nonneg b).2 hb0).trans_eq hbg)
      obtain ⟨u, hu, hfu, hgu⟩ := hsup hf hg hg0
      exact ⟨u, hu, (Lp.coeFn_le _ _).1 (haf.trans_le hfu), (Lp.coeFn_le _ _).1 (hbg.trans_le hgu)⟩)
    (fun f hf ↦ hf.1)
    ⟨C, by
      rintro _ ⟨g, ⟨hg0, f, hf, hgf⟩, rfl⟩
      rw [L1.norm_eq_integral_norm, integral_congr_ae
        (((Lp.coeFn_nonneg g).2 hg0).mono fun ω hω ↦ Real.norm_of_nonneg hω)]
      have := hF_int .univ hf hgf
      rw [setIntegral_univ, setIntegral_univ] at this
      exact this ▸ hC ⟨f, hf, rfl⟩⟩
  have hU_meas : StronglyMeasurable[m] U := Lp.stronglyMeasurable U
  have hU_int : Integrable U (μ.trim hm) := L1.integrable_coeFn U
  refine ⟨U, hU_meas, integrable_of_integrable_trim hm hU_int, fun S hS ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hfu, -⟩ := hsup hf h0 h00
    dsimp only
    rw [setIntegral_trim hm hU_meas hS, ← setIntegral_condExp hm (hint f hf) hS,
      setIntegral_trim hm stronglyMeasurable_condExp hS]
    exact setIntegral_mono_ae (integrable_condExp.trim hm stronglyMeasurable_condExp).integrableOn
      hU_int.integrableOn (hfu.trans ((Lp.coeFn_le _ _).2 (hU.1 hu)))
  · rw [setIntegral_trim hm hU_meas hS]
    refine closure_minimal (t := {g : Lp ℝ 1 (μ.trim hm) | ∫ ω in S, g ω ∂μ.trim hm ≤ b}) ?_
      (isClosed_le (continuous_setIntegral S) continuous_const) hU_mem
    rintro g ⟨-, f, hf, hgf⟩
    exact (hF_int hS hf hgf).trans_le (hb ⟨f, hf, rfl⟩)

/-- **Essential supremum of a family stable under pasting.** Let `𝒞` be a nonempty family of
integrable real functions such that the function equal to `f` on `S` and to `g` off `S` is in `𝒞`
for all `f, g ∈ 𝒞` and every `m`-measurable set `S`. If the integrals of the members of `𝒞` are
bounded above, there is an `m`-measurable integrable function `U` whose integral over every
`m`-measurable set is the supremum of the integrals of the members of `𝒞` over that set. In other
words, `U` is the essential supremum of the conditional expectations `μ[f | m]`, `f ∈ 𝒞`. -/
theorem exists_isLUB_setIntegral_of_piecewise_mem (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (hne : 𝒞.Nonempty) (hint : ∀ f ∈ 𝒞, Integrable f μ)
    (hpaste : ∀ f ∈ 𝒞, ∀ g ∈ 𝒞, ∀ S, MeasurableSet[m] S → S.indicator f + Sᶜ.indicator g ∈ 𝒞)
    (hbdd : BddAbove ((fun f ↦ ∫ ω, f ω ∂μ) '' 𝒞)) :
    ∃ U : Ω → ℝ, StronglyMeasurable[m] U ∧ Integrable U μ ∧ ∀ S, MeasurableSet[m] S →
      IsLUB ((fun f ↦ ∫ ω in S, f ω ∂μ) '' 𝒞) (∫ ω in S, U ω ∂μ) := by
  -- Translate the family by one of its members.
  obtain ⟨f₀, hf₀⟩ := hne
  have hi₀ := hint f₀ hf₀
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨U, hU, hU_int, hU_lub⟩ := exists_isLUB_setIntegral_of_zero_mem (μ := μ)
    (𝒞 := {f | f + f₀ ∈ 𝒞}) hm (by simpa using hf₀)
    (fun f hf ↦ by simpa using (hint _ hf).sub hi₀)
    (fun f hf g hg S hS ↦ by
      have h := hpaste _ hf _ hg S hS
      have h₀ := Set.indicator_self_add_compl S f₀
      rw [Set.indicator_add', Set.indicator_add', add_add_add_comm, h₀] at h
      exact h)
    ⟨C - ∫ ω, f₀ ω ∂μ, by
      rintro _ ⟨f, hf, rfl⟩
      have hfi : Integrable f μ := by simpa using (hint _ hf).sub hi₀
      have h : ∫ ω, (f + f₀) ω ∂μ ≤ C := hC ⟨_, hf, rfl⟩
      rw [integral_add' hfi hi₀] at h
      exact le_sub_iff_add_le.2 h⟩
  refine ⟨U + μ[f₀ | m], hU.add stronglyMeasurable_condExp, hU_int.add integrable_condExp,
    fun S hS ↦ ?_⟩
  rw [integral_add' hU_int.integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hm hi₀ hS]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have h : ∫ ω in S, (f - f₀) ω ∂μ ≤ ∫ ω in S, U ω ∂μ :=
      (hU_lub S hS).1 ⟨f - f₀, by simpa using hf, rfl⟩
    rw [integral_sub' (hint f hf).integrableOn hi₀.integrableOn] at h
    exact sub_le_iff_le_add.1 h
  · refine le_sub_iff_add_le.1 ((hU_lub S hS).2 ?_)
    rintro _ ⟨f, hf, rfl⟩
    have hfi : Integrable f μ := by simpa using (hint _ hf).sub hi₀
    have h : ∫ ω in S, (f + f₀) ω ∂μ ≤ b := hb ⟨_, hf, rfl⟩
    rw [integral_add' hfi.integrableOn hi₀.integrableOn] at h
    exact le_sub_iff_add_le.2 h

end EssentialSupremum

end MeasureTheory
