/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.NormalForm
public import TauCeti.Probability.Process.StoppedProcessBefore
import TauCeti.Order.Interval.Finite
import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import TauCeti.Probability.Process.SimpleProcess.Map
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Stopping the elementary stochastic integral

Let `ρ` be a stopping time with finitely many values, possibly infinite, and let `V` be a simple
process. Then the product of `V` with the indicator of the stochastic interval `⟦⊥, ρ⟧` is a simple
process. This file shows that the elementary integral of this product is the elementary integral of
`V` stopped at `ρ`: stopping the integral is stopping the integrand.

If `ρ` is bounded by some time, the indicator of `⟦⊥, ρ⟧` is itself a simple process. The general
case reduces to this one, since `V` vanishes after the last of its finitely many endpoints.

For the process `X^{τ-}` stopped strictly before a random time `τ`, which need not be a stopping
time, there are two pathwise statements. If the path of `X` has a left limit at `τ`, or if `τ` is
infinite, stopping the integral strictly before `τ` is stopping the integrator strictly before `τ`.
For an arbitrary path, the elementary integral of `V` against `X^{τ-}` at time `T` is the value of
`V ●[B] X` at a time of a finite set which depends only on `V` and `T`, up to a single increment of
`X^{τ-}` paired with a value of `V`.

Except for the statement on paths with a left limit at `τ`, no topology on the time index, and no
regularity of the integrator, is needed.

## Main statements

* `MeasureTheory.IsStoppingTime.exists_simpleProcess_eq_indicator`: for a bounded time `ρ`, the
  indicator of `⟦⊥, ρ⟧` is a simple process, whose elementary integral against `X` is `X^ρ - X ⊥`.
* `MeasureTheory.IsStoppingTime.exists_simpleProcess_integral_eq_stoppedProcess`: for a simple
  process `V`, the process `1_{⟦⊥, ρ⟧} V` is simple, and its elementary integral is that of `V`
  stopped at `ρ`.
* `TauCeti.SimpleProcess.stoppedProcessBefore_integral`: for paths with a left limit at `τ`,
  `(V ●[B] X)^{τ-} = V ●[B] X^{τ-}`.
* `TauCeti.SimpleProcess.exists_norm_integral_stoppedProcessBefore_sub_le`: the comparison of the
  elementary integrals of `V` against `X^{τ-}` and against `X`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The decomposition of the integral against `X^{τ-}` at the last grid time before `τ` is also used in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Theorem.lean` by Rémy Degenne. The statement and the proof here
were written for this file.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {ρ : Ω → WithTop ι} {u : ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace MeasureTheory.IsStoppingTime

/-- For a stopping time `ρ ≤ u` with finitely many values, the indicator of `⟦⊥, ρ⟧` is a simple
process, and its elementary integral against any process `X` is `X^ρ - X ⊥`. -/
theorem exists_simpleProcess_eq_indicator (hρ : IsStoppingTime 𝓕 ρ) (hfin : (range ρ).Finite)
    (hu : ∀ ω, ρ ω ≤ u) :
    ∃ K : SimpleProcess ℝ 𝓕,
      uncurry ⇑K = {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ p.2}.indicator 1 ∧
        ∀ (X : ι → Ω → G) t ω, (K ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω =
          stoppedProcess X ρ t ω - X ⊥ ω := by
  classical
  let S : Finset ι := (hfin.preimage WithTop.coe_injective.injOn).toFinset
  have hS (ω : Ω) (r : ι) (h : ρ ω = r) : r ∈ S := by simpa [S] using ⟨ω, h⟩
  have hSu (s : ι) (hs : s ∈ S) : s ≤ u := by
    obtain ⟨ω, hω⟩ : ∃ ω, ρ ω = s := by simpa [S] using hs
    exact WithTop.coe_le_coe.1 (hω ▸ hu ω)
  -- `1_{⟦⊥, ρ⟧} = 1_{⟦⊥, u⟧} - ∑ s, 1_{(s, u] × {ρ = s}}`
  let J : SimpleProcess ℝ 𝓕 := .ofFamily S id (fun _ ↦ u) (fun s ↦ {ω | ρ ω = s}.indicator 1) hSu
    (fun s _ ↦ stronglyMeasurable_one.indicator
      (hρ.measurableSet_eq_of_countable_range hfin.countable s))
    ⟨1, fun s _ ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp)⟩
  refine ⟨(ElementaryPredictableSet.singletonBotProd .univ).indicator 1 +
    (ElementaryPredictableSet.IocProd ⊥ u .univ).indicator 1 - J,
    funext fun ⟨t, ω⟩ ↦ ?_, fun X t ω ↦ ?_⟩
  all_goals obtain ⟨r, hr⟩ :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hu ω))
  all_goals have hru : r ≤ u := WithTop.coe_le_coe.1 (hr ▸ hu ω)
  · rw [uncurry_apply_pair, SimpleProcess.coe_sub, SimpleProcess.coe_add]
    simp only [J, Pi.sub_apply, Pi.add_apply, SimpleProcess.ofFamily_apply]
    rw [Finset.sum_eq_single_of_mem r (hS ω r hr.symm) fun s _ hs ↦ by simp [← hr, hs.symm]]
    rcases eq_or_ne t ⊥ with rfl | ht
    · simp
    · by_cases htr : t ≤ r
      · simp [ElementaryPredictableSet.indicator_apply, ← hr, ht, htr, htr.trans hru,
          bot_lt_iff_ne_bot]
      · by_cases htu : t ≤ u <;>
          simp [ElementaryPredictableSet.indicator_apply, ← hr, ht, htr, htu, not_le.1 htr,
            bot_lt_iff_ne_bot]
  · simp only [SimpleProcess.integral_sub_left, SimpleProcess.integral_add_left, Pi.sub_apply,
      Pi.add_apply, J, SimpleProcess.integral_ofFamily_apply,
      ElementaryPredictableSet.integral_indicator_apply]
    rw [Finset.sum_eq_single_of_mem r (hS ω r hr.symm) fun s _ hs ↦ by simp [← hr, hs.symm]]
    have hX : stoppedProcess X ρ t ω = X (min r t) ω := by
      rw [stoppedProcess_of_eq hr.symm, WithTop.untopD_coe]
    simp [ElementaryPredictableSet.I_IocProd, ElementaryPredictableSet.set_IocProd, hX, ← hr]

/-- For a simple process `V` and a stopping time `ρ` with finitely many values, possibly infinite,
the process `1_{⟦⊥, ρ⟧} V` is simple, and its elementary integral is the elementary integral of `V`
stopped at `ρ`. -/
theorem exists_simpleProcess_integral_eq_stoppedProcess (hρ : IsStoppingTime 𝓕 ρ)
    (hfin : (range ρ).Finite) (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F)
    (V : SimpleProcess E 𝓕) :
    ∃ W : SimpleProcess E 𝓕,
      uncurry ⇑W = {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ p.2}.indicator (uncurry ⇑V) ∧
        (W ●[B] X) = stoppedProcess (V ●[B] X) ρ := by
  classical
  -- `V` vanishes after its last endpoint `T`, so `ρ` can be replaced by `min ρ T`
  let T : ι := V.value.support.sup Prod.snd
  have hT (p : ι × ι) (hp : p ∈ V.value.support) : p.2 ≤ T := Finset.le_sup (f := Prod.snd) hp
  have hfinT : (range fun ω ↦ min (ρ ω) (T : WithTop ι)).Finite := by
    rw [range_comp' (min · (T : WithTop ι)) ρ]
    exact hfin.image _
  obtain ⟨K, hK, hK_int⟩ := (hρ.min_const T).exists_simpleProcess_eq_indicator (G := G) hfinT
    fun ω ↦ min_le_right _ _
  refine ⟨.map₂ (ContinuousLinearMap.lsmul ℝ ℝ) K V, ?_, ?_⟩
  · ext ⟨t, ω⟩
    have hK : K t ω = {p : ι × Ω | (p.1 : WithTop ι) ≤ min (ρ p.2) T}.indicator 1 (t, ω) :=
      congrFun hK (t, ω)
    rcases le_or_gt t T with ht | ht
    · simp [SimpleProcess.coe_map₂, hK, indicator_apply, uncurry, ht]
    · have hV : V t ω = 0 := congrFun (V.apply_eq_zero_of_forall_snd_lt
        (bot_le.trans_lt ht).ne' fun p hp ↦ (hT p hp).trans_lt ht) ω
      simp [SimpleProcess.coe_map₂, hV, indicator_apply, uncurry]
  · have hV : stoppedProcess (V ●[B] X) (fun _ ↦ (T : WithTop ι)) = (V ●[B] X) := by
      ext t ω
      rw [stoppedProcess_of_eq rfl, WithTop.untopD_coe, V.integral_apply_min_of_forall_snd_le X hT]
    rw [← SimpleProcess.integral_assoc (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₂ := B)
      (fun x y z ↦ by simp)]
    ext t ω
    rw [hK_int, SimpleProcess.integral_bot, Pi.zero_apply, sub_zero,
      ← stoppedProcess_stoppedProcess', hV]

end MeasureTheory.IsStoppingTime

/-- Strictly before `τ`, the elementary integrals against `X^{τ-}` and against `X` coincide. -/
private theorem TauCeti.SimpleProcess.integral_stoppedProcessBefore_of_lt (V : SimpleProcess E 𝓕)
    {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {τ : Ω → WithTop ι} {t : ι} {ω : Ω} (ht : t < τ ω) :
    (V ●[B] stoppedProcessBefore X τ) t ω = (V ●[B] X) t ω :=
  V.integral_apply_congr fun _ hs ↦
    stoppedProcessBefore_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt ht)

/-- The elementary integral commutes with stopping strictly before any random time, along a path of
the integrator which has a left limit at `τ` if `τ` is finite: `(V ●[B] X)^{τ-} = V ●[B] X^{τ-}`. -/
theorem TauCeti.SimpleProcess.stoppedProcessBefore_integral [TopologicalSpace ι] [OrderTopology ι]
    (V : SimpleProcess E 𝓕) {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {τ : Ω → WithTop ι} {ω : Ω}
    (hX : ∀ r : ι, τ ω = r → ∃ l, Tendsto (X · ω) (𝓝[<] r) (𝓝 l)) (t : ι) :
    stoppedProcessBefore (V ●[B] X) τ t ω = (V ●[B] stoppedProcessBefore X τ) t ω := by
  rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
  · rw [stoppedProcessBefore_of_lt ht, V.integral_stoppedProcessBefore_of_lt ht]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
  rw [← hr, WithTop.coe_le_coe] at ht
  -- from `τ` on, the integral against `X^{τ-}` is constant
  rw [stoppedProcessBefore_of_eq_coe hr.symm ht,
    V.integral_apply_eq_integral_apply_of_forall_eq ht fun u hu _ ↦
      (stoppedProcessBefore_of_eq_coe hr.symm hu).trans
        (stoppedProcessBefore_of_eq_coe hr.symm le_rfl).symm]
  rcases eq_or_ne r ⊥ with rfl | hr₀
  · simp
  have hlt (x : Iio r) : ((x : ι) : WithTop ι) < τ ω := hr ▸ WithTop.coe_lt_coe.2 x.property
  -- `X^{τ-}` does not jump at `τ`, so neither does the integral against it
  refine leftLimProcess_eq_of_tendsto (mt isMin_iff_eq_bot.1 hr₀) ?_
  have hlim : Tendsto (fun x : Iio r ↦ stoppedProcessBefore X τ x ω) atTop
      (𝓝 (stoppedProcessBefore X τ r ω)) := by
    rw [stoppedProcessBefore_of_eq_coe hr.symm le_rfl]
    exact (tendsto_coe_Iio_leftLimProcess (hX r hr.symm)).congr fun x ↦
      (stoppedProcessBefore_of_lt (hlt x)).symm
  simpa [V.integral_stoppedProcessBefore_of_lt (hlt _)] using
    V.tendsto_coe_Iio_atTop_integral (B := B) hlim

/-- **The elementary integral against a process stopped strictly before a random time.** Along a
path on which `‖V‖ ≤ d` and `‖X^{τ-}‖ ≤ c` on `[⊥, T]`, the elementary integral of `V` against
`X^{τ-}` at time `T` differs by at most `2 ‖B‖ d c` from the elementary integral of `V` against `X`
at some time `u ≤ T`, which is `⊥`, `T` or an endpoint of `V`. The random time `τ` need not be a
stopping time. -/
theorem TauCeti.SimpleProcess.exists_norm_integral_stoppedProcessBefore_sub_le
    (V : SimpleProcess E 𝓕) {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {τ : Ω → WithTop ι} {T : ι}
    {ω : Ω} {c d : ℝ} (hV : ∀ s ≤ T, ‖V s ω‖ ≤ d)
    (hc : ∀ s ≤ T, ‖stoppedProcessBefore X τ s ω‖ ≤ c) :
    ∃ u ∈ insert ⊥ (insert T (V.endpoints : Set ι)), u ≤ T ∧
      ‖(V ●[B] stoppedProcessBefore X τ) T ω - (V ●[B] X) u ω‖ ≤ 2 * ‖B‖ * d * c := by
  classical
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc T le_rfl)
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans (hV T le_rfl)
  rcases lt_or_ge (T : WithTop ι) (τ ω) with hT | hT
  · refine ⟨T, by simp, le_rfl, ?_⟩
    rw [V.integral_stoppedProcessBefore_of_lt hT, sub_self, norm_zero]
    positivity
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hT)
  rw [← hr, WithTop.coe_le_coe] at hT
  -- from `τ` on, the integral against `X^{τ-}` is constant
  have hafter {b : ι} (hb : r ≤ b) (hbT : b ≤ T) :
      (V ●[B] stoppedProcessBefore X τ) T ω = (V ●[B] stoppedProcessBefore X τ) b ω :=
    V.integral_apply_eq_integral_apply_of_forall_eq hbT fun u hbu _ ↦
      (stoppedProcessBefore_of_le (hr ▸ WithTop.coe_le_coe.2 (hb.trans hbu))).trans
        (stoppedProcessBefore_of_le (hr ▸ WithTop.coe_le_coe.2 hb)).symm
  rcases eq_bot_or_bot_lt r with hbot | hbot
  · refine ⟨⊥, by simp, bot_le, ?_⟩
    rw [hafter hbot.le bot_le]
    simp only [SimpleProcess.integral_bot, Pi.zero_apply, sub_self, norm_zero]
    positivity
  -- `g` and `b` are the consecutive times around `τ` among `⊥`, `T` and the endpoints of `V`
  let D : Finset ι := insert ⊥ (insert T {e ∈ V.endpoints | e ≤ T})
  have hDT : ∀ u ∈ D, u ≤ T := by simp [D]
  obtain ⟨g, hg, b, hb, ⟨hgr, hrb⟩, hgap⟩ :=
    Finset.exists_mem_Ioc_forall_notMem_Ioo (D := D) (a := ⊥) (b := T) (by simp [D]) (by simp [D])
      ⟨hbot, hT⟩
  have hbT : b ≤ T := hDT b hb
  have hgb : g ≤ b := (hgr.trans_le hrb).le
  refine ⟨g, ?_, hDT g hg, ?_⟩
  · simp only [D, Finset.mem_insert, Finset.mem_filter] at hg
    simp only [mem_insert_iff, Finset.mem_coe]
    tauto
  have hgτ : (g : WithTop ι) < τ ω := hr ▸ WithTop.coe_lt_coe.2 hgr
  rw [hafter hrb hbT, ← V.integral_stoppedProcessBefore_of_lt (X := X) hgτ,
    V.integral_apply_sub_integral_apply _ hgb fun e he heb ↦
      hgap e (by simp [D, he, (heb.2.trans_le hbT).le]) heb]
  calc ‖B (V b ω) (stoppedProcessBefore X τ b ω - stoppedProcessBefore X τ g ω)‖
      ≤ ‖B‖ * ‖V b ω‖ * ‖stoppedProcessBefore X τ b ω - stoppedProcessBefore X τ g ω‖ :=
        B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * d * (c + c) := by
        gcongr
        · exact hV b hbT
        · exact (norm_sub_le _ _).trans (add_le_add (hc b hbT) (hc g (hgb.trans hbT)))
    _ = 2 * ‖B‖ * d * c := by ring
