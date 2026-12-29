/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import TauCeti.Probability.Process.SimpleProcess.Map
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Stopping

/-!
# Stopping the elementary stochastic integral

Let `ρ` be a stopping time with finitely many values, possibly infinite, and let `V` be a simple
process. Then the product of `V` with the indicator of the stochastic interval `⟦⊥, ρ⟧` is a simple
process. This file shows that the elementary integral of this product is the elementary integral of
`V` stopped at `ρ`: stopping the integral is stopping the integrand.

If `ρ` is bounded by some time, the indicator of `⟦⊥, ρ⟧` is itself a simple process. The general
case reduces to this one, since `V` vanishes after the last of its finitely many endpoints.

No topology on the time index, and no regularity of the integrator, is needed.

## Main statements

* `MeasureTheory.IsStoppingTime.exists_simpleProcess_eq_indicator`: for a bounded time `ρ`, the
  indicator of `⟦⊥, ρ⟧` is a simple process, whose elementary integral against `X` is `X^ρ - X ⊥`.
* `MeasureTheory.IsStoppingTime.exists_simpleProcess_integral_eq_stoppedProcess`: for a simple
  process `V`, the process `1_{⟦⊥, ρ⟧} V` is simple, and its elementary integral is that of `V`
  stopped at `ρ`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

open Function MeasureTheory Set TauCeti
open scoped TauCeti.SimpleProcess

namespace MeasureTheory.IsStoppingTime

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {ρ : Ω → WithTop ι} {u : ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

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
  have hT {p : ι × ι} (hp : p ∈ V.value.support) : p.2 ≤ T := Finset.le_sup (f := Prod.snd) hp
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
    · have hV : V t ω = 0 := by
        rw [V.apply_of_ne_bot (bot_le.trans_lt ht).ne']
        exact Finset.sum_eq_zero fun p hp ↦
          indicator_of_notMem (fun h ↦ (h.2.trans (hT hp)).not_gt ht) _
      simp [SimpleProcess.coe_map₂, hV, indicator_apply, uncurry]
  · have hV : stoppedProcess (V ●[B] X) (fun _ ↦ (T : WithTop ι)) = (V ●[B] X) := by
      ext t ω
      rw [stoppedProcess_of_eq rfl, WithTop.untopD_coe, SimpleProcess.integral_apply,
        SimpleProcess.integral_apply]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← min_assoc, ← min_assoc, min_eq_left (hT hp),
        min_eq_left ((V.le_of_mem_support_value p hp).trans (hT hp))]
    rw [← SimpleProcess.integral_assoc (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₂ := B)
      (fun x y z ↦ by simp)]
    ext t ω
    rw [hK_int, SimpleProcess.integral_bot, Pi.zero_apply, sub_zero,
      ← stoppedProcess_stoppedProcess', hV]

end MeasureTheory.IsStoppingTime
