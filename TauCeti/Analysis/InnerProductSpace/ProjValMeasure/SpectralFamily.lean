/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
import Mathlib.MeasureTheory.Measure.Interval

/-!
# The spectral family of a projection-valued measure on the real line

Let `P` be a projection-valued measure on `ℝ` with values in the bounded operators of a complex
Hilbert space `H` (`TauCeti.ProjValMeasure ℝ H`), for instance the spectral measure `P_A` of a
self-adjoint operator `A` (`LinearPMap.spectralPVM`). Its **spectral family** is the family of
orthogonal projections

`E(t) = P((-∞, t])`

(`TauCeti.ProjValMeasure.spectralFamily`). This file proves the defining properties of a spectral
family, in the right-continuous convention:

* each `E(t)` is an orthogonal projection, with `‖E(t) ξ‖² = ⟪ξ, E(t) ξ⟫ = μ_ξ((-∞, t])` for the
  diagonal measure `μ_ξ` of `P`;
* the interval differences are the projections of half-open intervals,
  `E(b) - E(a) = P((a, b])` for `a ≤ b`, so `E` is increasing in the operator order and
  `E(s) E(t) = E(min s t)`;
* `E` is strongly right-continuous, its strong left limit at `t` is `P((-∞, t))`, so its jump at
  `t` is `P({t})`, and its strong limits at `-∞` and `+∞` are `0` and the identity;
* `P` is determined by its spectral family (`TauCeti.ProjValMeasure.ext_of_spectralFamily`).

## Main declarations

* `TauCeti.ProjValMeasure.spectralFamily`: `E(t) = P((-∞, t])`.
* `TauCeti.ProjValMeasure.spectralFamily_sub_spectralFamily`: `E(b) - E(a) = P((a, b])`.
* `TauCeti.ProjValMeasure.monotone_spectralFamily`: `E` is increasing.
* `TauCeti.ProjValMeasure.spectralFamily_sub_proj_Iio`: the jump `E(t) - P((-∞, t)) = P({t})`.
* `TauCeti.ProjValMeasure.tendsto_spectralFamily_nhdsGT`,
  `TauCeti.ProjValMeasure.tendsto_spectralFamily_nhdsLT`: right continuity and left limits.
* `TauCeti.ProjValMeasure.tendsto_spectralFamily_atBot`,
  `TauCeti.ProjValMeasure.tendsto_spectralFamily_atTop`: the limits `0` and the identity.
* `TauCeti.ProjValMeasure.ext_of_spectralFamily`: a projection-valued measure on `ℝ` is determined
  by its spectral family.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- The **spectral family** `E(t) = P((-∞, t])` of a projection-valued measure on `ℝ`. -/
noncomputable def spectralFamily (t : ℝ) : H →L[ℂ] H :=
  P.proj (Iic t) measurableSet_Iic

/-- Unfolding lemma for `TauCeti.ProjValMeasure.spectralFamily`. -/
theorem spectralFamily_def (t : ℝ) : P.spectralFamily t = P.proj (Iic t) measurableSet_Iic :=
  (rfl)

/-- Each operator of the spectral family is an orthogonal projection. -/
theorem isStarProjection_spectralFamily (t : ℝ) : IsStarProjection (P.spectralFamily t) :=
  P.isStarProjection_proj _ _

/-- `⟪ξ, E(t) ξ⟫ = μ_ξ((-∞, t])`. -/
theorem inner_spectralFamily_apply_self (t : ℝ) (ξ : H) :
    ⟪ξ, P.spectralFamily t ξ⟫_ℂ = ((P.diag ξ (Iic t)).toReal : ℂ) :=
  P.inner_proj _ _ ξ

/-- `‖E(t) ξ‖² = μ_ξ((-∞, t])`. -/
theorem norm_spectralFamily_apply_sq (t : ℝ) (ξ : H) :
    ‖P.spectralFamily t ξ‖ ^ 2 = (P.diag ξ (Iic t)).toReal :=
  P.norm_sq_proj_apply _ _ ξ

/-- `E(s) E(t) = E(min s t)`. -/
theorem spectralFamily_mul_spectralFamily (s t : ℝ) :
    P.spectralFamily s * P.spectralFamily t = P.spectralFamily (min s t) := by
  rw [spectralFamily, spectralFamily, P.proj_inter, spectralFamily]
  exact P.proj_congr Iic_inter_Iic _ _

/-- **Interval differences**: `E(b) - E(a) = P((a, b])` for `a ≤ b`. -/
theorem spectralFamily_sub_spectralFamily {a b : ℝ} (hab : a ≤ b) :
    P.spectralFamily b - P.spectralFamily a = P.proj (Ioc a b) measurableSet_Ioc := by
  rw [sub_eq_iff_eq_add', spectralFamily, spectralFamily,
    ← P.proj_union measurableSet_Iic measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  exact P.proj_congr (Iic_union_Ioc_eq_Iic hab).symm _ _

/-- **The jump at `t`**: `E(t) - P((-∞, t)) = P({t})`. -/
theorem spectralFamily_sub_proj_Iio (t : ℝ) :
    P.spectralFamily t - P.proj (Iio t) measurableSet_Iio =
      P.proj {t} (measurableSet_singleton t) := by
  rw [sub_eq_iff_eq_add', spectralFamily,
    ← P.proj_union measurableSet_Iio (measurableSet_singleton t) (by simp)]
  exact P.proj_congr Iio_union_right.symm _ _

/-- The spectral family is increasing for the operator order. -/
theorem monotone_spectralFamily : Monotone P.spectralFamily := fun a b hab ↦ by
  rw [ContinuousLinearMap.le_def, P.spectralFamily_sub_spectralFamily hab]
  exact P.isPositive_proj _ _

/-- `‖E(b) ξ - E(a) ξ‖² = μ_ξ((a, b])` for `a ≤ b`. -/
theorem norm_spectralFamily_apply_sub_sq {a b : ℝ} (hab : a ≤ b) (ξ : H) :
    ‖P.spectralFamily b ξ - P.spectralFamily a ξ‖ ^ 2 = (P.diag ξ (Ioc a b)).toReal := by
  rw [← sub_apply, P.spectralFamily_sub_spectralFamily hab,
    P.norm_sq_proj_apply]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Strong convergence `T(x) ξ → T₀ ξ` from convergence of `‖T(x) ξ - T₀ ξ‖²` to `0`. -/
private theorem tendsto_of_tendsto_norm_sub_sq {α : Type*} {l : Filter α} {f : α → H} {y : H}
    (h : Tendsto (fun x ↦ ‖f x - y‖ ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

/-- **Right continuity**: `E(s) ξ → E(t) ξ` as `s → t⁺`. -/
theorem tendsto_spectralFamily_nhdsGT (t : ℝ) (ξ : H) :
    Tendsto (fun s ↦ P.spectralFamily s ξ) (𝓝[>] t) (𝓝 (P.spectralFamily t ξ)) := by
  refine tendsto_of_tendsto_norm_sub_sq ?_
  have hmeas : Tendsto (fun s ↦ P.diag ξ (Ioc t s)) (𝓝[>] t) (𝓝 0) := by
    have h := tendsto_measure_biInter_gt (μ := P.diag ξ) (s := fun s ↦ Ioc t s) (a := t)
      (fun _ _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun _ _ _ hij ↦ Ioc_subset_Ioc_right hij) ⟨t + 1, by simp, measure_ne_top _ _⟩
    have hinter : ⋂ r > t, Ioc t r = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : t < x
      · exact ⟨(t + x) / 2, by linarith, fun h ↦ by linarith [h.2]⟩
      · exact ⟨t + 1, by linarith, fun h ↦ hx h.1⟩
    simpa [hinter, Function.comp_def] using h
  have hev : ∀ᶠ s in 𝓝[>] t, ‖P.spectralFamily s ξ - P.spectralFamily t ξ‖ ^ 2 =
      (P.diag ξ (Ioc t s)).toReal :=
    eventually_nhdsWithin_of_forall fun s hs ↦
      P.norm_spectralFamily_apply_sub_sq (le_of_lt hs) ξ
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas

/-- **Left limits**: `E(s) ξ → P((-∞, t)) ξ` as `s → t⁻`. -/
theorem tendsto_spectralFamily_nhdsLT (t : ℝ) (ξ : H) :
    Tendsto (fun s ↦ P.spectralFamily s ξ) (𝓝[<] t) (𝓝 (P.proj (Iio t) measurableSet_Iio ξ)) := by
  refine tendsto_of_tendsto_norm_sub_sq ?_
  have hmeas : Tendsto (fun s ↦ P.diag ξ (Ioo s t)) (𝓝[<] t) (𝓝 0) := by
    -- reflect `s ↦ 2 t - s` to use continuity from above
    have h := tendsto_measure_biInter_gt (μ := P.diag ξ) (s := fun r ↦ Ioo (2 * t - r) t) (a := t)
      (fun _ _ ↦ measurableSet_Ioo.nullMeasurableSet)
      (fun _ _ _ hij ↦ Ioo_subset_Ioo_left (by linarith)) ⟨t + 1, by simp, measure_ne_top _ _⟩
    have hinter : ⋂ r > t, Ioo (2 * t - r) t = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : x < t
      · exact ⟨2 * t - (x + t) / 2, by linarith, fun h ↦ by linarith [h.1]⟩
      · exact ⟨t + 1, by linarith, fun h ↦ hx h.2⟩
    rw [hinter, measure_empty] at h
    have hrefl : Tendsto (fun s ↦ 2 * t - s) (𝓝[<] t) (𝓝[>] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun s hs ↦ by simp only [mem_Ioi]; linarith [mem_Iio.1 hs])
      have : Tendsto (fun s ↦ 2 * t - s) (𝓝 t) (𝓝 (2 * t - t)) :=
        (continuous_const.sub continuous_id).tendsto t
      rw [show 2 * t - t = t by ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (h.comp hrefl).congr fun s ↦ ?_
    simp only [Function.comp_apply, sub_sub_cancel]
  have hev : ∀ᶠ s in 𝓝[<] t, ‖P.spectralFamily s ξ - P.proj (Iio t) measurableSet_Iio ξ‖ ^ 2 =
      (P.diag ξ (Ioo s t)).toReal := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hu := P.proj_union (measurableSet_Iic (a := s)) (measurableSet_Ioo (a := s) (b := t))
      ((Iic_disjoint_Ioi le_rfl).mono_right Ioo_subset_Ioi_self)
    rw [P.proj_congr (Iic_union_Ioo_eq_Iio hs) _ measurableSet_Iio] at hu
    rw [spectralFamily, hu, add_apply, sub_add_cancel_left, norm_neg,
      P.norm_sq_proj_apply]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas

/-- The spectral family tends strongly to `0` at `-∞`. -/
theorem tendsto_spectralFamily_atBot (ξ : H) :
    Tendsto (fun t ↦ P.spectralFamily t ξ) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_norm_sub_sq ?_
  have h : Tendsto (fun t : ℝ ↦ P.diag ξ (Iic t)) atBot (𝓝 0) := by
    have hinter : ⋂ t : ℝ, Iic t = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        have := mem_iInter.1 hx (x - 1)
        simp only [mem_Iic] at this
        linarith
    simpa [hinter, Function.comp_def] using
      tendsto_measure_iInter_atBot (μ := P.diag ξ) (s := fun t : ℝ ↦ Iic t)
        (fun _ ↦ measurableSet_Iic.nullMeasurableSet) (fun _ _ hij ↦ Iic_subset_Iic.2 hij)
        ⟨0, measure_ne_top _ _⟩
  simpa [P.norm_spectralFamily_apply_sq, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The spectral family tends strongly to the identity at `+∞`. -/
theorem tendsto_spectralFamily_atTop (ξ : H) :
    Tendsto (fun t ↦ P.spectralFamily t ξ) atTop (𝓝 ξ) := by
  refine tendsto_of_tendsto_norm_sub_sq ?_
  have h : Tendsto (fun t : ℝ ↦ P.diag ξ (Ioi t)) atTop (𝓝 0) := by
    have hinter : ⋂ t : ℝ, Ioi t = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        have := mem_iInter.1 hx (x + 1)
        simp only [mem_Ioi] at this
        linarith
    simpa [hinter, Function.comp_def] using
      tendsto_measure_iInter_atTop (μ := P.diag ξ) (s := fun t : ℝ ↦ Ioi t)
        (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hij ↦ Ioi_subset_Ioi hij)
        ⟨0, measure_ne_top _ _⟩
  have hev (t : ℝ) : ‖P.spectralFamily t ξ - ξ‖ ^ 2 = (P.diag ξ (Ioi t)).toReal := by
    have hu := P.proj_union (measurableSet_Iic (a := t)) (measurableSet_Ioi (a := t))
      (Iic_disjoint_Ioi le_rfl)
    rw [P.proj_congr Iic_union_Ioi _ MeasurableSet.univ, P.proj_univ] at hu
    have hξ : ξ = P.spectralFamily t ξ + P.proj (Ioi t) measurableSet_Ioi ξ := by
      rw [spectralFamily, ← add_apply, ← hu, ContinuousLinearMap.id_apply]
    have hneg : P.spectralFamily t ξ - ξ = -(P.proj (Ioi t) measurableSet_Ioi ξ) := by
      calc _ = P.spectralFamily t ξ - (P.spectralFamily t ξ + P.proj (Ioi t) measurableSet_Ioi ξ) :=
            by rw [← hξ]
        _ = _ := by abel
    rw [hneg, norm_neg, P.norm_sq_proj_apply]
  simpa [hev, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- A projection-valued measure on `ℝ` is determined by its spectral family. -/
theorem ext_of_spectralFamily {P Q : ProjValMeasure ℝ H}
    (h : ∀ t, P.spectralFamily t = Q.spectralFamily t) : P = Q := by
  refine ext_of_diag fun ξ ↦ Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hP := P.norm_spectralFamily_apply_sq t ξ
  rw [h t, Q.norm_spectralFamily_apply_sq] at hP
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hP.symm

end ProjValMeasure

end TauCeti
