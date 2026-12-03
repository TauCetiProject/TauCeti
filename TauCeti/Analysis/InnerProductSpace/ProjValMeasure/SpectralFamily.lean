/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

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
* `TauCeti.ProjValMeasure.tendsto_spectralFamily_apply_nhdsGT`,
  `TauCeti.ProjValMeasure.tendsto_spectralFamily_apply_nhdsLT`: right continuity and left limits.
* `TauCeti.ProjValMeasure.tendsto_spectralFamily_apply_atBot`,
  `TauCeti.ProjValMeasure.tendsto_spectralFamily_apply_atTop`: the limits `0` and the identity.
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
theorem norm_sq_spectralFamily_apply (t : ℝ) (ξ : H) :
    ‖P.spectralFamily t ξ‖ ^ 2 = (P.diag ξ (Iic t)).toReal :=
  P.norm_sq_proj_apply _ _ ξ

/-- `E(s) E(t) = E(min s t)`. -/
@[simp]
theorem spectralFamily_mul_spectralFamily (s t : ℝ) :
    P.spectralFamily s * P.spectralFamily t = P.spectralFamily (min s t) := by
  rw [spectralFamily, spectralFamily, P.proj_inter, spectralFamily]
  exact P.proj_congr Iic_inter_Iic _ _

/-- `E(s) (E(t) ξ) = E(min s t) ξ`. -/
@[simp]
theorem spectralFamily_apply_spectralFamily (s t : ℝ) (ξ : H) :
    P.spectralFamily s (P.spectralFamily t ξ) = P.spectralFamily (min s t) ξ := by
  rw [← mul_apply_eq_comp, spectralFamily_mul_spectralFamily]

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

/-- **Right continuity**: `E(s) ξ → E(t) ξ` as `s → t⁺`. -/
theorem tendsto_spectralFamily_apply_nhdsGT (t : ℝ) (ξ : H) :
    Tendsto (fun s ↦ P.spectralFamily s ξ) (𝓝[>] t) (𝓝 (P.spectralFamily t ξ)) :=
  P.tendsto_proj_apply_of_eventually_mem_iff (fun _ ↦ measurableSet_Iic) measurableSet_Iic ξ <|
    Eventually.of_forall fun x ↦ by
      rcases le_or_gt x t with hx | hx
      · exact eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [hx, hx.trans (le_of_lt (mem_Ioi.1 hs))]
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hx)]
          with s hs
        simp [not_le.2 hs, not_le.2 hx]

/-- **Left limits**: `E(s) ξ → P((-∞, t)) ξ` as `s → t⁻`. -/
theorem tendsto_spectralFamily_apply_nhdsLT (t : ℝ) (ξ : H) :
    Tendsto (fun s ↦ P.spectralFamily s ξ) (𝓝[<] t) (𝓝 (P.proj (Iio t) measurableSet_Iio ξ)) :=
  P.tendsto_proj_apply_of_eventually_mem_iff (fun _ ↦ measurableSet_Iic) measurableSet_Iio ξ <|
    Eventually.of_forall fun x ↦ by
      rcases lt_or_ge x t with hx | hx
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx)]
          with s hs
        simp [hx, hs.le]
      · exact eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [not_le.2 ((mem_Iio.1 hs).trans_le hx), not_lt.2 hx]

/-- The spectral family tends strongly to `0` at `-∞`. -/
theorem tendsto_spectralFamily_apply_atBot (ξ : H) :
    Tendsto (fun t ↦ P.spectralFamily t ξ) atBot (𝓝 0) := by
  simpa [spectralFamily, P.proj_empty] using
    P.tendsto_proj_apply_of_eventually_mem_iff (fun _ ↦ measurableSet_Iic) MeasurableSet.empty ξ
      (Eventually.of_forall fun x ↦ (eventually_lt_atBot x).mono fun s hs ↦ by
        simp [not_le.2 hs])

/-- The spectral family tends strongly to the identity at `+∞`. -/
theorem tendsto_spectralFamily_apply_atTop (ξ : H) :
    Tendsto (fun t ↦ P.spectralFamily t ξ) atTop (𝓝 ξ) :=
  P.tendsto_proj_apply (fun _ ↦ measurableSet_Iic) ξ
    (Eventually.of_forall fun x ↦ eventually_ge_atTop x)

/-- A projection-valued measure on `ℝ` is determined by its spectral family. -/
theorem ext_of_spectralFamily {P Q : ProjValMeasure ℝ H}
    (h : ∀ t, P.spectralFamily t = Q.spectralFamily t) : P = Q := by
  refine ext_of_diag fun ξ ↦ Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hP := P.norm_sq_spectralFamily_apply t ξ
  rw [h t, Q.norm_sq_spectralFamily_apply] at hP
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hP.symm

end ProjValMeasure

end TauCeti
