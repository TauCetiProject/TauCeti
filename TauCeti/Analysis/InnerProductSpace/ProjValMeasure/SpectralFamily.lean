/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Spectral families and the spectral family of a projection-valued measure on the real line

A **spectral family** on a complex Hilbert space `H` (`TauCeti.SpectralFamily H`) is a family
`E(t)`, `t ∈ ℝ`, of orthogonal projections, increasing in the operator order, strongly
right-continuous, with strong limits `0` at `-∞` and the identity at `+∞`. Increasing projections
satisfy `E(s) E(t) = E(t) E(s) = E(s)` for `s ≤ t` (`TauCeti.SpectralFamily.mul_eq_left_of_le`,
`TauCeti.SpectralFamily.mul_eq_right_of_le`), hence `E(s) E(t) = E(min s t)`
(`TauCeti.SpectralFamily.apply_mul_apply`).

Let `P` be a projection-valued measure on `ℝ` with values in the bounded operators of `H`
(`TauCeti.ProjValMeasure ℝ H`), for instance the spectral measure `P_A` of a self-adjoint operator
`A` (`LinearPMap.spectralPVM`). Its **spectral family** is the spectral family of orthogonal
projections

`E(t) = P((-∞, t])`

(`TauCeti.ProjValMeasure.spectralFamily`). This file proves its properties, in the right-continuous
convention:

* `‖E(t) ξ‖² = ⟪ξ, E(t) ξ⟫ = μ_ξ((-∞, t])` for the diagonal measure `μ_ξ` of `P`;
* the interval differences are the projections of half-open intervals,
  `E(b) - E(a) = P((a, b])` for `a ≤ b`;
* the strong left limit of `E` at `t` is `P((-∞, t))`, so its jump at `t` is `P({t})`;
* `P` is determined by its spectral family (`TauCeti.ProjValMeasure.ext_of_spectralFamily`).

## Main declarations

* `TauCeti.SpectralFamily`: spectral families on a complex Hilbert space.
* `TauCeti.ProjValMeasure.spectralFamily`: `E(t) = P((-∞, t])`.
* `TauCeti.ProjValMeasure.spectralFamily_sub_spectralFamily`: `E(b) - E(a) = P((a, b])`.
* `TauCeti.ProjValMeasure.spectralFamily_sub_proj_Iio`: the jump `E(t) - P((-∞, t)) = P({t})`.
* `TauCeti.ProjValMeasure.tendsto_spectralFamily_apply_nhdsLT`: left limits.
* `TauCeti.ProjValMeasure.ext_of_spectralFamily`: a projection-valued measure on `ℝ` is determined
  by its spectral family.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti

/-- A **spectral family** on a complex Hilbert space: an increasing, strongly right-continuous
family of orthogonal projections `E(t)`, `t ∈ ℝ`, with strong limits `0` at `-∞` and the identity
at `+∞`. -/
structure SpectralFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The projection `E(t)`. -/
  toFun : ℝ → H →L[ℂ] H
  /-- Each `E(t)` is an orthogonal projection. -/
  isStarProjection' : ∀ t, IsStarProjection (toFun t)
  /-- `E(s) ≤ E(t)` for `s ≤ t`. -/
  monotone' : Monotone toFun
  /-- Strong right continuity. -/
  tendsto_nhdsGT' : ∀ t ξ, Tendsto (fun s ↦ toFun s ξ) (𝓝[>] t) (𝓝 (toFun t ξ))
  /-- The strong limit at `-∞` is `0`. -/
  tendsto_atBot' : ∀ ξ, Tendsto (fun t ↦ toFun t ξ) atBot (𝓝 0)
  /-- The strong limit at `+∞` is the identity. -/
  tendsto_atTop' : ∀ ξ, Tendsto (fun t ↦ toFun t ξ) atTop (𝓝 ξ)

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

instance instFunLike : FunLike (SpectralFamily H) ℝ (H →L[ℂ] H) where
  coe := toFun
  coe_injective E F h := by cases E; cases F; congr

/-- The projections of a spectral family built from `f` are `f`. -/
@[simp]
theorem coe_mk (f : ℝ → H →L[ℂ] H) (h₁ h₂ h₃ h₄ h₅) :
    ⇑(mk f h₁ h₂ h₃ h₄ h₅ : SpectralFamily H) = f :=
  (rfl)

/-- The `toFun` field of a spectral family is its coercion to a function. -/
@[simp]
theorem toFun_eq_coe : E.toFun = ⇑E :=
  (rfl)

/-- A spectral family is determined by its projections. -/
theorem coe_injective : Function.Injective ((⇑) : SpectralFamily H → ℝ → H →L[ℂ] H) :=
  DFunLike.coe_injective

/-- Two spectral families with the same projections are equal. -/
@[ext]
theorem ext {E F : SpectralFamily H} (h : ∀ t, E t = F t) : E = F :=
  DFunLike.ext _ _ h

/-- Each `E(t)` is an orthogonal projection. -/
theorem isStarProjection (t : ℝ) : IsStarProjection (E t) :=
  E.isStarProjection' t

/-- A spectral family is increasing. -/
theorem monotone : Monotone E :=
  E.monotone'

/-- A spectral family is strongly right-continuous. -/
theorem tendsto_nhdsGT (t : ℝ) (ξ : H) :
    Tendsto (fun s ↦ E s ξ) (𝓝[>] t) (𝓝 (E t ξ)) :=
  E.tendsto_nhdsGT' t ξ

/-- The strong limit of a spectral family at `-∞` is `0`. -/
theorem tendsto_atBot (ξ : H) : Tendsto (fun t ↦ E t ξ) atBot (𝓝 0) :=
  E.tendsto_atBot' ξ

/-- The strong limit of a spectral family at `+∞` is the identity. -/
theorem tendsto_atTop (ξ : H) : Tendsto (fun t ↦ E t ξ) atTop (𝓝 ξ) :=
  E.tendsto_atTop' ξ

/-- `E(s) E(t) = E(s)` for `s ≤ t`. -/
theorem mul_eq_left_of_le {s t : ℝ} (hst : s ≤ t) : E s * E t = E s :=
  ((E.isStarProjection s).le_iff_mul_eq_left (E.isStarProjection t)).1 (E.monotone hst)

/-- `E(t) E(s) = E(s)` for `s ≤ t`. -/
theorem mul_eq_right_of_le {s t : ℝ} (hst : s ≤ t) : E t * E s = E s :=
  ((E.isStarProjection s).le_iff_mul_eq_right (E.isStarProjection t)).1 (E.monotone hst)

/-- `E(s) E(t) = E(min s t)`. -/
@[simp]
theorem apply_mul_apply (s t : ℝ) : E s * E t = E (min s t) := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, E.mul_eq_left_of_le hst]
  · rw [min_eq_right hts, E.mul_eq_right_of_le hts]

/-- `E(s) (E(t) ξ) = E(min s t) ξ`. -/
@[simp]
theorem apply_apply (s t : ℝ) (ξ : H) : E s (E t ξ) = E (min s t) ξ := by
  rw [← mul_apply_eq_comp, apply_mul_apply]

/-- `‖E(t) ξ‖ ≤ ‖ξ‖`. -/
theorem norm_apply_le (t : ℝ) (ξ : H) : ‖E t ξ‖ ≤ ‖ξ‖ :=
  (E t).le_of_opNorm_le ((E.isStarProjection t).norm_le _) ξ |>.trans_eq (one_mul _)

/-- `⟪ξ, E(t) ξ⟫ = ‖E(t) ξ‖²`. -/
theorem inner_apply_self (t : ℝ) (ξ : H) : ⟪ξ, E t ξ⟫_ℂ = ((‖E t ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hp := E.isStarProjection t
  have h : ⟪ξ, E t ξ⟫_ℂ = ⟪E t ξ, E t ξ⟫_ℂ := by
    conv_lhs => rw [← hp.isIdempotentElem.eq, mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_left, hp.isSelfAdjoint.adjoint_eq]
  rw [h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `t ↦ ‖E(t) ξ‖²` is increasing. -/
theorem monotone_norm_sq_apply (ξ : H) : Monotone fun t ↦ ‖E t ξ‖ ^ 2 := fun s t hst ↦ by
  dsimp only
  -- `E(s) ξ = E(s) (E(t) ξ)` and `E(s)` is a contraction.
  have h : E s ξ = E s (E t ξ) := by
    rw [← mul_apply_eq_comp, E.mul_eq_left_of_le hst]
  rw [h]
  gcongr
  exact E.norm_apply_le s _

end SpectralFamily

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- The **spectral family** `E(t) = P((-∞, t])` of a projection-valued measure on `ℝ`. -/
noncomputable def spectralFamily : SpectralFamily H where
  toFun t := P.proj (Iic t) measurableSet_Iic
  isStarProjection' _ := P.isStarProjection_proj _ _
  monotone' _ _ hab := ((P.isStarProjection_proj _ _).le_iff_mul_eq_left
    (P.isStarProjection_proj _ _)).2 (P.proj_mul_eq_left_of_subset (Iic_subset_Iic.2 hab) _ _)
  tendsto_nhdsGT' t ξ :=
    P.tendsto_proj_apply_of_eventually_mem_iff (fun _ ↦ measurableSet_Iic) measurableSet_Iic ξ <|
      Eventually.of_forall fun x ↦ by
        rcases le_or_gt x t with hx | hx
        · exact eventually_nhdsWithin_of_forall fun s hs ↦ by
            simp [hx, hx.trans (le_of_lt (mem_Ioi.1 hs))]
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hx)]
            with s hs
          simp [not_le.2 hs, not_le.2 hx]
  tendsto_atBot' ξ := by
    simpa [P.proj_empty] using
      P.tendsto_proj_apply_of_eventually_mem_iff (fun _ ↦ measurableSet_Iic) MeasurableSet.empty ξ
        (Eventually.of_forall fun x ↦ (eventually_lt_atBot x).mono fun s hs ↦ by
          simp [not_le.2 hs])
  tendsto_atTop' ξ :=
    P.tendsto_proj_apply (fun _ ↦ measurableSet_Iic) ξ
      (Eventually.of_forall fun x ↦ eventually_ge_atTop x)

/-- `E(t) = P((-∞, t])`. -/
theorem spectralFamily_apply (t : ℝ) : P.spectralFamily t = P.proj (Iic t) measurableSet_Iic :=
  (rfl)

/-- `⟪ξ, E(t) ξ⟫ = μ_ξ((-∞, t])`. -/
theorem inner_spectralFamily_apply_self (t : ℝ) (ξ : H) :
    ⟪ξ, P.spectralFamily t ξ⟫_ℂ = ((P.diag ξ (Iic t)).toReal : ℂ) :=
  P.inner_proj _ _ ξ

/-- `‖E(t) ξ‖² = μ_ξ((-∞, t])`. -/
theorem norm_sq_spectralFamily_apply (t : ℝ) (ξ : H) :
    ‖P.spectralFamily t ξ‖ ^ 2 = (P.diag ξ (Iic t)).toReal :=
  P.norm_sq_proj_apply _ _ ξ

/-- **Interval differences**: `E(b) - E(a) = P((a, b])` for `a ≤ b`. -/
theorem spectralFamily_sub_spectralFamily {a b : ℝ} (hab : a ≤ b) :
    P.spectralFamily b - P.spectralFamily a = P.proj (Ioc a b) measurableSet_Ioc := by
  rw [sub_eq_iff_eq_add', spectralFamily_apply, spectralFamily_apply,
    ← P.proj_union measurableSet_Iic measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  exact P.proj_congr (Iic_union_Ioc_eq_Iic hab).symm _ _

/-- **The jump at `t`**: `E(t) - P((-∞, t)) = P({t})`. -/
theorem spectralFamily_sub_proj_Iio (t : ℝ) :
    P.spectralFamily t - P.proj (Iio t) measurableSet_Iio =
      P.proj {t} (measurableSet_singleton t) := by
  rw [sub_eq_iff_eq_add', spectralFamily_apply,
    ← P.proj_union measurableSet_Iio (measurableSet_singleton t) (by simp)]
  exact P.proj_congr Iio_union_right.symm _ _

/-- `‖E(b) ξ - E(a) ξ‖² = μ_ξ((a, b])` for `a ≤ b`. -/
theorem norm_spectralFamily_apply_sub_sq {a b : ℝ} (hab : a ≤ b) (ξ : H) :
    ‖P.spectralFamily b ξ - P.spectralFamily a ξ‖ ^ 2 = (P.diag ξ (Ioc a b)).toReal := by
  rw [← sub_apply, P.spectralFamily_sub_spectralFamily hab,
    P.norm_sq_proj_apply]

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

/-- A projection-valued measure on `ℝ` is determined by its spectral family. -/
theorem ext_of_spectralFamily {P Q : ProjValMeasure ℝ H}
    (h : ∀ t, P.spectralFamily t = Q.spectralFamily t) : P = Q := by
  refine ext_of_diag fun ξ ↦ Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hP := P.norm_sq_spectralFamily_apply t ξ
  rw [h t, Q.norm_sq_spectralFamily_apply] at hP
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hP.symm

/-- Taking the spectral family is injective on projection-valued measures on `ℝ`. -/
theorem spectralFamily_injective :
    Function.Injective (spectralFamily : ProjValMeasure ℝ H → SpectralFamily H) :=
  fun _ _ h ↦ ext_of_spectralFamily (DFunLike.congr_fun h)

end ProjValMeasure

end TauCeti
