/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralFamily
public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Spectral families and their diagonal Lebesgue–Stieltjes measures

A **spectral family** on a complex Hilbert space `H` (`TauCeti.SpectralFamily H`) is a family
`E(t)`, `t ∈ ℝ`, of orthogonal projections, increasing in the operator order, strongly
right-continuous, with strong limits `0` at `-∞` and the identity at `+∞`. The spectral family
`E(t) = P((-∞, t])` of a projection-valued measure `P` on `ℝ`
(`TauCeti.ProjValMeasure.spectralFamily`) is one (`TauCeti.ProjValMeasure.toSpectralFamily`).

This file starts the inverse construction, from a spectral family to a projection-valued measure,
with its scalar part. Increasing projections satisfy `E(s) E(t) = E(s)` for `s ≤ t`
(`TauCeti.SpectralFamily.mul_of_le`), so `t ↦ ‖E(t) ξ‖²` is increasing; it is right-continuous,
hence a Stieltjes function (`TauCeti.SpectralFamily.stieltjes`). Its Lebesgue–Stieltjes measure is
the **diagonal measure** `μ_ξ` of `E` (`TauCeti.SpectralFamily.diag`), with

* `μ_ξ((a, b]) = ‖E(b) ξ‖² - ‖E(a) ξ‖²` (`TauCeti.SpectralFamily.diag_Ioc`),
* `μ_ξ((-∞, t]) = ‖E(t) ξ‖²` (`TauCeti.SpectralFamily.diag_Iic`),
* total mass `‖ξ‖²` (`TauCeti.SpectralFamily.diag_univ`).

For the spectral family of a projection-valued measure these are the diagonal measures of the
projection-valued measure (`TauCeti.ProjValMeasure.diag_toSpectralFamily`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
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

instance instCoeFun : CoeFun (SpectralFamily H) fun _ ↦ ℝ → H →L[ℂ] H :=
  ⟨SpectralFamily.toFun⟩

/-- Two spectral families with the same projections are equal. -/
@[ext]
theorem ext {E F : SpectralFamily H} (h : ∀ t, E t = F t) : E = F := by
  cases E
  cases F
  congr
  exact funext h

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
theorem mul_of_le {s t : ℝ} (hst : s ≤ t) : E s * E t = E s :=
  ((E.isStarProjection s).le_iff_mul_eq_left (E.isStarProjection t)).1 (E.monotone hst)

/-- `E(t) E(s) = E(s)` for `s ≤ t`. -/
theorem mul_of_le' {s t : ℝ} (hst : s ≤ t) : E t * E s = E s :=
  ((E.isStarProjection s).le_iff_mul_eq_right (E.isStarProjection t)).1 (E.monotone hst)

/-- `‖E(t) ξ‖ ≤ ‖ξ‖`. -/
theorem norm_apply_le (t : ℝ) (ξ : H) : ‖E t ξ‖ ≤ ‖ξ‖ :=
  (E t).le_of_opNorm_le ((E.isStarProjection t).norm_le _) ξ |>.trans_eq (one_mul _)

/-- `t ↦ ‖E(t) ξ‖²` is increasing. -/
theorem monotone_norm_sq_apply (ξ : H) : Monotone fun t ↦ ‖E t ξ‖ ^ 2 := fun s t hst ↦ by
  change ‖E s ξ‖ ^ 2 ≤ ‖E t ξ‖ ^ 2
  -- `E(s) ξ = E(s) (E(t) ξ)` and `E(s)` is a contraction.
  have h : E s ξ = E s (E t ξ) := by
    rw [← mul_apply_eq_comp, E.mul_of_le hst]
  rw [h]
  gcongr
  exact E.norm_apply_le s _

/-- The **diagonal Stieltjes function** `t ↦ ‖E(t) ξ‖²` of a spectral family. -/
noncomputable def stieltjes (ξ : H) : StieltjesFunction ℝ where
  toFun t := ‖E t ξ‖ ^ 2
  mono' := E.monotone_norm_sq_apply ξ
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.1 <|
    ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_nhdsGT t ξ)

/-- The diagonal Stieltjes function at `t` is `‖E(t) ξ‖²`. -/
@[simp]
theorem stieltjes_apply (ξ : H) (t : ℝ) : E.stieltjes ξ t = ‖E t ξ‖ ^ 2 :=
  (rfl)

/-- The diagonal Stieltjes function tends to `0` at `-∞`. -/
theorem tendsto_stieltjes_atBot (ξ : H) : Tendsto (E.stieltjes ξ) atBot (𝓝 0) := by
  have h := ((continuous_norm.tendsto (0 : H)).pow 2).comp (E.tendsto_atBot ξ)
  rw [norm_zero, zero_pow two_ne_zero] at h
  exact h

/-- The diagonal Stieltjes function tends to `‖ξ‖²` at `+∞`. -/
theorem tendsto_stieltjes_atTop (ξ : H) : Tendsto (E.stieltjes ξ) atTop (𝓝 (‖ξ‖ ^ 2)) :=
  ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_atTop ξ)

/-- The **diagonal measure** `μ_ξ` of a spectral family: the Lebesgue–Stieltjes measure of
`t ↦ ‖E(t) ξ‖²`. -/
noncomputable def diag (ξ : H) : Measure ℝ :=
  (E.stieltjes ξ).measure

/-- `μ_ξ((a, b]) = ‖E(b) ξ‖² - ‖E(a) ξ‖²`. -/
theorem diag_Ioc (ξ : H) (a b : ℝ) :
    E.diag ξ (Ioc a b) = ENNReal.ofReal (‖E b ξ‖ ^ 2 - ‖E a ξ‖ ^ 2) :=
  (E.stieltjes ξ).measure_Ioc a b

/-- `μ_ξ((-∞, t]) = ‖E(t) ξ‖²`. -/
theorem diag_Iic (ξ : H) (t : ℝ) : E.diag ξ (Iic t) = ENNReal.ofReal (‖E t ξ‖ ^ 2) := by
  rw [diag, (E.stieltjes ξ).measure_Iic (E.tendsto_stieltjes_atBot ξ), stieltjes_apply, sub_zero]

/-- The diagonal measure `μ_ξ` has total mass `‖ξ‖²`. -/
theorem diag_univ (ξ : H) : E.diag ξ univ = ENNReal.ofReal (‖ξ‖ ^ 2) := by
  rw [diag, (E.stieltjes ξ).measure_univ (E.tendsto_stieltjes_atBot ξ)
    (E.tendsto_stieltjes_atTop ξ), sub_zero]

instance instIsFiniteMeasureDiag (ξ : H) : IsFiniteMeasure (E.diag ξ) :=
  ⟨by simp [diag_univ]⟩

end SpectralFamily

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- The spectral family `E(t) = P((-∞, t])` of a projection-valued measure on `ℝ`, bundled as a
`TauCeti.SpectralFamily`. -/
noncomputable def toSpectralFamily : SpectralFamily H where
  toFun := P.spectralFamily
  isStarProjection' := P.isStarProjection_spectralFamily
  monotone' := P.monotone_spectralFamily
  tendsto_nhdsGT' := P.tendsto_spectralFamily_apply_nhdsGT
  tendsto_atBot' := P.tendsto_spectralFamily_apply_atBot
  tendsto_atTop' := P.tendsto_spectralFamily_apply_atTop

/-- The bundled spectral family of `P` is `t ↦ P((-∞, t])`. -/
@[simp]
theorem toSpectralFamily_apply (t : ℝ) : P.toSpectralFamily t = P.spectralFamily t :=
  (rfl)

/-- The diagonal measures of the spectral family of `P` are the diagonal measures of `P`. -/
theorem diag_toSpectralFamily (ξ : H) : P.toSpectralFamily.diag ξ = P.diag ξ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [SpectralFamily.diag_Iic, toSpectralFamily_apply, norm_sq_spectralFamily_apply,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A projection-valued measure on `ℝ` is determined by its bundled spectral family. -/
theorem toSpectralFamily_injective :
    Function.Injective (toSpectralFamily : ProjValMeasure ℝ H → SpectralFamily H) :=
  fun _ _ h ↦ ext_of_spectralFamily fun t ↦ congrArg (· t) h

end ProjValMeasure

end TauCeti
