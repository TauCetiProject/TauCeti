/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Stationary inner products and i.i.d. noise

For a family of vectors indexed by an additive commutative group, stationarity of the inner products
means they depend only on the lag. The resulting matrices are Gram matrices, including
when the indices are irregularly spaced. In real L² this condition concerns raw second
moments. For centred fields it is equivalent to weak stationarity
(`TauCeti.IsSecondOrderStationary`).

Independent identically distributed noise has this property, with autocovariance supported
at lag zero. We specify the moments at the origin and transport them by equality in law.

See Brockwell and Davis, *Time Series: Theory and Methods*, Definition 1.3.2 and
Theorem 4.1.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TauCeti

variable {G : Type*} [AddCommGroup G]

section Inner

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {X : G → H}

/-- The inner product of two observations depends only on the difference of their indices. -/
def IsInnerStationary (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (X : G → H) : Prop :=
  ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜

theorem isInnerStationary_iff :
    IsInnerStationary 𝕜 X ↔ ∀ s t, ⟪X s, X t⟫_𝕜 = ⟪X 0, X (t - s)⟫_𝕜 :=
  Iff.rfl

/-- Reversing the lag conjugates the stationary inner product. -/
theorem IsInnerStationary.inner_neg (h : IsInnerStationary 𝕜 X) (t : G) :
    ⟪X 0, X (-t)⟫_𝕜 = conj ⟪X 0, X t⟫_𝕜 := by
  simpa only [inner_conj_symm, zero_sub] using (h t 0).symm

/-- The lag matrix of a stationary family is positive semidefinite on any set of indices. -/
theorem IsInnerStationary.posSemidef (h : IsInnerStationary 𝕜 X) {ι : Type*} (t : ι → G) :
    (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ ⟪X 0, X (t j - t i)⟫_𝕜) = Matrix.gram 𝕜 (X ∘ t) := by
    ext i j
    exact (h (t i) (t j)).symm
  rw [heq]
  exact Matrix.posSemidef_gram _ _

end Inner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : G → Ω → ℝ} {v : ℝ}

omit [AddCommGroup G] in
/-- The L² inner products of a centred field are its covariances. -/
theorem IsSecondOrderField.inner_toLp_eq_covariance (h : IsSecondOrderField X μ)
    (hc : ∀ t, μ[X t] = 0) (s t : G) :
    ⟪(h.memLp s).toLp (X s), (h.memLp t).toLp (X t)⟫_ℝ = cov[X s, X t; μ] := by
  rw [L2.inner_eq_integral_mul (h.memLp t).coeFn_toLp, covariance, hc, hc]
  refine integral_congr_ae ((h.memLp s).coeFn_toLp.mono fun ω hω ↦ ?_)
  simp only [hω, sub_zero]

/-- For centred square-integrable fields, stationarity of the L² inner products
is equivalent to weak stationarity. -/
theorem IsSecondOrderField.isInnerStationary_iff (h : IsSecondOrderField X μ)
    (hc : ∀ t, μ[X t] = 0) :
    IsInnerStationary ℝ (fun t ↦ (h.memLp t).toLp (X t)) ↔ IsSecondOrderStationary X μ := by
  rw [TauCeti.isInnerStationary_iff]
  simp only [h.inner_toLp_eq_covariance hc]
  constructor
  · intro hs
    refine isSecondOrderStationary_iff.mpr ⟨h, fun s t ↦ (hc s).trans (hc t).symm, fun s t u ↦ ?_⟩
    rw [hs (s + u), hs s, add_sub_add_right_eq_sub]
  · intro hs s t
    simpa only [zero_add, sub_add_cancel] using hs.covariance_add_add 0 (t - s) s

section Moments

variable {I : Type*} [Zero I] {Y : I → Ω → ℝ}

/-- I.i.d. noise of variance `v` has mean zero and positive second moment `v`.
The common law is the law at the origin. -/
def IsIIDNoise (μ : Measure Ω) (Y : I → Ω → ℝ) (v : ℝ) : Prop :=
  IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) ∧
    0 < v ∧ μ[Y 0] = 0 ∧ (∫ ω, Y 0 ω ^ 2 ∂μ) = v

theorem isIIDNoise_iff :
    IsIIDNoise μ Y v ↔ IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) ∧
      0 < v ∧ μ[Y 0] = 0 ∧ (∫ ω, Y 0 ω ^ 2 ∂μ) = v :=
  Iff.rfl

namespace IsIIDNoise

theorem iid (h : IsIIDNoise μ Y v) :
    IsIndependentIdenticallyDistributed μ Y (μ.map (Y 0)) := h.1

theorem pos (h : IsIIDNoise μ Y v) : 0 < v := h.2.1

theorem integral_eq_zero (h : IsIIDNoise μ Y v) (t : I) : μ[Y t] = 0 :=
  (h.iid.identDistrib t 0).integral_eq.trans h.2.2.1

theorem integral_sq (h : IsIIDNoise μ Y v) (t : I) : (∫ ω, Y t ω ^ 2 ∂μ) = v :=
  (h.iid.identDistrib t 0).sq.integral_eq.trans h.2.2.2

/-- Positivity of the second moment excludes the default integral of a
nonintegrable square. -/
theorem isSecondOrderField (h : IsIIDNoise μ Y v) : IsSecondOrderField Y μ := by
  rw [isSecondOrderField_iff]
  intro t
  exact (memLp_two_iff_integrable_sq (h.iid.measurable t).aestronglyMeasurable).2
    (.of_integral_ne_zero ((h.integral_sq t).trans_ne h.pos.ne'))

theorem integrable (h : IsIIDNoise μ Y v) (t : I) : Integrable (Y t) μ := by
  have := h.iid.iIndepFun.isProbabilityMeasure
  exact (h.isSecondOrderField.memLp t).integrable (by norm_num)

/-- The covariance of i.i.d. noise is diagonal with constant diagonal `v`. -/
theorem covariance_eq (h : IsIIDNoise μ Y v) (s t : I) [Decidable (s = t)] :
    cov[Y s, Y t; μ] = if s = t then v else 0 := by
  split
  · subst t
    simpa only [covariance, h.integral_eq_zero, sub_zero, sq] using h.integral_sq s
  · rename_i hst
    exact (h.iid.indepFun hst).covariance_eq_zero (h.isSecondOrderField.memLp s)
      (h.isSecondOrderField.memLp t)

end IsIIDNoise

end Moments

namespace IsIIDNoise

/-- I.i.d. noise is weakly stationary. -/
theorem isSecondOrderStationary (h : IsIIDNoise μ X v) : IsSecondOrderStationary X μ := by
  classical
  refine isSecondOrderStationary_iff.mpr
    ⟨h.isSecondOrderField, fun s t ↦ by simp [h.integral_eq_zero], fun s t u ↦ ?_⟩
  simp only [h.covariance_eq, add_left_inj]

/-- The L² classes of i.i.d. noise have stationary inner products. -/
theorem isInnerStationary (h : IsIIDNoise μ X v) :
    IsInnerStationary ℝ (fun t ↦ (h.isSecondOrderField.memLp t).toLp (X t)) :=
  (h.isSecondOrderField.isInnerStationary_iff h.integral_eq_zero).2 h.isSecondOrderStationary

/-- The autocovariance of i.i.d. noise vanishes away from the origin. -/
theorem stationaryCov_eq (h : IsIIDNoise μ X v) (t : G) [Decidable (t = 0)] :
    stationaryCov X μ t = if t = 0 then v else 0 := by
  rw [stationaryCov_def, h.covariance_eq]

end IsIIDNoise

end TauCeti
