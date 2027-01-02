/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.WaveNormal
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.SoundCone
import TauCeti.Algebra.GroupWithZero.Action.Basic

/-!
# Future null covectors of a sound cone

Let `(c, v)` be a sound speed and a velocity on a real inner product space `E`. A covector `ζ` on
the spacetime `ℝ × E`, with time component `ζ₀ = ζ (1, 0)` and spatial part `ζ' = ζ ∘ ι`, is
*future null* when

    ζ' ≠ 0        and        ζ (1, v) = ζ₀ + v · ζ' = c |ζ'|.

Future null covectors are the conormals of the fronts of sound waves: an acoustical function is a
`C¹` function whose differential is future null at every point. The direction of propagation is
read off from the unit vector `N = ζ' / |ζ'|`, the *wave normal*
(`TauCeti.CompressibleEuler.waveNormal`), and the vector `(1, v - c N)` is annihilated by `ζ`: it is
the null generator.

## Main declarations

* `TauCeti.CompressibleEuler.IsFutureNullCovector`: future null covectors of `(c, v)`.
* `TauCeti.CompressibleEuler.isAcousticalFunction_iff`: acoustical functions are the `C¹` functions
  with future null differentials.
* `TauCeti.CompressibleEuler.isFutureNullCovector_iff_isNull_and_pos`: for `c > 0`, these are the
  covectors that are null for the inverse acoustical form and positive on `(1, v)`.
* `TauCeti.CompressibleEuler.IsFutureNullCovector.apply_nullGenerator_eq_zero`:
  `ζ (1, v - c N) = 0`.
* `TauCeti.CompressibleEuler.apply_sub_smul_waveNormal_le`: among the velocities `w` of the cone,
  `|w - v| ≤ c`, the velocity `v - c N` minimises `ζ (1, w)`, and
  `TauCeti.CompressibleEuler.eq_sub_smul_waveNormal_of_apply_le`: it is the only minimiser.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: acoustical functions and their null generators.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : ℝ × E} {ζ : (ℝ × E) →L[ℝ] ℝ} {a : ℝ}

/-- A covector `ζ` on `ℝ × E` is future null for the sound speed and velocity `κ = (c, v)` when its
spatial part `ζ'` is nonzero and `ζ (1, v) = c |ζ'|`. -/
structure IsFutureNullCovector (κ : ℝ × E) (ζ : (ℝ × E) →L[ℝ] ℝ) : Prop where
  /-- The spatial part of the covector is nonzero. -/
  comp_inr_ne_zero : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0
  /-- The null condition with the future sign, `ζ (1, v) = c |ζ'|`. -/
  apply_eq : ζ (1, κ.2) = κ.1 * ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖

/-- Acoustical functions are the `C¹` functions whose differential is future null everywhere. -/
theorem isAcousticalFunction_iff {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} :
    IsAcousticalFunction κ W u ↔
      ContDiffOn ℝ 1 u W ∧ ∀ p ∈ W, IsFutureNullCovector (κ p) (fderivWithin ℝ u W p) :=
  ⟨fun h ↦ ⟨h.contDiffOn, fun p hp ↦
      ⟨h.fderivWithin_comp_inr_ne_zero p hp, h.fderivWithin_apply_eq p hp⟩⟩,
    fun h ↦ ⟨h.1, fun p hp ↦ (h.2 p hp).comp_inr_ne_zero, fun p hp ↦ (h.2 p hp).apply_eq⟩⟩

namespace IsFutureNullCovector

/-- The norm of the spatial part of a future null covector is positive. -/
theorem norm_comp_inr_pos (h : IsFutureNullCovector κ ζ) :
    0 < ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ :=
  norm_pos_iff.2 h.comp_inr_ne_zero

/-- A future null covector is nonzero. -/
theorem ne_zero (h : IsFutureNullCovector κ ζ) : ζ ≠ 0 := by
  rintro rfl
  exact h.comp_inr_ne_zero (ContinuousLinearMap.zero_comp _)

/-- For a positive sound speed, a future null covector is positive on the material direction
`(1, v)`. In particular the material direction is not characteristic for it. -/
theorem apply_pos (h : IsFutureNullCovector κ ζ) (hc : 0 < κ.1) : 0 < ζ (1, κ.2) := by
  rw [h.apply_eq]
  exact mul_pos hc h.norm_comp_inr_pos

/-- Positive multiples of a future null covector are future null. -/
theorem smul (h : IsFutureNullCovector κ ζ) (ha : 0 < a) : IsFutureNullCovector κ (a • ζ) := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.smul_comp]
    exact smul_ne_zero ha.ne' h.comp_inr_ne_zero
  · rw [smul_apply, smul_eq_mul, h.apply_eq, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg ha.le]
    ring

end IsFutureNullCovector

/-- For a positive sound speed, the future null covectors are the covectors which are null for the
inverse acoustical form and positive on the material direction `(1, v)`. -/
theorem isFutureNullCovector_iff_isNull_and_pos [FiniteDimensional ℝ E] {c : ℝ} {v : E}
    (hc : 0 < c) : IsFutureNullCovector (c, v) ζ ↔
      ((LinearMap.BilinForm.acousticalForm (innerₗ E) c v).dualForm
        (LinearMap.BilinForm.nondegenerate_acousticalForm TauCeti.nondegenerate_inner
          hc.ne')).IsNull ζ ∧ 0 < ζ (1, v) := by
  constructor
  · intro h
    have hpos : 0 < ζ (1, v) := h.apply_pos hc
    refine ⟨(LinearMap.BilinForm.isNull_dualForm_acousticalForm_iff hc h.ne_zero).2 ?_, hpos⟩
    rw [abs_of_pos hpos]
    exact h.apply_eq
  · rintro ⟨h, hpos⟩
    have hζ : ζ ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ hpos
    have heq := (LinearMap.BilinForm.isNull_dualForm_acousticalForm_iff hc hζ).1 h
    rw [abs_of_pos hpos] at heq
    refine ⟨fun h₀ ↦ hpos.ne' ?_, heq⟩
    rw [heq, h₀, norm_zero, mul_zero]

/-- The null generator `(1, v - c N)` is annihilated by the covector: it is tangent to the
fronts. -/
theorem IsFutureNullCovector.apply_nullGenerator_eq_zero [CompleteSpace E]
    (h : IsFutureNullCovector κ ζ) : ζ (1, κ.2 - κ.1 • waveNormal ζ) = 0 := by
  rw [Prod.mk_sub_smul, map_sub, map_smul, h.apply_eq,
    ← norm_mul_inner_waveNormal ζ (waveNormal ζ),
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal h.comp_inr_ne_zero), smul_eq_mul]
  ring

section Cone

variable [CompleteSpace E] {w : E}

/-- Let `N` be the wave normal of a covector `ζ` with spatial part `ζ' ≠ 0`. Then
`ζ (1, w) - ζ (1, v - c N) = |ζ'| (⟪N, w - v⟫ + c)`. -/
private theorem apply_sub_apply_sub_smul_waveNormal
    (h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ζ (1, w) - ζ (1, κ.2 - κ.1 • waveNormal ζ) =
      ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ * (⟪waveNormal ζ, w - κ.2⟫ + κ.1) := by
  have hinner : ⟪waveNormal ζ, w - (κ.2 - κ.1 • waveNormal ζ)⟫ =
      ⟪waveNormal ζ, w - κ.2⟫ + κ.1 := by
    rw [← sub_add, inner_add_right, real_inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (norm_waveNormal h), mul_one]
  rw [← map_sub, Prod.mk_sub_mk, sub_self, ← norm_mul_inner_waveNormal, hinner]

/-- **The null velocity minimises the covector on the cone.** Let `N` be the wave normal of a
covector `ζ`. For all velocities `w` with `|w - v| ≤ c` one has `ζ (1, v - c N) ≤ ζ (1, w)`. For a
future null covector the left side is `0`. -/
theorem apply_sub_smul_waveNormal_le (ζ : (ℝ × E) →L[ℝ] ℝ) (hw : ‖w - κ.2‖ ≤ κ.1) :
    ζ (1, κ.2 - κ.1 • waveNormal ζ) ≤ ζ (1, w) := by
  by_cases h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0
  · rw [← sub_nonneg, ← map_sub, Prod.mk_sub_mk, sub_self, ← norm_mul_inner_waveNormal, h,
      norm_zero, zero_mul]
  · rw [← sub_nonneg, apply_sub_apply_sub_smul_waveNormal h]
    have hCS := (abs_le.1 (abs_real_inner_le_norm (waveNormal ζ) (w - κ.2))).1
    rw [norm_waveNormal h, one_mul] at hCS
    exact mul_nonneg (norm_nonneg _) (by linarith)

/-- **The null velocity is the only minimiser.** Let the covector `ζ` have nonzero spatial part and
the wave normal `N`. If `|w - v| ≤ c` and `ζ (1, w) ≤ ζ (1, v - c N)`, then `w = v - c N`. -/
theorem eq_sub_smul_waveNormal_of_apply_le (h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0)
    (hw : ‖w - κ.2‖ ≤ κ.1) (hle : ζ (1, w) ≤ ζ (1, κ.2 - κ.1 • waveNormal ζ)) :
    w = κ.2 - κ.1 • waveNormal ζ := by
  have hc : 0 ≤ κ.1 := (norm_nonneg _).trans hw
  have hN : ⟪waveNormal ζ, w - κ.2⟫ + κ.1 ≤ 0 := by
    rw [← sub_nonpos, apply_sub_apply_sub_smul_waveNormal h] at hle
    exact nonpos_of_mul_nonpos_right hle (norm_pos_iff.2 h)
  have hCS := (abs_le.1 (abs_real_inner_le_norm (waveNormal ζ) (w - κ.2))).1
  rw [norm_waveNormal h, one_mul] at hCS
  have hnorm : ‖-(κ.1 • waveNormal ζ)‖ = κ.1 := by
    rw [norm_neg, norm_smul, norm_waveNormal h, mul_one, Real.norm_of_nonneg hc]
  have heq : w - κ.2 = -(κ.1 • waveNormal ζ) := by
    refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (hw.trans_eq hnorm.symm) ?_
    have hinner : ⟪waveNormal ζ, w - κ.2⟫ = -κ.1 := by linarith
    rw [hnorm, RCLike.re_to_real, inner_neg_right, real_inner_smul_right, real_inner_comm, hinner]
    ring
  rw [sub_eq_add_neg, ← heq, add_sub_cancel]

end Cone

end TauCeti.CompressibleEuler
