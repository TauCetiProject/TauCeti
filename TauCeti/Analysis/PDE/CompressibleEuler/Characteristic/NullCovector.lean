/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.SoundCone
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Future null covectors of a sound cone

Let `(c, v)` be a sound speed and a velocity on a real inner product space `E`. A covector `ζ` on
the spacetime `ℝ × E`, with time component `ζ₀ = ζ (1, 0)` and spatial part `ζ' = ζ ∘ ι`, is
*future null* when

    ζ' ≠ 0        and        ζ (1, v) = ζ₀ + v · ζ' = c |ζ'|.

Future null covectors are the conormals of the fronts of sound waves: an acoustical function is a
`C¹` function whose differential is future null at every point. The direction of propagation is
read off from the unit vector `N = ζ' / |ζ'|`, the *wave normal*, and the vector `(1, v - c N)`
is annihilated by `ζ`: it is the null generator.

## Main declarations

* `TauCeti.CompressibleEuler.IsFutureNullCovector`: future null covectors of `(c, v)`.
* `TauCeti.CompressibleEuler.isAcousticalFunction_iff`: acoustical functions are the `C¹` functions
  with future null differentials.
* `TauCeti.CompressibleEuler.isFutureNullCovector_iff_isNull_and_pos`: for `c > 0`, these are the
  covectors that are null for the inverse acoustical form and positive on `(1, v)`.
* `TauCeti.CompressibleEuler.waveNormal`: the unit vector `N = ζ' / |ζ'|`.
* `TauCeti.CompressibleEuler.IsFutureNullCovector.apply_generator`: `ζ (1, v - c N) = 0`.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: acoustical functions and their null generators.
-/

public section

open Set InnerProductSpace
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
  · change a * ζ (1, κ.2) = _
    rw [h.apply_eq, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg ha.le]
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

/-! ### The wave normal -/

section WaveNormal

variable [CompleteSpace E]

/-- The wave normal `N = ζ' / |ζ'|` of a covector `ζ` on `ℝ × E`, where `ζ'` is the vector of `E`
representing the spatial part of `ζ`. It is `0` if the spatial part vanishes. -/
noncomputable def waveNormal (ζ : (ℝ × E) →L[ℝ] ℝ) : E :=
  ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹ •
    (toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E))

/-- The formula `ζ' / |ζ'|` for the wave normal. -/
theorem waveNormal_def (ζ : (ℝ × E) →L[ℝ] ℝ) :
    waveNormal ζ = ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹ •
      (toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)) := (rfl)

/-- The wave normal of a covector with nonzero spatial part is a unit vector. -/
theorem norm_waveNormal (h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ‖waveNormal ζ‖ = 1 := by
  rw [waveNormal_def, norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The spatial part of a covector is `|ζ'| ⟪N, ·⟫`. -/
theorem norm_mul_inner_waveNormal (ζ : (ℝ × E) →L[ℝ] ℝ) (w : E) :
    ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ * ⟪waveNormal ζ, w⟫ = ζ (0, w) := by
  by_cases h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0
  · rw [h, norm_zero, zero_mul]
    exact (DFunLike.congr_fun h w).symm
  · rw [waveNormal_def, real_inner_smul_left, inner_toDual_symm_comp_inr,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.2 h)]

/-- If the spatial part of `ζ` is `a ⟪N, ·⟫`, then it is represented by the vector `a N`. -/
private theorem toDual_symm_eq_smul {N : E} (h : ∀ w, ζ (0, w) = a * ⟪N, w⟫) :
    (toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)) = a • N :=
  ext_inner_right ℝ fun w ↦ by rw [inner_toDual_symm_comp_inr, h, real_inner_smul_left]

/-- If the spatial part of `ζ` is `a ⟪N, ·⟫` with `N` a unit vector and `a ≥ 0`, then its norm is
`a`. -/
theorem norm_comp_inr_eq {N : E} (ha : 0 ≤ a) (hN : ‖N‖ = 1) (h : ∀ w, ζ (0, w) = a * ⟪N, w⟫) :
    ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ = a := by
  rw [← (toDual ℝ E).symm.norm_map (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)),
    toDual_symm_eq_smul h, norm_smul, hN, mul_one, Real.norm_of_nonneg ha]

/-- If the spatial part of `ζ` is `a ⟪N, ·⟫` with `N` a unit vector and `a > 0`, then its wave
normal is `N`. -/
theorem waveNormal_eq {N : E} (ha : 0 < a) (hN : ‖N‖ = 1) (h : ∀ w, ζ (0, w) = a * ⟪N, w⟫) :
    waveNormal ζ = N := by
  rw [waveNormal_def, norm_comp_inr_eq ha.le hN h, toDual_symm_eq_smul h, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul]

/-- The wave normal only depends on the direction of the covector. -/
theorem waveNormal_smul (ha : 0 < a) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    waveNormal (a • ζ) = waveNormal ζ := by
  by_cases h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0
  · simp [waveNormal_def, ContinuousLinearMap.smul_comp, h]
  · refine waveNormal_eq (mul_pos ha (norm_pos_iff.2 h)) (norm_waveNormal h) fun w ↦ ?_
    change a * ζ (0, w) = _
    rw [← norm_mul_inner_waveNormal ζ w, mul_assoc]

/-- The null generator `(1, v - c N)` is annihilated by the covector: it is tangent to the
fronts. -/
theorem IsFutureNullCovector.apply_generator (h : IsFutureNullCovector κ ζ) :
    ζ (1, κ.2 - κ.1 • waveNormal ζ) = 0 := by
  have hsplit : ((1 : ℝ), κ.2 - κ.1 • waveNormal ζ) =
      (1, κ.2) - κ.1 • ((0 : ℝ), waveNormal ζ) :=
    Prod.ext (by simp) (by simp)
  rw [hsplit, map_sub, map_smul, h.apply_eq,
    ← norm_mul_inner_waveNormal ζ (waveNormal ζ), real_inner_self_eq_norm_sq,
    norm_waveNormal h.comp_inr_ne_zero, smul_eq_mul]
  ring

/-- The null generator of a function is `(1, v - c N)`, with `N` the wave normal of its
differential. -/
theorem nullGenerator_eq_waveNormal (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ)
    (p : ℝ × E) : nullGenerator κ W u p =
      (1, (κ p).2 - (κ p).1 • waveNormal (fderivWithin ℝ u W p)) := by
  rw [nullGenerator_def, LinearIsometryEquiv.norm_map, waveNormal_def, mul_smul]

end WaveNormal

end TauCeti.CompressibleEuler
