/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Dual.InnerSL
import TauCeti.Analysis.InnerProductSpace.Normalize

/-!
# The wave normal of a covector

Let `ζ` be a covector on the spacetime `ℝ × E`, for a real Hilbert space `E`, and let `ζ'` be the
vector of `E` which represents its spatial part `w ↦ ζ (0, w)`. The *wave normal* of `ζ` is the unit
vector `N = ζ' / |ζ'|`. For the differential of a function `u` it is the unit normal of the level
sets of `u` in the time slices, pointing toward increasing `u`.

## Main declarations

* `TauCeti.CompressibleEuler.waveNormal`: the wave normal.
* `TauCeti.CompressibleEuler.inner_waveNormal`: `⟪N, w⟫ = |ζ'|⁻¹ ζ (0, w)`.
* `TauCeti.CompressibleEuler.waveNormal_eq_zero_iff`: `N = 0` exactly when `ζ' = 0`.
* `TauCeti.CompressibleEuler.norm_mul_inner_waveNormal`: the spatial part of `ζ` is `|ζ'| ⟪N, ·⟫`.
* `TauCeti.CompressibleEuler.waveNormal_eq_normalize`: if `ζ (0, w) = ⟪g, w⟫`, the wave normal is
  `g / |g|`.
* `TauCeti.CompressibleEuler.contDiffAt_waveNormal`: the wave normal is a smooth function of
  covectors with nonzero spatial part, hence continuous along continuous families of such covectors
  (`ContinuousOn.waveNormal`).

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867, §2.1.
-/

public section

open InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ζ : (ℝ × E) →L[ℝ] ℝ}

/-- The wave normal `N = ζ' / |ζ'|` of a covector `ζ` on `ℝ × E`, where `ζ'` is the vector of `E`
representing the spatial part of `ζ`. It is `0` if the spatial part vanishes. -/
noncomputable def waveNormal (ζ : (ℝ × E) →L[ℝ] ℝ) : E :=
  NormedSpace.normalize ((toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)))

/-- The wave normal is the normalized vector representing the spatial part of the covector. -/
theorem waveNormal_def (ζ : (ℝ × E) →L[ℝ] ℝ) : waveNormal ζ =
    NormedSpace.normalize ((toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E))) := (rfl)

/-- The wave normal vanishes exactly when the spatial part of the covector does. -/
@[simp]
theorem waveNormal_eq_zero_iff :
    waveNormal ζ = 0 ↔ ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0 := by
  rw [waveNormal_def, NormedSpace.normalize_eq_zero_iff, LinearIsometryEquiv.map_eq_zero_iff]

/-- The inner product with the wave normal is the spatial part of the covector divided by its norm.
Both sides are `0` if the spatial part vanishes. -/
theorem inner_waveNormal (ζ : (ℝ × E) →L[ℝ] ℝ) (w : E) :
    ⟪waveNormal ζ, w⟫ = ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹ * ζ (0, w) := by
  rw [waveNormal_def, NormedSpace.normalize, real_inner_smul_left, LinearIsometryEquiv.norm_map,
    inner_toDual_symm_comp_inr]

/-- The wave normal of a covector with nonzero spatial part is a unit vector. -/
@[simp]
theorem norm_waveNormal (h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ‖waveNormal ζ‖ = 1 :=
  NormedSpace.norm_normalize ((map_ne_zero_iff _ (toDual ℝ E).symm.injective).2 h)

/-- The spatial part of a covector is `|ζ'| ⟪N, ·⟫`. -/
theorem norm_mul_inner_waveNormal (ζ : (ℝ × E) →L[ℝ] ℝ) (w : E) :
    ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ * ⟪waveNormal ζ, w⟫ = ζ (0, w) := by
  rw [← real_inner_smul_left, ← (toDual ℝ E).symm.norm_map, waveNormal_def,
    NormedSpace.norm_smul_normalize, inner_toDual_symm_comp_inr]

/-- If the spatial part of `ζ` is `⟪g, ·⟫`, then its wave normal is `g / |g|`. -/
theorem waveNormal_eq_normalize {g : E} (h : ∀ w, ζ (0, w) = ⟪g, w⟫) :
    waveNormal ζ = NormedSpace.normalize g := by
  rw [waveNormal_def, toDual_symm_comp_inr_eq h]

/-- The wave normal does not change when the covector is multiplied by a positive number. -/
theorem waveNormal_smul_of_pos {a : ℝ} (ha : 0 < a) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    waveNormal (a • ζ) = waveNormal ζ := by
  rw [waveNormal_eq_normalize (ζ := a • ζ)
    (g := a • (toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E))) fun w ↦ ?_,
    NormedSpace.normalize_smul_of_pos ha, waveNormal_def]
  rw [real_inner_smul_left, inner_toDual_symm_comp_inr, smul_apply, smul_eq_mul]

/-- The wave normal is a smooth function of the covector where the spatial part does not
vanish. -/
theorem contDiffAt_waveNormal {n : ℕ∞ω} (h : ζ.comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ContDiffAt ℝ n waveNormal ζ := by
  have hg : ContDiff ℝ n fun ξ : (ℝ × E) →L[ℝ] ℝ ↦
      (toDual ℝ E).symm (ξ.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    (toDual ℝ E).symm.contDiff.comp (contDiff_id.clm_comp contDiff_const)
  have h₀ : (toDual ℝ E).symm (ζ.comp (ContinuousLinearMap.inr ℝ ℝ E)) ≠ 0 :=
    (map_ne_zero_iff _ (toDual ℝ E).symm.injective).2 h
  exact (NormedSpace.contDiffAt_normalize h₀).comp ζ hg.contDiffAt

/-- The wave normals of a continuous family of covectors with nonzero spatial parts are
continuous. -/
theorem _root_.ContinuousOn.waveNormal {T : Type*} [TopologicalSpace T] {t : Set T}
    {ξ : T → (ℝ × E) →L[ℝ] ℝ} (hξ : ContinuousOn ξ t)
    (hne : ∀ q ∈ t, (ξ q).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    ContinuousOn (fun q ↦ waveNormal (ξ q)) t := fun q hq ↦
  (contDiffAt_waveNormal (n := 0) (hne q hq)).continuousAt.comp_continuousWithinAt (hξ q hq)

end TauCeti.CompressibleEuler
