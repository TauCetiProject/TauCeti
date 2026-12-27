/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Orthochronous

/-!
# Isometries of the Minkowski form in coordinates

An isometry of the Minkowski form on `ℝ × E` preserves the Lorentz form and `t² - ‖x‖²`, and an
orthochronous one preserves the open future cone `‖x‖ < t`.

## Main results

* `TauCeti.lorentzForm_map_of_mem_isometryGroup`: isometries preserve the Lorentz form.
* `TauCeti.sq_sub_sq_norm_map_of_mem_isometryGroup`: isometries preserve `t² - ‖x‖²`.
* `TauCeti.norm_snd_lt_fst_map_iff_of_mem_orthochronousSubgroup`: `g v` is in the open future cone
  exactly when `v` is, for an orthochronous isometry `g`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- High priority: otherwise `lorentzForm_apply` unfolds the left-hand side first.
/-- An isometry of the Minkowski form preserves the Lorentz form. -/
@[simp high]
theorem lorentzForm_map_of_mem_isometryGroup (g : (minkowskiForm E).isometryGroup)
    (a b : ℝ × E) :
    lorentzForm ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) a) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) b) =
      lorentzForm a b := by
  simpa only [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply] using
    LinearMap.isometryGroup_map_app (minkowskiForm E) g a b

/-- An isometry of the Minkowski form preserves `t² - ‖x‖²`. -/
@[simp]
theorem sq_sub_sq_norm_map_of_mem_isometryGroup (g : (minkowskiForm E).isometryGroup)
    (v : ℝ × E) :
    ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v).1 ^ 2 - ‖((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v).2‖ ^ 2 =
      v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  have h := LinearMap.isometryGroup_map_app _ g v v
  rw [minkowskiForm_apply_self, minkowskiForm_apply_self] at h
  linarith

/-- An orthochronous isometry `g` of the Minkowski form preserves the open future cone `‖x‖ < t`:
the vector `g v` is in the cone exactly when `v` is. -/
theorem norm_snd_lt_fst_map_iff_of_mem_orthochronousSubgroup
    {g : (minkowskiForm E).isometryGroup}
    (hg : g ∈ (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E))) (v : ℝ × E) :
    ‖((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v).2‖ < ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v).1 ↔ ‖v.2‖ < v.1 := by
  have h := (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E).injective.mem_set_image
    (s := (minkowskiForm E).timeCone ((1 : ℝ), (0 : E))) (a := v)
  rw [LinearMap.BilinForm.mem_orthochronousSubgroup_iff.mp hg,
    timeCone_minkowskiForm_of_pos one_pos] at h
  exact h

end TauCeti
