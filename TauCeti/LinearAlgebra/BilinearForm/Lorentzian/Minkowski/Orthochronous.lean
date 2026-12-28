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

An isometry of the Minkowski form on `ℝ × E` preserves the Lorentz form, `t² - ‖x‖²` and the trace
of bilinear maps against the Minkowski form, and an orthochronous one preserves the open future cone
`‖x‖ < t`.

## Main results

* `TauCeti.lorentzForm_map_of_mem_isometryGroup`: isometries preserve the Lorentz form.
* `TauCeti.sq_sub_sq_norm_map_of_mem_isometryGroup`: isometries preserve `t² - ‖x‖²`.
* `TauCeti.apply_sub_sum_apply_map_of_mem_isometryGroup`: isometries preserve the trace
  `B(e₀, e₀) - ∑ᵢ B(fᵢ, fᵢ)` of a bilinear map `B` in an orthonormal frame `e₀ = (1, 0)`,
  `fᵢ = (0, bᵢ)`.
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

/-- An isometry `g` of the Minkowski form preserves the trace of a bilinear map `B` against the
Minkowski form: in an orthonormal frame `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)` of `ℝ × E`,

`B(g e₀, g e₀) - ∑ᵢ B(g fᵢ, g fᵢ) = B(e₀, e₀) - ∑ᵢ B(fᵢ, fᵢ)`.

For the second derivative of a function on `ℝ × E` this is the invariance of the wave operator
`∂ₜ² - Δ` under Lorentz transformations. No symmetry of `B` is needed. -/
theorem apply_sub_sum_apply_map_of_mem_isometryGroup {ι F : Type*} [Fintype ι] [AddCommGroup F]
    [Module ℝ F] (g : (minkowskiForm E).isometryGroup) (b : OrthonormalBasis ι ℝ E)
    (B : ℝ × E →ₗ[ℝ] ℝ × E →ₗ[ℝ] F) :
    B ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (1, 0)) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (1, 0)) -
        ∑ i, B ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (0, b i)) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (0, b i)) =
      B (1, 0) (1, 0) - ∑ i, B (0, b i) (0, b i) := by
  set G : (ℝ × E) ≃ₗ[ℝ] ℝ × E := (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E)
  -- Expanding the first argument of `B` in the frame `e₀, fᵢ`.
  have h₁ (x y : ℝ × E) : B x y = -(lorentzForm x (1, 0) • B (1, 0) y -
      ∑ j, lorentzForm x (0, b j) • B (0, b j) y) := by
    have h := lorentzForm_smul_sub_sum_eq_neg x b (B.flip y)
    simp only [LinearMap.flip_apply] at h
    rw [h, neg_neg]
  -- Expanding `c` in the frame `g e₀, g fᵢ`, which is again orthonormal.
  have h₂ (c : ℝ × E) : lorentzForm (G (1, 0)) c • G (1, 0) -
      ∑ i, lorentzForm (G (0, b i)) c • G (0, b i) = -c := by
    have hη (a : ℝ × E) : lorentzForm (G a) c = lorentzForm (G.symm c) a := by
      rw [← lorentzForm_map_of_mem_isometryGroup g (G.symm c) a, lorentzForm_comm,
        LinearEquiv.apply_symm_apply]
    have h := lorentzForm_smul_sub_sum_eq_neg (G.symm c) b G.toLinearMap
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    simp_rw [hη]
    exact h
  have h₃ (c : ℝ × E) : B c c = -(lorentzForm (G (1, 0)) c • B c (G (1, 0)) -
      ∑ i, lorentzForm (G (0, b i)) c • B c (G (0, b i))) := by
    have h := congrArg (B c) (h₂ c)
    simp only [map_sub, map_smul, map_sum, map_neg] at h
    rw [h, neg_neg]
  rw [h₁ (G (1, 0)), Finset.sum_congr rfl fun i _ ↦ h₁ (G (0, b i)) (G (0, b i)), h₃ (1, 0),
    Finset.sum_congr rfl fun j _ ↦ h₃ (0, b j)]
  simp only [Finset.sum_sub_distrib, neg_sub]
  rw [Finset.sum_comm (f := fun i j ↦ lorentzForm (G (0, b i)) (0, b j) • B (0, b j) (G (0, b i)))]
  abel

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
