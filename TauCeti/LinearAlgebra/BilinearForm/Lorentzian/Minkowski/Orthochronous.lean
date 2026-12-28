/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Orthochronous
import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# Isometries of the Minkowski form in coordinates

An isometry of the Minkowski form on `ℝ × E` preserves the Lorentz form, `t² - ‖x‖²` and the trace
of bilinear maps against the Minkowski form, and an orthochronous one preserves the open future cone
`‖x‖ < t`. In an orthonormal frame `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)`, where the Minkowski form takes the
values `-1` and `1`, the trace of a bilinear map `B` is `-B(e₀, e₀) + ∑ᵢ B(fᵢ, fᵢ)`.

## Main results

* `TauCeti.lorentzForm_map_of_mem_isometryGroup`: isometries preserve the Lorentz form.
* `TauCeti.sq_sub_sq_norm_map_of_mem_isometryGroup`: isometries preserve `t² - ‖x‖²`.
* `TauCeti.apply_sub_sum_apply_map_of_mem_isometryGroup`: isometries preserve
  `B(e₀, e₀) - ∑ᵢ B(fᵢ, fᵢ)`, the negative of the trace of a bilinear map `B` against the
  Minkowski form, in an orthonormal frame `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)`.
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

/-- An isometry `g` of the Minkowski form preserves the negative of the trace of a bilinear map
`B` against the Minkowski form, which in an orthonormal frame `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)` of
`ℝ × E` is `B(e₀, e₀) - ∑ᵢ B(fᵢ, fᵢ)`:

`B(g e₀, g e₀) - ∑ᵢ B(g fᵢ, g fᵢ) = B(e₀, e₀) - ∑ᵢ B(fᵢ, fᵢ)`.

For the second derivative of a function on `ℝ × E` this is the invariance of the wave operator
`∂ₜ² - Δ` under Lorentz transformations. No symmetry of `B` is needed. -/
theorem apply_sub_sum_apply_map_of_mem_isometryGroup {ι F : Type*} [Fintype ι] [AddCommGroup F]
    [Module ℝ F] (g : (minkowskiForm E).isometryGroup) (b : OrthonormalBasis ι ℝ E)
    (B : ℝ × E →ₗ[ℝ] ℝ × E →ₗ[ℝ] F) :
    B ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (1, 0)) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (1, 0)) -
        ∑ i, B ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (0, b i)) ((g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) (0, b i)) =
      B (1, 0) (1, 0) - ∑ i, B (0, b i) (0, b i) := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  -- The trace against the Minkowski form, in the orthogonal basis `e₀, fᵢ`, is the negative of
  -- `C(e₀, e₀) - ∑ᵢ C(fᵢ, fᵢ)`; an isometry preserves it.
  have hc : (minkowskiForm E).IsOrthoᵢ ((Module.Basis.singleton Unit ℝ).prod b.toBasis) := by
    rintro (i | i) (j | j) hij <;>
      simp only [Function.onFun, Module.Basis.prod_apply, minkowskiForm_apply]
    · exact absurd (Subsingleton.elim i j) fun h ↦ hij (congrArg Sum.inl h)
    · simp
    · simp
    · simpa using b.orthonormal.2 fun h ↦ hij (congrArg Sum.inr h)
  have htr (C : LinearMap.BilinMap ℝ (ℝ × E) F) :
      (minkowskiForm E).traceOf nondegenerate_minkowskiForm C =
        -(C (1, 0) (1, 0) - ∑ i, C (0, b i) (0, b i)) := by
    rw [LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ C _ hc, Fintype.sum_sum_type]
    simp [Module.Basis.prod_apply, b.orthonormal.1, sub_eq_neg_add]
  have h := LinearMap.BilinForm.traceOf_eq_of_linearEquiv (minkowskiForm E)
    (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) nondegenerate_minkowskiForm nondegenerate_minkowskiForm
    (LinearMap.isometryGroup_map_app _ g) (C := B.compl₁₂ (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toLinearMap
      (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E).toLinearMap) (C' := B) fun _ _ ↦ rfl
  rw [htr, htr, neg_inj] at h
  simpa using h.symm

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
