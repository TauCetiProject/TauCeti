/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Conformal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.TwoDim
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Conformal real linear maps of the complex line

A symmetric real bilinear form on the complex line invariant under multiplication by `i`
is determined by its value on `(1, 1)`. Thus conformality is independent of the choice
of compatible inner products. A conformal map with positive determinant commutes with
multiplication by `i`.

## Main results

* `ContinuousLinearMap.apply_eq_mul_real_inner_of_I_smul`: a compatible symmetric form is
  a multiple of the Euclidean inner product.
* `ContinuousLinearMap.isConformalMap_iff_exists_pos_inner_scaling` characterizes conformality
  by positive scaling of compatible inner products.
* `IsConformalMap.exists_restrictScalars_eq_of_det_pos`: an orientation-preserving
  similarity is complex linear.

## References

The argument excluding the conjugate-linear branch is adapted from
[LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RiemannianConformality.lean#L119),
released under the [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Complex
open scoped InnerProductSpace

noncomputable section

open TauCeti.AlmostComplexStructure in
/-- A symmetric real bilinear form on the complex line invariant under multiplication by
`i` is a multiple of the Euclidean inner product, with factor given by its value on `(1, 1)`. -/
theorem ContinuousLinearMap.apply_eq_mul_real_inner_of_I_smul
    (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w : ℂ, g (I • v) (I • w) = g v w) (v w : ℂ) :
    g v w = g 1 1 * ⟪v, w⟫_ℝ := by
  let := Complex.finrank_real_complex_fact
  have h := norm_sq_smul_bilinForm_eq_smul_innerₗ (J := ofComplexModule ℂ) (B := g.toBilinForm)
    real_inner_ofComplexModule_ofComplexModule ⟨hsymm⟩
    (by simpa only [ofComplexModule_apply, ContinuousLinearMap.toBilinForm_apply] using hI) 1
  simpa only [norm_one, one_pow, one_smul, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul] using LinearMap.congr_fun₂ h v w

/-- An orientation-preserving conformal real linear map of the complex line is complex linear. -/
theorem IsConformalMap.exists_restrictScalars_eq_of_det_pos {A : ℂ →L[ℝ] ℂ}
    (hA : IsConformalMap A) (hd : 0 < A.det) :
    ∃ L : ℂ →L[ℂ] ℂ, L.restrictScalars ℝ = A := by
  rcases hA.is_complex_or_conj_linear with h | ⟨L, hL⟩
  · exact h
  · exfalso
    have hdL : 0 ≤ (L.restrictScalars ℝ).det :=
      LinearMap.det_restrictScalars_nonneg (L : ℂ →ₗ[ℂ] ℂ)
    rw [hL, ContinuousLinearMap.det_comp, det_conjCLE] at hdL
    linarith

/-- A continuous real linear map of the complex line is conformal exactly when the pullback of
one compatible inner product is a positive multiple of the other. The forms need only be tested
for positivity on `1` because they are invariant under multiplication by `i`. -/
theorem ContinuousLinearMap.isConformalMap_iff_exists_pos_inner_scaling
    (A : ℂ →L[ℝ] ℂ) (g h : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hg : ∀ v w, g v w = g w v) (hh : ∀ v w, h v w = h w v)
    (hgI : ∀ v w : ℂ, g (I • v) (I • w) = g v w)
    (hhI : ∀ v w : ℂ, h (I • v) (I • w) = h v w)
    (hg₁ : 0 < g 1 1) (hh₁ : 0 < h 1 1) :
    IsConformalMap A ↔ ∃ c : ℝ, 0 < c ∧ ∀ v w, h (A v) (A w) = c * g v w := by
  rw [isConformalMap_iff]
  have hg' := g.apply_eq_mul_real_inner_of_I_smul hg hgI
  have hh' := h.apply_eq_mul_real_inner_of_I_smul hh hhI
  constructor
  · rintro ⟨c, hc, hscale⟩
    refine ⟨h 1 1 * c / g 1 1, by positivity, fun v w ↦ ?_⟩
    rw [hh' (A v) (A w), hg' v w, hscale]
    field_simp [hg₁.ne']
  · rintro ⟨c, hc, hscale⟩
    refine ⟨c * g 1 1 / h 1 1, by positivity, fun v w ↦ ?_⟩
    have huv := hscale v w
    rw [hg', hh'] at huv
    field_simp [hh₁.ne']
    linear_combination huv
