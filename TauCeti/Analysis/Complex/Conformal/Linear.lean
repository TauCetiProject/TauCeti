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
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Conformal real linear maps of the complex line

A symmetric real bilinear form on the complex line invariant under multiplication by `i`
is determined by its value on `(1, 1)`. Thus conformality is independent of the choice
of compatible inner products. A conformal map with positive determinant commutes with
multiplication by `i`.

## Main results

* `ContinuousLinearMap.apply_eq_mul_real_inner_of_I_smul`: a compatible symmetric form is
  a multiple of the Euclidean inner product.
* `Complex.exists_pos_inner_scaling_iff_isConformalMap`: positive inner scaling for compatible
  inner products is equivalent to conformality.
* `IsConformalMap.exists_restrictScalars_eq_of_det_pos`: an orientation-preserving
  similarity is complex linear.

## References

The argument excluding the conjugate-linear branch is adapted from
[LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/RiemannianConformality.lean#L119),
released under the [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Complex
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- A symmetric real bilinear form on the complex line invariant under multiplication by
`i` is a multiple of the Euclidean inner product, with factor given by its value on `(1, 1)`. -/
theorem ContinuousLinearMap.apply_eq_mul_real_inner_of_I_smul
    (g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w : ℂ, g (I • v) (I • w) = g v w) (v w : ℂ) :
    g v w = g 1 1 * ⟪v, w⟫_ℝ := by
  have hcross : g 1 I = 0 := by
    have h := hI 1 I
    simp only [smul_eq_mul, mul_one, I_mul_I, map_neg, hsymm I 1] at h
    linarith
  have hdiag : g I I = g 1 1 := by simpa only [smul_eq_mul, mul_one] using hI 1 1
  have h : g.toBilinForm = g 1 1 • innerₗ ℂ := by
    apply LinearMap.BilinForm.ext_basis basisOneI
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_basisOneI, hdiag, hcross, hsymm I 1, real_inner_comm I]
  exact DFunLike.congr_fun (DFunLike.congr_fun h v) w

/-- An orientation-preserving conformal real linear map of the complex line is complex linear. -/
theorem IsConformalMap.exists_restrictScalars_eq_of_det_pos {A : ℂ →L[ℝ] ℂ}
    (hA : IsConformalMap A) (hd : 0 < (A : ℂ →ₗ[ℝ] ℂ).det) :
    ∃ L : ℂ →L[ℂ] ℂ, L.restrictScalars ℝ = A := by
  rcases hA.is_complex_or_conj_linear with h | ⟨L, hL⟩
  · exact h
  · exfalso
    have hc : A = (L.restrictScalars ℝ).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
      ext v
      simpa using (DFunLike.congr_fun hL (conj v)).symm
    have hdL := LinearMap.det_restrictScalars_nonneg (L : ℂ →ₗ[ℂ] ℂ)
    rw [hc] at hd
    change 0 < (((L.restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ).comp
      ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det at hd
    have hconj : ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det = -1 := det_conjAe
    rw [LinearMap.det_comp, ContinuousLinearMap.coe_restrictScalars, hconj] at hd
    linarith

/-- A continuous real linear map of the complex line is conformal exactly when the pullback of
one compatible inner product is a positive multiple of the other. The forms need only be tested
for positivity on `1` because they are invariant under multiplication by `i`. -/
theorem Complex.exists_pos_inner_scaling_iff_isConformalMap
    (g h : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hg : ∀ v w, g v w = g w v) (hh : ∀ v w, h v w = h w v)
    (hgI : ∀ v w : ℂ, g (I • v) (I • w) = g v w)
    (hhI : ∀ v w : ℂ, h (I • v) (I • w) = h v w)
    (hg₁ : 0 < g 1 1) (hh₁ : 0 < h 1 1) (A : ℂ →L[ℝ] ℂ) :
    (∃ c : ℝ, 0 < c ∧ ∀ v w, h (A v) (A w) = c * g v w) ↔ IsConformalMap A := by
  rw [isConformalMap_iff]
  have hg' := g.apply_eq_mul_real_inner_of_I_smul hg hgI
  have hh' := h.apply_eq_mul_real_inner_of_I_smul hh hhI
  constructor
  · rintro ⟨c, hc, hscale⟩
    refine ⟨c * g 1 1 / h 1 1, by positivity, fun v w ↦ ?_⟩
    have huv := hscale v w
    rw [hg', hh'] at huv
    rw [div_mul_eq_mul_div, eq_div_iff hh₁.ne', mul_comm _ (h 1 1), huv, mul_assoc]
  · rintro ⟨c, hc, hscale⟩
    refine ⟨h 1 1 * c / g 1 1, by positivity, fun v w ↦ ?_⟩
    rw [hh' (A v) (A w), hg' v w, hscale, div_mul_eq_mul_div, eq_div_iff hg₁.ne']
    ring
