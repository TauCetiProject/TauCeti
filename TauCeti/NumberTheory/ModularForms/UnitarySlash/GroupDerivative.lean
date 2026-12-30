/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.ModularForms.UnitarySlash
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# The unitary slash as a function on `GL₂⁺(ℝ)`

For `f : ℍ → ℂ` and a weight `k`, the formula `g ↦ (f |ᵤ g)(i)` defines a function on `GL₂(ℝ)`; on
`GL₂⁺(ℝ)` it is `(det g)^{k/2} j(g, i)^{-k} f(g • i)`. This file proves that it is smooth on
`GL₂⁺(ℝ)` exactly when `f` is smooth, and differentiates it at the identity: along a curve with
velocity `X = (x₀₀ x₀₁; x₁₀ x₁₁)` the derivative is

`(k/2 (x₀₀ - x₁₁) - i k x₁₀) f(i) + (x₀₁ + x₁₀) ∂f/∂x (i) + (x₀₀ - x₁₁) ∂f/∂y (i)`.

As `f |ᵤ (g h) = (f |ᵤ g) |ᵤ h`, the derivatives at any other point `g` of `GL₂⁺(ℝ)` along curves
`g h(s)` are given by the same formula for `f |ᵤ g`.

## Main results

* `TauCeti.contMDiffAt_unitarySlash_apply_I`: the function is `Cⁿ` at `g`, for `det g > 0`, if `f`
  is `Cⁿ` at `g • i`.
* `TauCeti.isSmoothOnUpperHalfPlane_iff_contMDiffAt_unitarySlash`: it is smooth on `GL₂⁺(ℝ)`
  exactly when `f` is smooth.
* `TauCeti.hasDerivAt_unitarySlash_apply_I`: the derivative at the identity.

## Implementation notes

The manifold structure on `GL₂(ℝ)` is the one of the units of the normed algebra of matrices, for
the `ℓ²` operator norm: `open scoped Matrix.Norms.L2Operator` together with the local instance
`Matrix.l2OpNormedAlgebraReal`.
-/

public noncomputable section

open Complex Matrix Topology
open UpperHalfPlane hiding I
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti

open TauCeti.UpperHalfPlane

/-! ### Smoothness -/

section Smooth

variable {g : GL (Fin 2) ℝ} {n : WithTop ℕ∞}

/-- An entry of a matrix, viewed in `ℂ`, is a smooth function of the matrix. -/
private theorem contDiffAt_ofReal_entry (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiffAt ℝ n (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ ((N i j : ℝ) : ℂ)) M :=
  (ofRealCLM.comp
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j))).contDiff.contDiffAt

/-- The formula for `(f |ᵤ g)(i)`, as a function of a matrix `M`, is `Cⁿ` at `g` if `f` is `Cⁿ` at
`g • i`. -/
private theorem contDiffAt_slashFormula (k : ℤ) {f : ℍ → ℂ}
    (hf : ContDiffAt ℝ n (f ∘ ofComplex) ((g • UpperHalfPlane.I : ℍ) : ℂ)) (hg : 0 < g.det.val) :
    ContDiffAt ℝ n (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      ((M.det ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((M 1 0 : ℂ) * I + (M 1 1 : ℂ)) ^ (-k) *
        (f ∘ ofComplex) (((M 0 0 : ℂ) * I + (M 0 1 : ℂ)) * ((M 1 0 : ℂ) * I + (M 1 1 : ℂ))⁻¹))
      (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [← GeneralLinearGroup.val_det_apply]
    exact hg.ne'
  have hdet' : ContDiffAt ℝ n (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (g : Matrix (Fin 2) (Fin 2) ℝ) :=
    ContDiffAt.matrix_det fun i j ↦
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.contDiffAt
  have hD : (g 1 0 : ℂ) * I + (g 1 1 : ℂ) ≠ 0 := by
    simpa only [denom, coe_I] using denom_ne_zero g UpperHalfPlane.I
  have hrow (i : Fin 2) : ContDiffAt ℝ n (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      (M i 0 : ℂ) * I + (M i 1 : ℂ)) (g : Matrix (Fin 2) (Fin 2) ℝ) :=
    ((contDiffAt_ofReal_entry i 0 _).mul contDiffAt_const).add (contDiffAt_ofReal_entry i 1 _)
  have hpow : ContDiffAt ℂ n (fun u : ℂ ↦ u ^ (-k)) ((g 1 0 : ℂ) * I + (g 1 1 : ℂ)) :=
    (AnalyticAt.zpow analyticAt_id hD).contDiffAt
  -- The argument of `f` at `g` is the point `g • i` of the upper half-plane.
  have hpt : ((g 0 0 : ℂ) * I + (g 0 1 : ℂ)) * ((g 1 0 : ℂ) * I + (g 1 1 : ℂ))⁻¹ =
      ((g • UpperHalfPlane.I : ℍ) : ℂ) := by
    rw [coe_smul_of_det_pos hg, num, denom, coe_I, div_eq_mul_inv]
  have hF : ContDiffAt ℝ n (f ∘ ofComplex)
      (((g 0 0 : ℂ) * I + (g 0 1 : ℂ)) * ((g 1 0 : ℂ) * I + (g 1 1 : ℂ))⁻¹) := by
    rwa [hpt]
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) ?_
  · exact ofRealCLM.contDiff.contDiffAt.comp (g : Matrix (Fin 2) (Fin 2) ℝ)
      (hdet'.rpow_const_of_ne hdet)
  · exact (hpow.restrict_scalars ℝ).comp (g : Matrix (Fin 2) (Fin 2) ℝ) (hrow 1)
  · exact ContDiffAt.comp (g := f ∘ ofComplex) (g : Matrix (Fin 2) (Fin 2) ℝ) hF
      ((hrow 0).mul ((hrow 1).inv hD))

/-- **Smoothness on the group**: for `g ∈ GL₂(ℝ)` of positive determinant, if `f` is `Cⁿ` at
`g • i`, then `x ↦ (f |ᵤ x)(i)` is `Cⁿ` at `g`. -/
theorem contMDiffAt_unitarySlash_apply_I (k : ℤ) {f : ℍ → ℂ}
    (hf : ContDiffAt ℝ n (f ∘ ofComplex) ((g • UpperHalfPlane.I : ℍ) : ℂ)) (hg : 0 < g.det.val) :
    ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) n
      (fun x : GL (Fin 2) ℝ ↦ unitarySlash k x f UpperHalfPlane.I) g := by
  refine ((contDiffAt_slashFormula k hf hg).comp_contMDiffAt
    (Units.contMDiff_val (𝕜 := ℝ)).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [GLPos.isOpen.mem_nhds ((mem_glpos g).mpr hg)] with x hx
  replace hx : 0 < x.det.val := (mem_glpos x).mp hx
  rw [unitarySlash_apply_of_det_pos k hx, ← ofComplex_apply (x • UpperHalfPlane.I),
    coe_smul_of_det_pos hx, num, denom, coe_I, div_eq_mul_inv, GeneralLinearGroup.val_det_apply]
  -- Only the compositions with `ofComplex` and with the inclusion of the units remain to be
  -- unfolded.
  rfl

/-- The matrix `(Im w, Re w; 0, 1)`, which moves `i` to `w`, depends smoothly on `w`. -/
private theorem contDiffAt_affineMatrix (w : ℂ) :
    ContDiffAt ℝ n (fun w : ℂ ↦ (!![w.im, w.re; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)) w := by
  have h : (fun w : ℂ ↦ (!![w.im, w.re; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun w ↦ imCLM w • !![1, 0; 0, 0] + reCLM w • !![0, 1; 0, 0] + !![0, 0; 0, 1] := by
    funext w
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h]
  exact ((imCLM.contDiff.contDiffAt.smul contDiffAt_const).add
    (reCLM.contDiff.contDiffAt.smul contDiffAt_const)).add contDiffAt_const

/-- **Smoothness on the group is smoothness on `ℍ`**: `f` is smooth exactly when
`g ↦ (f |ᵤ g)(i)` is smooth on `GL₂⁺(ℝ)`. -/
theorem isSmoothOnUpperHalfPlane_iff_contMDiffAt_unitarySlash (k : ℤ) {f : ℍ → ℂ} :
    IsSmoothOnUpperHalfPlane f ↔ ∀ g : GL (Fin 2) ℝ, 0 < g.det.val →
      ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) ∞
        (fun x : GL (Fin 2) ℝ ↦ unitarySlash k x f UpperHalfPlane.I) g := by
  refine ⟨fun hf _ hg ↦ contMDiffAt_unitarySlash_apply_I k (hf.contDiffAt ⊤ _) hg, fun h ↦ ?_⟩
  refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
  -- The matrix `a τ = (Im τ, Re τ; 0, 1)` satisfies `f τ = (Im τ)^{-k/2} (f |ᵤ a τ)(i)`.
  let a (τ : ℍ) : GL (Fin 2) ℝ := UpperLowerHalfPlane.sectionGL (.ofUpperHalfPlane τ)
  have ha (τ : ℍ) : (a τ : Matrix (Fin 2) (Fin 2) ℝ) = !![(τ : ℂ).im, (τ : ℂ).re; 0, 1] := by
    rw [UpperLowerHalfPlane.coe_sectionGL, UpperLowerHalfPlane.coe_ofUpperHalfPlane]
  have hdet (τ : ℍ) : (a τ).det.val = τ.im := by
    rw [UpperLowerHalfPlane.det_sectionGL, UpperLowerHalfPlane.coe_ofUpperHalfPlane, coe_im]
  have hpos (τ : ℍ) : 0 < (a τ).det.val :=
    UpperLowerHalfPlane.det_sectionGL_ofUpperHalfPlane_pos τ
  have hval (τ : ℍ) : f τ = ((τ.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ) *
      unitarySlash k (a τ) f UpperHalfPlane.I := by
    have hden : denom (a τ) UpperHalfPlane.I = 1 := by simp [denom, ha]
    rw [unitarySlash_apply_of_det_pos k (hpos τ),
      UpperLowerHalfPlane.sectionGL_ofUpperHalfPlane_smul_I, hden, hdet, _root_.one_zpow, mul_one,
      ← mul_assoc, ← ofReal_mul, ← Real.rpow_add τ.im_pos, neg_add_cancel, Real.rpow_zero,
      ofReal_one, one_mul]
  have hF := (h (a z) (hpos z)).contDiffAt_comp_unitsVal_symm
  rw [ha] at hF
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((w.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ)) (z : ℂ) :=
    ofRealCLM.contDiff.contDiffAt.comp (z : ℂ)
      (imCLM.contDiff.contDiffAt.rpow_const_of_ne z.im_ne_zero)
  refine (hr.mul (ContDiffAt.comp (z : ℂ) hF (contDiffAt_affineMatrix z))).congr_of_eventuallyEq ?_
  rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards with τ
  simp only [Function.comp_apply, ofComplex_apply]
  rw [← ha, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, coe_im]
  exact hval τ

end Smooth

/-! ### The derivative at the identity -/

section Derivative

variable {f : ℍ → ℂ} {h : ℝ → GL (Fin 2) ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ}

/-- Along a curve in `GL₂(ℝ)` with velocity `X`, the automorphy factor `c i + d` at `i` moves with
velocity `x₁₀ i + x₁₁`. -/
private theorem hasDerivAt_denom_I (hX : ∀ i j, HasDerivAt (fun s ↦ h s i j) (X i j) 0) :
    HasDerivAt (fun s ↦ denom (h s) (UpperHalfPlane.I : ℂ)) ((X 1 0 : ℂ) * I + X 1 1) 0 := by
  simpa only [denom, coe_I] using
    ((hX 1 0).ofReal_comp.mul_const I).fun_add (hX 1 1).ofReal_comp

/-- Along a curve in `GL₂(ℝ)` through the identity with velocity `X`, the point
`(a i + b) / (c i + d)` moves with velocity `x₀₁ + x₁₀ + (x₀₀ - x₁₁) i`. -/
private theorem hasDerivAt_num_div_denom_I (h0 : h 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun s ↦ h s i j) (X i j) 0) :
    HasDerivAt (fun s ↦ num (h s) (UpperHalfPlane.I : ℂ) / denom (h s) UpperHalfPlane.I)
      ((X 0 1 : ℂ) + X 1 0 + (X 0 0 - X 1 1) * I) 0 := by
  have hN : HasDerivAt (fun s ↦ num (h s) (UpperHalfPlane.I : ℂ))
      ((X 0 0 : ℂ) * I + X 0 1) 0 := by
    simpa only [num, coe_I] using
      ((hX 0 0).ofReal_comp.mul_const I).fun_add (hX 0 1).ofReal_comp
  refine (hN.fun_div (hasDerivAt_denom_I hX) (denom_ne_zero _ _)).congr_deriv ?_
  rw [h0, denom_one, num_one, coe_I]
  linear_combination (-(X 1 0 : ℂ)) * I_sq

/-- **The derivative of `g ↦ (f |ᵤ g)(i)` at the identity.** Let `h` be a curve in `GL₂(ℝ)` with
`h(0) = 1` whose entries have derivatives `x_ij` at `0`, and let `f` be real-differentiable at `i`.
Then `s ↦ (f |ᵤ h(s))(i)` has derivative
`(k/2 (x₀₀ - x₁₁) - i k x₁₀) f(i) + (x₀₁ + x₁₀) ∂f/∂x (i) + (x₀₀ - x₁₁) ∂f/∂y (i)` at `0`. -/
theorem hasDerivAt_unitarySlash_apply_I (k : ℤ) (hf : DifferentiableAt ℝ (f ∘ ofComplex) I)
    (h0 : h 0 = 1) (hX : ∀ i j, HasDerivAt (fun s ↦ h s i j) (X i j) 0) :
    HasDerivAt (fun s ↦ unitarySlash k (h s) f UpperHalfPlane.I)
      (((k : ℂ) / 2 * (X 0 0 - X 1 1) - I * k * X 1 0) * f UpperHalfPlane.I +
        ((X 0 1 + X 1 0) * fderiv ℝ (f ∘ ofComplex) I 1 +
          (X 0 0 - X 1 1) * fderiv ℝ (f ∘ ofComplex) I I)) 0 := by
  have hdet0 : (h 0).det.val = 1 := by simp [h0]
  have hdet : HasDerivAt (fun s ↦ (h s).det.val) (X 0 0 + X 1 1) 0 := by
    simpa [h0, Matrix.trace_fin_two] using Matrix.hasDerivAt_det_of_entries_adjugate hX
  have hD0 : denom (h 0) (UpperHalfPlane.I : ℂ) = 1 := by rw [h0, denom_one]
  have hN0 : num (h 0) (UpperHalfPlane.I : ℂ) = I := by rw [h0, num_one, coe_I]
  -- The three factors `(det h)^{k/2}`, `j(h, i)^{-k}` and `f(h • i)`.
  have hr : HasDerivAt (fun s ↦ (((h s).det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ))
      (((X 0 0 + X 1 1) * ((k : ℝ) / 2) : ℝ) : ℂ) 0 := by
    refine (hdet.rpow_const (p := (k : ℝ) / 2)
      (Or.inl (by rw [hdet0]; exact one_ne_zero))).ofReal_comp.congr_deriv ?_
    rw [hdet0, Real.one_rpow, mul_one]
  have hz : HasDerivAt (fun s ↦ denom (h s) (UpperHalfPlane.I : ℂ) ^ (-k))
      (-(k : ℂ) * ((X 1 0 : ℂ) * I + X 1 1)) 0 := by
    refine ((hasDerivAt_zpow (-k) (denom (h 0) (UpperHalfPlane.I : ℂ))
      (Or.inl (by rw [hD0]; exact one_ne_zero))).comp 0 (hasDerivAt_denom_I hX)).congr_deriv ?_
    rw [hD0, _root_.one_zpow, mul_one, Int.cast_neg]
  have hF : HasFDerivAt (f ∘ ofComplex) (fderiv ℝ (f ∘ ofComplex) I)
      (num (h 0) (UpperHalfPlane.I : ℂ) / denom (h 0) UpperHalfPlane.I) := by
    rw [hD0, hN0, div_one]
    exact hf.hasFDerivAt
  have hL : fderiv ℝ (f ∘ ofComplex) I ((X 0 1 : ℂ) + X 1 0 + (X 0 0 - X 1 1) * I) =
      (X 0 1 + X 1 0) * fderiv ℝ (f ∘ ofComplex) I 1 +
        (X 0 0 - X 1 1) * fderiv ℝ (f ∘ ofComplex) I I := by
    rw [ContinuousLinearMap.apply_eq_re_smul_one_add_im_smul_I]
    simp
  have hfI : f (ofComplex I) = f UpperHalfPlane.I := by rw [← coe_I, ofComplex_apply]
  refine (((hr.mul hz).mul (hF.comp_hasDerivAt 0
    (hasDerivAt_num_div_denom_I h0 hX))).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply, Function.comp_apply, hdet0, hD0, hN0, Real.one_rpow,
      _root_.one_zpow, ofReal_one, div_one, hL, hfI]
    push_cast
    ring
  · filter_upwards [GeneralLinearGroup.eventually_det_pos_of_continuousAt
      (fun i j ↦ (hX i j).continuousAt) (hdet0 ▸ one_pos)] with s hs
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [unitarySlash_apply_of_det_pos k hs, ← coe_smul_of_det_pos hs, ofComplex_apply]

end Derivative

end TauCeti
