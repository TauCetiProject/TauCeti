/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.NumberTheory.ModularForms.RaisingLowering.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The unitary slash as a function on `GL₂⁺(ℝ)`

For `f : ℍ → ℂ` and a weight `k`, the formula `g ↦ (f |ᵤ g)(i)` defines a function on `GL₂(ℝ)`; on
`GL₂⁺(ℝ)` it is `(det g)^{k/2} j(g, i)^{-k} f(g • i)`. This file proves that it is smooth on
`GL₂⁺(ℝ)` if `f` is smooth, and differentiates it at the identity: along a curve with velocity
`X = (x₀₀ x₀₁; x₁₀ x₁₁)` the derivative is

`(k/2 (x₀₀ - x₁₁) - i k x₁₀) f(i) + (x₀₁ + x₁₀) ∂f/∂x (i) + (x₀₀ - x₁₁) ∂f/∂y (i)`.

As `f |ᵤ (g h) = (f |ᵤ g) |ᵤ h`, the derivatives at any other point `g` of `GL₂⁺(ℝ)` along curves
`g h(s)` are given by the same formula for `f |ᵤ g`.

## Main results

* `TauCeti.contMDiffAt_unitarySlash_apply_I`: smoothness at every `g` with `det g > 0`.
* `TauCeti.isSmoothOnUpperHalfPlane_iff_contMDiffAt_unitarySlash`: conversely, smoothness of this
  function on `GL₂⁺(ℝ)` implies that of `f`.
* `TauCeti.hasDerivAt_unitarySlash_apply_I`: the derivative at the identity.
* `TauCeti.loweringOperator_apply_I`, `TauCeti.raisingOperator_apply_I`: the lowering and raising
  operators at `i` in the coordinates `x` and `y`.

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

variable {g : GL (Fin 2) ℝ}

/-- An entry of a matrix, viewed in `ℂ`, is a smooth function of the matrix. -/
private theorem contDiffAt_ofReal_entry (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiffAt ℝ ∞ (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ ((N i j : ℝ) : ℂ)) M :=
  (ofRealCLM.comp
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j))).contDiff.contDiffAt

/-- The determinant of a `2 × 2` matrix is a smooth function of the matrix. -/
private theorem contDiffAt_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiffAt ℝ ∞ (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N.det) M := by
  have h (i j : Fin 2) : ContDiffAt ℝ ∞ (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N i j) M :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.contDiffAt
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- The formula for `(f |ᵤ g)(i)`, as a function of a matrix `M`, is smooth at `g`. -/
private theorem contDiffAt_slashFormula (k : ℤ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : 0 < g.det.val) :
    ContDiffAt ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      ((M.det ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((M 1 0 : ℂ) * I + (M 1 1 : ℂ)) ^ (-k) *
        (f ∘ ofComplex) (((M 0 0 : ℂ) * I + (M 0 1 : ℂ)) * ((M 1 0 : ℂ) * I + (M 1 1 : ℂ))⁻¹))
      (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [← GeneralLinearGroup.val_det_apply]
    exact hg.ne'
  have hD : (g 1 0 : ℂ) * I + (g 1 1 : ℂ) ≠ 0 := denom_ne_zero g UpperHalfPlane.I
  have hrow (i : Fin 2) : ContDiffAt ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      (M i 0 : ℂ) * I + (M i 1 : ℂ)) (g : Matrix (Fin 2) (Fin 2) ℝ) :=
    ((contDiffAt_ofReal_entry i 0 _).mul contDiffAt_const).add (contDiffAt_ofReal_entry i 1 _)
  have hpow : ContDiffAt ℂ ∞ (fun u : ℂ ↦ u ^ (-k)) ((g 1 0 : ℂ) * I + (g 1 1 : ℂ)) :=
    (AnalyticAt.zpow analyticAt_id hD).contDiffAt
  -- The argument of `f` at `g` is the point `g • i` of the upper half-plane.
  have hpt : ((g 0 0 : ℂ) * I + (g 0 1 : ℂ)) * ((g 1 0 : ℂ) * I + (g 1 1 : ℂ))⁻¹ =
      ((g • UpperHalfPlane.I : ℍ) : ℂ) := by
    rw [coe_smul_of_det_pos hg, num, denom, coe_I, div_eq_mul_inv]
  have hF : ContDiffAt ℝ ∞ (f ∘ ofComplex)
      (((g 0 0 : ℂ) * I + (g 0 1 : ℂ)) * ((g 1 0 : ℂ) * I + (g 1 1 : ℂ))⁻¹) := by
    rw [hpt]
    exact hf.contDiffAt ⊤ _
  refine ContDiffAt.mul (ContDiffAt.mul ?_ ?_) ?_
  · exact ofRealCLM.contDiff.contDiffAt.comp (g : Matrix (Fin 2) (Fin 2) ℝ)
      ((contDiffAt_det _).rpow_const_of_ne hdet)
  · exact (hpow.restrict_scalars ℝ).comp (g : Matrix (Fin 2) (Fin 2) ℝ) (hrow 1)
  · exact ContDiffAt.comp (g := f ∘ ofComplex) (g : Matrix (Fin 2) (Fin 2) ℝ) hF
      ((hrow 0).mul ((hrow 1).inv hD))

/-- The determinant of an element of `GL₂(ℝ)` near an element of positive determinant is
positive. -/
theorem eventually_det_pos (hg : 0 < g.det.val) : ∀ᶠ x : GL (Fin 2) ℝ in 𝓝 g, 0 < x.det.val :=
  (Units.continuous_val.comp GeneralLinearGroup.continuous_det).continuousAt.eventually
    (lt_mem_nhds hg)

/-- **Smoothness on the group**: if `f` is smooth on `ℍ`, then `g ↦ (f |ᵤ g)(i)` is smooth at every
element of `GL₂(ℝ)` of positive determinant. -/
theorem contMDiffAt_unitarySlash_apply_I (k : ℤ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : 0 < g.det.val) :
    ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) ∞
      (fun x : GL (Fin 2) ℝ ↦ unitarySlash k x f UpperHalfPlane.I) g := by
  refine ((contDiffAt_slashFormula k hf hg).comp_contMDiffAt
    (Units.contMDiff_val (𝕜 := ℝ)).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_pos hg] with x hx
  rw [unitarySlash_apply_of_det_pos k hx, ← ofComplex_apply (x • UpperHalfPlane.I),
    coe_smul_of_det_pos hx, num, denom, coe_I, div_eq_mul_inv, GeneralLinearGroup.val_det_apply]
  -- Only the compositions with `ofComplex` and with the inclusion of the units remain to be
  -- unfolded.
  rfl

/-- A function on the units of `M₂(ℝ)` that is smooth at `g`, read on matrices, is smooth at `g`. -/
private theorem contDiffAt_comp_unitsVal_symm {F : GL (Fin 2) ℝ → ℂ}
    (hF : ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) 𝓘(ℝ, ℂ) ∞ F g) :
    ContDiffAt ℝ ∞
      (F ∘ (Units.isOpenEmbedding_val.toOpenPartialHomeomorph
        (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).symm)
      (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (n := ∞)
    (Units.isOpenEmbedding_val (R := Matrix (Fin 2) (Fin 2) ℝ))
  have hs' := hs.contMDiffAt (Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨g, rfl⟩)
  rw [← contMDiffAt_iff_contDiffAt]
  refine ContMDiffAt.comp (g : Matrix (Fin 2) (Fin 2) ℝ) ?_ hs'
  rwa [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The matrix `(Im w, Re w; 0, 1)`, which moves `i` to `w`, depends smoothly on `w`. -/
private theorem contDiffAt_affineMatrix (w : ℂ) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ (!![w.im, w.re; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)) w := by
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
  refine ⟨fun hf _ hg ↦ contMDiffAt_unitarySlash_apply_I k hf hg, fun h ↦ ?_⟩
  refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
  -- The matrix `a τ = (Im τ, Re τ; 0, 1)` satisfies `f τ = (Im τ)^{-k/2} (f |ᵤ a τ)(i)`.
  have hdet (τ : ℍ) : (!![τ.im, τ.re; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = τ.im := by
    simp [Matrix.det_fin_two]
  let a (τ : ℍ) : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero !![τ.im, τ.re; 0, 1] (by rw [hdet]; exact τ.im_ne_zero)
  have hapos (τ : ℍ) : (a τ).det.val = τ.im := (GeneralLinearGroup.val_det_apply _).trans (hdet τ)
  have haI (τ : ℍ) : a τ • UpperHalfPlane.I = τ := by
    refine UpperHalfPlane.ext ?_
    rw [coe_smul_of_det_pos (by rw [hapos]; exact τ.im_pos)]
    apply Complex.ext <;> simp [a, num, denom, GeneralLinearGroup.mkOfDetNeZero]
  have hval (τ : ℍ) : f τ = ((τ.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ) *
      unitarySlash k (a τ) f UpperHalfPlane.I := by
    have hden : denom (a τ) UpperHalfPlane.I = 1 := by
      simp [a, denom, GeneralLinearGroup.mkOfDetNeZero]
    rw [unitarySlash_apply_of_det_pos k (by rw [hapos]; exact τ.im_pos), haI, hden, hapos,
      _root_.one_zpow, mul_one, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add τ.im_pos,
      neg_add_cancel, Real.rpow_zero, ofReal_one, one_mul]
  have hF := contDiffAt_comp_unitsVal_symm (h (a z) (by rw [hapos]; exact z.im_pos))
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ((w.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ)) (z : ℂ) :=
    ofRealCLM.contDiff.contDiffAt.comp (z : ℂ)
      (imCLM.contDiff.contDiffAt.rpow_const_of_ne z.im_ne_zero)
  refine (hr.mul (ContDiffAt.comp (z : ℂ) hF (contDiffAt_affineMatrix z))).congr_of_eventuallyEq ?_
  rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
  filter_upwards with τ
  have hsymm := Units.isOpenEmbedding_val.toOpenPartialHomeomorph_left_inv (x := a τ)
  simp only [Function.comp_apply, ofComplex_apply]
  exact (hval τ).trans (congrArg (fun x ↦ ((τ.im ^ (-((k : ℝ) / 2)) : ℝ) : ℂ) *
    unitarySlash k x f UpperHalfPlane.I) hsymm.symm)

end Smooth

/-! ### The derivative at the identity -/

section Derivative

variable {f : ℍ → ℂ} {h : ℝ → GL (Fin 2) ℝ} {X : Matrix (Fin 2) (Fin 2) ℝ}

/-- The determinant along a curve through the identity has derivative the trace of the velocity. -/
private theorem hasDerivAt_det_of_entries (h0 : h 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun s ↦ h s i j) (X i j) 0) :
    HasDerivAt (fun s ↦ (h s).det.val) (X 0 0 + X 1 1) 0 := by
  have hd := ((hX 0 0).mul (hX 1 1)).sub ((hX 0 1).mul (hX 1 0))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · simp [h0]
  · simp [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

/-- A curve through the identity whose entries are differentiable has positive determinant near the
identity. -/
theorem eventually_det_pos_of_hasDerivAt (h0 : h 0 = 1)
    (hX : ∀ i j, HasDerivAt (fun s ↦ h s i j) (X i j) 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 < (h s).det.val :=
  (hasDerivAt_det_of_entries h0 hX).continuousAt.eventually (lt_mem_nhds (by simp [h0]))

/-- A real-linear map on `ℂ` at `(b + c) + (a - d) i`. -/
private theorem map_coordinates (L : ℂ →L[ℝ] ℂ) (a b c d : ℝ) :
    L ((b : ℂ) + c + (a - d) * I) = (b + c) * L 1 + (a - d) * L I := by
  have hv : (b : ℂ) + c + (a - d) * I = (b + c : ℝ) • (1 : ℂ) + (a - d : ℝ) • I := by
    simp only [real_smul, ofReal_add, ofReal_sub, mul_one]
  rw [hv, map_add, map_smul, map_smul, real_smul, real_smul, ofReal_add, ofReal_sub]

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
  have hD0 : denom (h 0) (UpperHalfPlane.I : ℂ) = 1 := by simp [h0, denom]
  have hN0 : num (h 0) (UpperHalfPlane.I : ℂ) = I := by simp [h0, num]
  have hC (i j : Fin 2) : HasDerivAt (fun s ↦ ((h s i j : ℝ) : ℂ)) (X i j : ℂ) 0 :=
    (hX i j).ofReal_comp
  -- The three factors `(det h)^{k/2}`, `j(h, i)^{-k}` and `f(h • i)`.
  have hr : HasDerivAt (fun s ↦ (((h s).det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ))
      (((X 0 0 + X 1 1) * ((k : ℝ) / 2) : ℝ) : ℂ) 0 := by
    refine ((hasDerivAt_det_of_entries h0 hX).rpow_const (p := (k : ℝ) / 2)
      (Or.inl (by rw [hdet0]; exact one_ne_zero))).ofReal_comp.congr_deriv ?_
    rw [hdet0, Real.one_rpow, mul_one]
  have hD : HasDerivAt (fun s ↦ denom (h s) (UpperHalfPlane.I : ℂ))
      ((X 1 0 : ℂ) * I + X 1 1) 0 :=
    ((hC 1 0).mul_const I).add (hC 1 1)
  have hN : HasDerivAt (fun s ↦ num (h s) (UpperHalfPlane.I : ℂ))
      ((X 0 0 : ℂ) * I + X 0 1) 0 :=
    ((hC 0 0).mul_const I).add (hC 0 1)
  have hz : HasDerivAt (fun s ↦ denom (h s) (UpperHalfPlane.I : ℂ) ^ (-k))
      (-(k : ℂ) * ((X 1 0 : ℂ) * I + X 1 1)) 0 := by
    refine ((hasDerivAt_zpow (-k) (denom (h 0) (UpperHalfPlane.I : ℂ))
      (Or.inl (by rw [hD0]; exact one_ne_zero))).comp 0 hD).congr_deriv ?_
    rw [hD0, _root_.one_zpow, mul_one, Int.cast_neg]
  have hq : HasDerivAt (fun s ↦ num (h s) (UpperHalfPlane.I : ℂ) / denom (h s) UpperHalfPlane.I)
      ((X 0 1 : ℂ) + X 1 0 + (X 0 0 - X 1 1) * I) 0 := by
    refine (hN.fun_div hD (by rw [hD0]; exact one_ne_zero)).congr_deriv ?_
    simp only [hD0, hN0]
    linear_combination (-(X 1 0 : ℂ)) * I_sq
  have hF : HasFDerivAt (f ∘ ofComplex) (fderiv ℝ (f ∘ ofComplex) I)
      (num (h 0) (UpperHalfPlane.I : ℂ) / denom (h 0) UpperHalfPlane.I) := by
    rw [hD0, hN0, div_one]
    exact hf.hasFDerivAt
  have hfI : f (ofComplex I) = f UpperHalfPlane.I := by rw [← coe_I, ofComplex_apply]
  refine (((hr.mul hz).mul (hF.comp_hasDerivAt 0 hq)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply, Function.comp_apply, hdet0, hD0, hN0, Real.one_rpow,
      _root_.one_zpow, ofReal_one, div_one,
      map_coordinates, hfI]
    push_cast
    ring
  · filter_upwards [eventually_det_pos_of_hasDerivAt h0 hX] with s hs
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [unitarySlash_apply_of_det_pos k hs, ← coe_smul_of_det_pos hs, ofComplex_apply]

end Derivative

/-! ### The lowering and raising operators at `i` -/

/-- The lowering operator at `i`: `(λ f)(i) = (∂f/∂x (i) + i ∂f/∂y (i)) / 2`. -/
theorem loweringOperator_apply_I (f : ℍ → ℂ) :
    loweringOperator f UpperHalfPlane.I =
      (fderiv ℝ (f ∘ ofComplex) I 1 + I * fderiv ℝ (f ∘ ofComplex) I I) / 2 := by
  rw [loweringOperator_apply, conjWirtingerDeriv_apply, UpperHalfPlane.I_im, coe_I]
  simp only [smul_eq_mul, mul_one, ofReal_one]
  ring

/-- The raising operator at `i`:
`(δ_k f)(i) = (∂f/∂x (i) - i ∂f/∂y (i)) / 2 - (i k / 2) f(i)`. -/
theorem raisingOperator_apply_I (k : ℤ) (f : ℍ → ℂ) :
    raisingOperator k f UpperHalfPlane.I =
      (fderiv ℝ (f ∘ ofComplex) I 1 - I * fderiv ℝ (f ∘ ofComplex) I I) / 2 -
        I * k / 2 * f UpperHalfPlane.I := by
  have hk : (k : ℂ) / (2 * I) = -(I * k / 2) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    linear_combination (k : ℂ) * I_sq
  rw [raisingOperator_apply, wirtingerDeriv_apply, UpperHalfPlane.I_im, coe_I]
  simp only [smul_eq_mul, mul_one, ofReal_one, hk]
  ring

end TauCeti
