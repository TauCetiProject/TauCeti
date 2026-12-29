/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.NumberTheory.ModularForms.UnitarySlash
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.NumberTheory.ModularForms.UnitarySlash.Smooth

/-!
# The weight raising and lowering operators on the upper half-plane

For `f : ℍ → ℂ`, a weight `k` and `z = x + iy`, the **raising operator** and the **lowering
operator** are

`δ_k f = ∂f/∂z + k / (2iy) · f`,  `λ f = y² ∂f/∂(conj z)`.

They commute with the unitary slash action of `GL₂⁺(ℝ)` up to a shift of the weight by `2`:

`δ_k (f |ᵤ[k] g) = (δ_k f) |ᵤ[k+2] g`,  `λ (f |ᵤ[k] g) = (λ f) |ᵤ[k-2] g`.

A real-differentiable function is holomorphic exactly when the lowering operator annihilates it.

As for the weight-`k` Laplacian (`TauCeti.UpperHalfPlane.weightLaplacian`), derivatives are taken of
`f ∘ ofComplex` on `ℂ`, at points of the open upper half-plane.

## Main definitions

* `TauCeti.raisingOperator k f`: the raising operator `δ_k f`.
* `TauCeti.loweringOperator f`: the lowering operator `λ f`.

## Main results

* `TauCeti.raisingOperator_unitarySlash`, `TauCeti.loweringOperator_unitarySlash`: covariance under
  the unitary slash.
* `TauCeti.loweringOperator_eq_zero_iff`: a real-differentiable `f` is holomorphic exactly when
  `λ f = 0`.
* `TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane.raisingOperator`,
  `TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane.loweringOperator`: both operators preserve
  smoothness.
* `TauCeti.loweringOperator_apply_I`, `TauCeti.raisingOperator_apply_I`: both operators at `i` in
  the coordinates `x` and `y`.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §6.5.
* W. Zhang, [*Weil representation and arithmetic fundamental
  lemma*](https://arxiv.org/abs/1909.02697), arXiv:1909.02697, §1.2, pp. 6–7, for the lowering
  operator.
-/

public noncomputable section

open Complex Matrix Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

namespace TauCeti

open TauCeti.UpperHalfPlane

/-- The **raising operator** `δ_k f = ∂f/∂z + k / (2iy) · f` in weight `k`, at `z = x + iy`. -/
def raisingOperator (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  wirtingerDeriv (f ∘ ofComplex) z 1 + k / (2 * I * z.im) * f z

/-- The **lowering operator** `λ f = y² ∂f/∂(conj z)`, at `z = x + iy`. It does not depend on the
weight. -/
def loweringOperator (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * conjWirtingerDeriv (f ∘ ofComplex) z 1

/-- The defining formula of the raising operator. -/
theorem raisingOperator_apply (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    raisingOperator k f z =
      wirtingerDeriv (f ∘ ofComplex) z 1 + k / (2 * I * z.im) * f z :=
  (rfl)

/-- The defining formula of the lowering operator. -/
theorem loweringOperator_apply (f : ℍ → ℂ) (z : ℍ) :
    loweringOperator f z = (z.im : ℂ) ^ 2 * conjWirtingerDeriv (f ∘ ofComplex) z 1 :=
  (rfl)

/-- The raising operator commutes with complex scalars. -/
theorem raisingOperator_const_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    raisingOperator k (c • f) = c • raisingOperator k f := by
  funext z
  rw [raisingOperator_apply, Pi.smul_apply, Pi.smul_apply, raisingOperator_apply, Pi.smul_comp,
    wirtingerDeriv_const_smul, smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The lowering operator commutes with complex scalars. -/
theorem loweringOperator_const_smul (c : ℂ) (f : ℍ → ℂ) :
    loweringOperator (c • f) = c • loweringOperator f := by
  funext z
  rw [loweringOperator_apply, Pi.smul_apply, loweringOperator_apply, Pi.smul_comp,
    conjWirtingerDeriv_const_smul, smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The raising operator is additive, at a point where both functions are real-differentiable. -/
theorem raisingOperator_add (k : ℤ) {f₁ f₂ : ℍ → ℂ} {z : ℍ}
    (h₁ : DifferentiableAt ℝ (f₁ ∘ ofComplex) (z : ℂ))
    (h₂ : DifferentiableAt ℝ (f₂ ∘ ofComplex) (z : ℂ)) :
    raisingOperator k (f₁ + f₂) z = raisingOperator k f₁ z + raisingOperator k f₂ z := by
  rw [raisingOperator_apply, raisingOperator_apply, raisingOperator_apply, Pi.add_comp,
    wirtingerDeriv_add h₁ h₂, add_apply, Pi.add_apply]
  ring

/-- The lowering operator is additive, at a point where both functions are real-differentiable. -/
theorem loweringOperator_add {f₁ f₂ : ℍ → ℂ} {z : ℍ}
    (h₁ : DifferentiableAt ℝ (f₁ ∘ ofComplex) (z : ℂ))
    (h₂ : DifferentiableAt ℝ (f₂ ∘ ofComplex) (z : ℂ)) :
    loweringOperator (f₁ + f₂) z = loweringOperator f₁ z + loweringOperator f₂ z := by
  rw [loweringOperator_apply, loweringOperator_apply, loweringOperator_apply, Pi.add_comp,
    conjWirtingerDeriv_add h₁ h₂, add_apply, mul_add]

/-- The raising operator on constants: `δ_k c = k c / (2iy)`. -/
theorem raisingOperator_const (k : ℤ) (c : ℂ) (z : ℍ) :
    raisingOperator k (fun _ ↦ c) z = k / (2 * I * z.im) * c := by
  simp [raisingOperator_apply, Function.comp_def]

/-- The lowering operator annihilates constants. -/
@[simp]
theorem loweringOperator_const (c : ℂ) : loweringOperator (fun _ ↦ c) = 0 := by
  funext z
  simp [loweringOperator_apply, Function.comp_def]

/-! ### Smoothness and holomorphy -/

/-- **Holomorphy through the lowering operator**: a real-differentiable function on `ℍ` is
holomorphic exactly when the lowering operator annihilates it. -/
theorem loweringOperator_eq_zero_iff {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, DifferentiableAt ℝ (f ∘ ofComplex) (z : ℂ)) :
    loweringOperator f = 0 ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have h (z : ℍ) : loweringOperator f z = 0 ↔ DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) := by
    rw [differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hf z),
      loweringOperator_apply, mul_eq_zero,
      or_iff_right (pow_ne_zero 2 (ofReal_ne_zero.2 z.im_ne_zero))]
  rw [funext_iff]
  exact forall_congr' fun z ↦ (h z).trans UpperHalfPlane.mdifferentiableAt_iff.symm

/-- The raising operator preserves smoothness. -/
theorem UpperHalfPlane.IsSmoothOnUpperHalfPlane.raisingOperator {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (k : ℤ) :
    IsSmoothOnUpperHalfPlane (raisingOperator k f) := by
  refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
  have hev : TauCeti.raisingOperator k f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun w ↦
      wirtingerDeriv (f ∘ ofComplex) w 1 + k * (2 * I * (w.im : ℂ))⁻¹ * (f ∘ ofComplex) w := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
    filter_upwards with τ
    simp only [Function.comp_apply, ofComplex_apply, raisingOperator_apply, coe_im, div_eq_mul_inv]
  have hz : 2 * I * ((z : ℂ).im : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 z.im_ne_zero)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((hf.contDiffAt ⊤ z).wirtingerDeriv_apply (m := ∞) (by simp) 1).add
    ((contDiffAt_const.mul ((contDiffAt_const.mul contDiff_ofReal_im.contDiffAt).inv hz)).mul
      (hf.contDiffAt ⊤ z))

/-- The lowering operator preserves smoothness. -/
theorem UpperHalfPlane.IsSmoothOnUpperHalfPlane.loweringOperator {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) : IsSmoothOnUpperHalfPlane (loweringOperator f) := by
  refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
  have hev : TauCeti.loweringOperator f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] fun w ↦
      (w.im : ℂ) ^ 2 * conjWirtingerDeriv (f ∘ ofComplex) w 1 := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, Filter.eventuallyEq_map]
    filter_upwards with τ
    simp only [Function.comp_apply, ofComplex_apply, loweringOperator_apply, coe_im]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (contDiff_ofReal_im.contDiffAt.pow 2).mul
    ((hf.contDiffAt ⊤ z).conjWirtingerDeriv_apply (m := ∞) (by simp) 1)

/-! ### Covariance under the unitary slash -/

section Slash

variable {g : GL (Fin 2) ℝ} {f : ℍ → ℂ} {z : ℍ}

/-- `(det g)^{(k+2)/2} = (det g)^{k/2} det g`. -/
private theorem ofReal_rpow_add_two (k : ℤ) (hg : 0 < g.det.val) :
    ((g.det.val ^ (((k + 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (g.det.val : ℂ) := by
  rw [← ofReal_mul, ← Real.rpow_add_one hg.ne']
  congr 2
  push_cast
  ring

/-- `Im (g • z) = det g · Im z / (j(g, z) conj j(g, z))`, in `ℂ`. -/
private theorem ofReal_im_smul (hg : 0 < g.det.val) (z : ℍ) :
    ((g • z).im : ℂ) = (g.det.val : ℂ) * z.im / (denom g z * conj (denom g z)) := by
  rw [im_smul_eq_div_normSq, abs_of_pos hg, mul_conj]
  push_cast
  ring

/-- `\bar∂ (f |ᵤ g) = (det g)^{k/2} j^{-k} conj (det g / j²) (\bar∂ f)(g • z)`. -/
private theorem conjWirtingerDeriv_unitarySlash (k : ℤ) (hg : 0 < g.det.val)
    (hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)) :
    conjWirtingerDeriv (unitarySlash k g f ∘ ofComplex) z 1 =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) *
        (conj ((g.det.val : ℂ) / denom g z ^ 2) *
          conjWirtingerDeriv (f ∘ ofComplex) ((g • z : ℍ) : ℂ) 1) := by
  have hJ := (hasDerivAt_det_rpow_mul_denom_zpow k g z).differentiableAt
  rw [(unitarySlash_comp_ofComplex_eventuallyEq k hg f z).conjWirtingerDeriv_eq]
  refine (DFunLike.congr_fun (conjWirtingerDeriv_fun_mul (hJ.restrictScalars ℝ)
    (differentiableAt_comp_ofComplex_comp_coe_smul hg hf)) 1).trans ?_
  rw [hJ.conjWirtingerDeriv_eq_zero, conjWirtingerDeriv_comp_eq_conj_smul
    (by rwa [ofComplex_apply]) (hasStrictDerivAt_smul hg z).hasDerivAt, ofComplex_apply]
  simp only [smul_apply, smul_eq_mul, smul_zero, add_zero, GeneralLinearGroup.val_det_apply]

/-- `∂ (f |ᵤ g) = (det g)^{k/2} j^{-k} (det g / j²) (∂ f)(g • z) + (∂ of the factor) f(g • z)`. -/
private theorem wirtingerDeriv_unitarySlash (k : ℤ) (hg : 0 < g.det.val)
    (hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)) :
    wirtingerDeriv (unitarySlash k g f ∘ ofComplex) z 1 =
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) *
        ((g.det.val : ℂ) / denom g z ^ 2 *
          wirtingerDeriv (f ∘ ofComplex) ((g • z : ℍ) : ℂ) 1) +
      ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        ((-k : ℤ) * (g 1 0 : ℂ) * denom g z ^ (-k - 1)) * f (g • z) := by
  have hJ := hasDerivAt_det_rpow_mul_denom_zpow k g z
  rw [(unitarySlash_comp_ofComplex_eventuallyEq k hg f z).wirtingerDeriv_eq]
  -- Multiplication in `ℂ` is the scalar action in the product rule.
  refine (wirtingerDeriv_smul_apply (hJ.differentiableAt.restrictScalars ℝ)
    (differentiableAt_comp_ofComplex_comp_coe_smul hg hf) 1).trans ?_
  rw [hJ.differentiableAt.wirtingerDeriv_eq_fderiv, hJ.hasFDerivAt.fderiv,
    wirtingerDeriv_comp_eq_smul (by rwa [ofComplex_apply]) (hasStrictDerivAt_smul hg z).hasDerivAt,
    ofComplex_apply]
  simp [ofComplex_apply]

/-- **The lowering operator lowers the weight by `2`**: `λ (f |ᵤ[k] g) = (λ f) |ᵤ[k-2] g` for `g` of
positive determinant. If `f` is not real-differentiable at `g • z`, both sides vanish at `z`. -/
theorem loweringOperator_unitarySlash (k : ℤ) (hg : 0 < g.det.val) (f : ℍ → ℂ) :
    loweringOperator (unitarySlash k g f) = unitarySlash (k - 2) g (loweringOperator f) := by
  funext z
  by_cases hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)
  swap
  · have hf' := (differentiableAt_unitarySlash_comp_ofComplex_iff k hg).not.mpr hf
    rw [unitarySlash_apply_of_det_pos (k - 2) hg, loweringOperator_apply, loweringOperator_apply,
      conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hf']
    simp
  have hD : denom g z ≠ 0 := denom_ne_zero g z
  have hDc : conj (denom g z) ≠ 0 := (map_ne_zero _).2 hD
  have hpow := ofReal_rpow_add_two (k - 2) hg
  rw [sub_add_cancel] at hpow
  have hz : denom g z ^ (-(k - 2)) = denom g z ^ (-k) * denom g z ^ 2 := by
    rw [show -(k - 2) = -k + 2 by ring, zpow_add₀ hD, zpow_ofNat]
  have hsq : denom g z ^ 2 *
      ((g.det.val : ℂ) * z.im / (denom g z * conj (denom g z))) ^ 2 =
      (z.im : ℂ) ^ 2 * (g.det.val * (g.det.val / conj (denom g z) ^ 2)) := by
    field_simp
  rw [unitarySlash_apply_of_det_pos (k - 2) hg, loweringOperator_apply, loweringOperator_apply,
    conjWirtingerDeriv_unitarySlash k hg hf, hpow, hz, ofReal_im_smul hg, map_div₀, map_pow,
    conj_ofReal]
  linear_combination -(((g.det.val ^ (((k - 2 : ℤ) : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) *
    conjWirtingerDeriv (f ∘ ofComplex) ((g • z : ℍ) : ℂ) 1) * hsq

/-- The scalar identity behind the covariance of the raising operator: with `D = cz + d` the
derivative `-k c / D` of the automorphy factor is absorbed by `D - conj D = 2 i c y`. -/
private theorem raising_coeff {k c d D Dc y : ℂ} (hd : d ≠ 0) (hD : D ≠ 0) (hDc : Dc ≠ 0)
    (hy : y ≠ 0) (h : D - Dc = 2 * I * c * y) :
    -k * c * D⁻¹ + k / (2 * I * y) = d * (D ^ 2)⁻¹ * (k / (2 * I * (d * y / (D * Dc)))) := by
  have hI : I ≠ 0 := I_ne_zero
  have hR : d * (D ^ 2)⁻¹ * (k / (2 * I * (d * y / (D * Dc)))) = k * Dc / (2 * I * y * D) := by
    field_simp
  have hL : -k * c * D⁻¹ + k / (2 * I * y) = k * (D - 2 * I * c * y) / (2 * I * y * D) := by
    field_simp
    ring
  rw [hR, hL, ← h, sub_sub_cancel]

/-- **The raising operator raises the weight by `2`**: `δ_k (f |ᵤ[k] g) = (δ_k f) |ᵤ[k+2] g` for `g`
of positive determinant, at every point `z` such that `f` is real-differentiable at `g • z`. -/
theorem raisingOperator_unitarySlash (k : ℤ) (hg : 0 < g.det.val)
    (hf : DifferentiableAt ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)) :
    raisingOperator k (unitarySlash k g f) z =
      unitarySlash (k + 2) g (raisingOperator k f) z := by
  have hD : denom g z ≠ 0 := denom_ne_zero g z
  have hcoeff := raising_coeff (k := (k : ℂ)) (ofReal_ne_zero.2 hg.ne') hD ((map_ne_zero _).2 hD)
    (ofReal_ne_zero.2 z.im_ne_zero) (denom_sub_conj_denom g z)
  have hz : denom g z ^ (-(k + 2)) = denom g z ^ (-k) * (denom g z ^ 2)⁻¹ := by
    rw [neg_add, zpow_add₀ hD, _root_.zpow_neg _ 2, zpow_ofNat]
  rw [unitarySlash_apply_of_det_pos (k + 2) hg, raisingOperator_apply, raisingOperator_apply,
    wirtingerDeriv_unitarySlash k hg hf, unitarySlash_apply_of_det_pos k hg,
    ofReal_rpow_add_two k hg, hz, ofReal_im_smul hg, zpow_sub_one₀ hD]
  rw [Int.cast_neg]
  linear_combination ((g.det.val ^ ((k : ℝ) / 2) : ℝ) : ℂ) * denom g z ^ (-k) * f (g • z) * hcoeff

end Slash

/-! ### The operators at `i` -/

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
