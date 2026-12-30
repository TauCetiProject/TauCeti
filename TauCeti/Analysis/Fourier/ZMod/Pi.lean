/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod

import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# The discrete Fourier transform on the discrete torus `(ℤ/N)^ι`

For a finite index type `ι`, the discrete Fourier transform of a function `Φ` on `ι → ZMod N` is

`(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`, `x · k = ∑ᵢ xᵢ kᵢ`, `e(t) = exp (2πi t)`,

without normalizing factor. It is Mathlib's transform `ZMod.dft` applied in each coordinate: on a
product of functions of the single coordinates it is the product of their one-dimensional
transforms (`ZMod.piDFT_prod`). As in dimension one, transforming twice gives `N^{|ι|} Φ (-x)`, and
Parseval's identity carries the factor `N^{|ι|}`.

A translation by `a` multiplies the transform by the character `k ↦ e((a · k) / N)`. So the
transform diagonalizes the finite differences: by Parseval's identity `N^{|ι|}` times the sum of
`‖Φ x - Φ (x + a)‖²` over `x` is the sum of `‖e((a · k) / N) - 1‖² ‖(piDFT Φ) k‖²` over `k`.

## Main definitions

* `ZMod.piDFT`: the discrete Fourier transform on `ι → ZMod N`, as a linear equivalence. The inverse
  is given by `ZMod.piDFT_symm_apply`.

## Main results

* `ZMod.piDFT_prod`: the transform of a product of functions of the single coordinates.
* `ZMod.piDFT_comp_add_right`: the transform of a translate.
* `ZMod.piDFT_piDFT`, `ZMod.piDFT_symm_apply` and `ZMod.piDFT_symm_apply'`: Fourier inversion.
* `ZMod.sum_inner_piDFT_piDFT` and `ZMod.sum_norm_sq_piDFT`: Parseval's identity.
* `ZMod.norm_sq_piDFT` and `ZMod.norm_sq_piDFT_ofReal`: the squared norm of the transform as a
  double sum.
* `ZMod.re_stdAddChar_dotProduct`: the real part of a character of `ι → ZMod N` as a cosine.
* `ZMod.sum_norm_sub_comp_add_right_sq`: finite differences in terms of the transform.
-/

public section

open Finset
open scoped InnerProductSpace

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

omit [DecidableEq ι] in
/-- The real part of the character `x ↦ e((x · k) / N)` is `cos (2π (x · k) / N)`, with the dot
product of the least nonnegative representatives. -/
theorem re_stdAddChar_dotProduct (x k : ι → ZMod N) :
    (stdAddChar (x ⬝ᵥ k)).re =
      Real.cos (2 * Real.pi * (∑ i, ((x i).val : ℝ) * (k i).val) / N) := by
  have hcast := (Nat.castRingHom (ZMod N)).map_dotProduct (fun i ↦ (x i).val) fun i ↦ (k i).val
  have hsum := (Nat.castRingHom ℝ).map_dotProduct (fun i ↦ (x i).val) fun i ↦ (k i).val
  simp only [dotProduct, Nat.coe_castRingHom, Function.comp_apply, natCast_zmod_val] at hcast hsum
  rw [dotProduct, ← hcast, ← hsum]
  generalize ∑ i, (x i).val * (k i).val = n
  have hexp : 2 * Real.pi * Complex.I * n / (N : ℂ) =
      ((2 * Real.pi * n / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [stdAddChar_apply, toCircle_natCast, hexp, Complex.exp_ofReal_mul_I_re]

section DFT

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The transform as a linear map, from which the linear equivalence `piDFT` is built. -/
private noncomputable def piDFTAux : ((ι → ZMod N) → E) →ₗ[ℂ] ((ι → ZMod N) → E) :=
  LinearMap.pi fun k ↦ ∑ x, stdAddChar (-(x ⬝ᵥ k)) • LinearMap.proj x

private theorem piDFTAux_apply (Φ : (ι → ZMod N) → E) (k : ι → ZMod N) :
    piDFTAux Φ k = ∑ x, stdAddChar (-(x ⬝ᵥ k)) • Φ x := by
  simp only [piDFTAux, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply]

private theorem piDFTAux_comp_neg (Φ : (ι → ZMod N) → E) (k : ι → ZMod N) :
    piDFTAux (fun x ↦ Φ (-x)) k = piDFTAux Φ (-k) := by
  rw [piDFTAux_apply, piDFTAux_apply]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
  rw [Equiv.neg_apply, neg_dotProduct_neg]

private theorem piDFTAux_piDFTAux (Φ : (ι → ZMod N) → E) :
    piDFTAux (piDFTAux Φ) = fun x ↦ (N : ℂ) ^ Fintype.card ι • Φ (-x) := by
  let K : Matrix (ι → ZMod N) (ι → ZMod N) ℂ := Matrix.of fun k x ↦ stdAddChar (-(x ⬝ᵥ k))
  have hKapply (k x : ι → ZMod N) : K k x = stdAddChar (-(x ⬝ᵥ k)) := Matrix.of_apply _ _ _
  funext x
  have hK (y : ι → ZMod N) :
      (K * K) x y = if y = -x then (N : ℂ) ^ Fintype.card ι else 0 := by
    have hchar (k : ι → ZMod N) : K x k * K k y = stdAddChar (-(x + y) ⬝ᵥ k) := by
      rw [hKapply, hKapply, ← AddChar.map_add_eq_mul, neg_dotProduct, add_dotProduct,
        dotProduct_comm k x, neg_add]
    have hiff : -(x + y) = 0 ↔ y = -x := by rw [neg_eq_zero, add_eq_zero_iff_eq_neg']
    rw [Matrix.mul_apply, sum_congr rfl fun k _ ↦ hchar k,
      AddChar.sum_apply_dotProduct (isPrimitive_stdAddChar N), ZMod.card]
    exact if_congr hiff rfl rfl
  calc piDFTAux (piDFTAux Φ) x
      = ∑ k, K x k • ∑ y, K k y • Φ y := by simp only [piDFTAux_apply, hKapply]
    _ = ∑ y, (K * K) x y • Φ y := (Matrix.sum_mul_apply_smul K K Φ x).symm
    _ = (N : ℂ) ^ Fintype.card ι • Φ (-x) := by
        simp only [hK, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]

/-- The discrete Fourier transform on the discrete torus `ι → ZMod N`, without normalizing factor,
as a linear equivalence: `(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`. -/
noncomputable def piDFT : ((ι → ZMod N) → E) ≃ₗ[ℂ] ((ι → ZMod N) → E) where
  __ := piDFTAux
  invFun Ψ x := ((N : ℂ) ^ Fintype.card ι)⁻¹ • piDFTAux Ψ (-x)
  left_inv Φ := by
    funext x
    have h := congrFun (piDFTAux_piDFTAux Φ) (-x)
    rw [neg_neg] at h
    exact (congrArg _ h).trans (inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _)) _)
  right_inv Ψ := by
    funext k
    have h := congrFun (piDFTAux_piDFTAux Ψ) (-k)
    rw [neg_neg, ← piDFTAux_comp_neg] at h
    refine (congrFun (piDFTAux.map_smul ((N : ℂ) ^ Fintype.card ι)⁻¹
      fun x ↦ piDFTAux Ψ (-x)) k).trans ?_
    exact (congrArg _ h).trans (inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _)) _)

/-- The defining formula `(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`. -/
theorem piDFT_apply (Φ : (ι → ZMod N) → E) (k : ι → ZMod N) :
    piDFT Φ k = ∑ x, stdAddChar (-(x ⬝ᵥ k)) • Φ x :=
  piDFTAux_apply Φ k

/-- **Fourier inversion.** The inverse transform is the transform at the opposite point, divided by
`N^{|ι|}`. -/
theorem piDFT_symm_apply' (Ψ : (ι → ZMod N) → E) (x : ι → ZMod N) :
    piDFT.symm Ψ x = ((N : ℂ) ^ Fintype.card ι)⁻¹ • piDFT Ψ (-x) :=
  (rfl)

/-- **Fourier inversion.** The inverse transform is
`(piDFT.symm Ψ) x = N^{-|ι|} ∑ₖ e((k · x) / N) Ψ k`. -/
theorem piDFT_symm_apply (Ψ : (ι → ZMod N) → E) (x : ι → ZMod N) :
    piDFT.symm Ψ x = ((N : ℂ) ^ Fintype.card ι)⁻¹ • ∑ k, stdAddChar (k ⬝ᵥ x) • Ψ k := by
  simp only [piDFT_symm_apply', piDFT_apply, dotProduct_neg, neg_neg]

/-- **Fourier inversion.** Transforming twice gives `N^{|ι|} Φ (-x)`. -/
theorem piDFT_piDFT (Φ : (ι → ZMod N) → E) :
    piDFT (piDFT Φ) = fun x ↦ (N : ℂ) ^ Fintype.card ι • Φ (-x) :=
  piDFTAux_piDFTAux Φ

/-- The transform of `x ↦ Φ (-x)` is the transform of `Φ` at the opposite frequency. -/
theorem piDFT_comp_neg (Φ : (ι → ZMod N) → E) (k : ι → ZMod N) :
    piDFT (fun x ↦ Φ (-x)) k = piDFT Φ (-k) :=
  piDFTAux_comp_neg Φ k

/-- At the zero frequency the transform is the sum of all values. -/
@[simp]
theorem piDFT_apply_zero (Φ : (ι → ZMod N) → E) : piDFT Φ 0 = ∑ x, Φ x := by
  simp only [piDFT_apply, dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

/-- **The transform acts in each coordinate.** The transform of a product `x ↦ ∏ᵢ fᵢ (xᵢ)` of
functions of the single coordinates, with values in a commutative `ℂ`-algebra, is the product of
their transforms on `ZMod N`. -/
theorem piDFT_prod {A : Type*} [CommRing A] [Algebra ℂ A] (f : ι → ZMod N → A) (k : ι → ZMod N) :
    piDFT (fun x ↦ ∏ i, f i (x i)) k = ∏ i, 𝓕 (f i) (k i) := by
  have hprod (x : ι → ZMod N) : stdAddChar (-(x ⬝ᵥ k)) • ∏ i, f i (x i) =
      ∏ i, stdAddChar (-(x i * k i)) • f i (x i) := by
    rw [dotProduct, ← sum_neg_distrib, AddChar.map_sum_eq_prod, Finset.prod_smul]
  simp only [piDFT_apply, dft_apply, hprod]
  exact (Fintype.prod_sum fun (i : ι) (a : ZMod N) ↦ stdAddChar (-(a * k i)) • f i a).symm

/-- **Translation.** The transform of `x ↦ Φ (x + a)` is the transform of `Φ` multiplied by the
character `k ↦ e((a · k) / N)`. -/
theorem piDFT_comp_add_right (Φ : (ι → ZMod N) → E) (a k : ι → ZMod N) :
    piDFT (fun x ↦ Φ (x + a)) k = stdAddChar (a ⬝ᵥ k) • piDFT Φ k := by
  rw [piDFT_apply, piDFT_apply, smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x ↦ ?_
  have h : a ⬝ᵥ k + -((x + a) ⬝ᵥ k) = -(x ⬝ᵥ k) := by
    rw [add_dotProduct]
    ring
  rw [Equiv.coe_addRight, smul_smul, ← AddChar.map_add_eq_mul, h]

end DFT

section Parseval

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Parseval's identity** for the unnormalized transform on `ι → ZMod N`:
`∑ₖ ⟪(piDFT Φ) k, (piDFT Ψ) k⟫ = N^{|ι|} ∑ₓ ⟪Φ x, Ψ x⟫`. The proof is modelled on that of
`ZMod.sum_inner_dft_dft`, the identity on `ZMod N`. -/
theorem sum_inner_piDFT_piDFT (Φ Ψ : (ι → ZMod N) → H) :
    ∑ k, ⟪piDFT Φ k, piDFT Ψ k⟫_ℂ = (N : ℂ) ^ Fintype.card ι * ∑ x, ⟪Φ x, Ψ x⟫_ℂ := by
  -- Expanding the left transform and summing over `k` first gives the double transform of `Φ`.
  have h (x : ι → ZMod N) : ⟪piDFT (piDFT Φ) (-x), Ψ x⟫_ℂ =
      ∑ k, stdAddChar (-(x ⬝ᵥ k)) * ⟪piDFT Φ k, Ψ x⟫_ℂ := by
    rw [piDFT_apply (piDFT Φ), sum_inner]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, ← AddChar.map_neg_eq_conj, neg_neg, dotProduct_neg, dotProduct_comm k x]
  simp_rw [piDFT_piDFT, neg_neg, inner_smul_left, map_pow, Complex.conj_natCast] at h
  simp_rw [mul_sum, h, piDFT_apply Ψ, inner_sum, inner_smul_right]
  exact sum_comm

/-- **Parseval's identity** in norm form: `∑ₖ ‖(piDFT Φ) k‖² = N^{|ι|} ∑ₓ ‖Φ x‖²`. The
proof is modelled on that of `ZMod.sum_norm_sq_dft`, the identity on `ZMod N`. -/
theorem sum_norm_sq_piDFT (Φ : (ι → ZMod N) → H) :
    ∑ k, ‖piDFT Φ k‖ ^ 2 = (N : ℝ) ^ Fintype.card ι * ∑ x, ‖Φ x‖ ^ 2 := by
  have h := sum_inner_piDFT_piDFT Φ Φ
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

/-- The squared norm of the transform is the real part of the double sum of
`e(((x - y) · k) / N) ⟪Φ x, Φ y⟫`. -/
theorem norm_sq_piDFT (Φ : (ι → ZMod N) → H) (k : ι → ZMod N) :
    ‖piDFT Φ k‖ ^ 2 = (∑ x, ∑ y, stdAddChar ((x - y) ⬝ᵥ k) * ⟪Φ x, Φ y⟫_ℂ).re := by
  rw [piDFT_apply, TauCeti.norm_sum_sq_eq_re_sum_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
  refine congrArg Complex.re (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_)
  rw [inner_smul_left, inner_smul_right, ← AddChar.map_neg_eq_conj, neg_neg, ← mul_assoc,
    ← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]

/-- The squared modulus of the transform of a real function is the double sum of
`cos (2π ((y - x) · k) / N) φ x φ y`, with the cosine written as the real part of the character. -/
theorem norm_sq_piDFT_ofReal (φ : (ι → ZMod N) → ℝ) (k : ι → ZMod N) :
    ‖piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 =
      ∑ x, ∑ y, (stdAddChar ((y - x) ⬝ᵥ k)).re * (φ x * φ y) := by
  have h (x y : ι → ZMod N) : (stdAddChar ((x - y) ⬝ᵥ k) * ⟪(φ x : ℂ), (φ y : ℂ)⟫_ℂ).re =
      (stdAddChar ((x - y) ⬝ᵥ k)).re * (φ y * φ x) := by
    rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  rw [norm_sq_piDFT, sum_comm]
  simp only [Complex.re_sum, h]

/-- **The transform diagonalizes finite differences.** The sum of `‖Φ x - Φ (x + a)‖²` over `x`,
times `N^{|ι|}`, is the sum of `‖e((a · k) / N) - 1‖² ‖(piDFT Φ) k‖²` over the frequencies `k`. -/
theorem sum_norm_sub_comp_add_right_sq (Φ : (ι → ZMod N) → H) (a : ι → ZMod N) :
    (N : ℝ) ^ Fintype.card ι * ∑ x, ‖Φ x - Φ (x + a)‖ ^ 2 =
      ∑ k, ‖stdAddChar (a ⬝ᵥ k) - 1‖ ^ 2 * ‖piDFT Φ k‖ ^ 2 := by
  have h (k : ι → ZMod N) :
      piDFT (fun x ↦ Φ x - Φ (x + a)) k = (1 - stdAddChar (a ⬝ᵥ k)) • piDFT Φ k := by
    have hsub : (fun x ↦ Φ x - Φ (x + a)) = Φ - fun x ↦ Φ (x + a) := by
      funext x
      simp only [Pi.sub_apply]
    rw [hsub, map_sub, Pi.sub_apply, piDFT_comp_add_right, sub_smul, one_smul]
  refine (sum_norm_sq_piDFT fun x ↦ Φ x - Φ (x + a)).symm.trans (sum_congr rfl fun k _ ↦ ?_)
  rw [h, norm_smul, mul_pow, norm_sub_rev]

end Parseval

end ZMod
