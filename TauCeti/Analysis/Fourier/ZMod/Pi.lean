/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod

import TauCeti.Algebra.Group.AddChar.Basic

/-!
# The discrete Fourier transform on the discrete torus `(ℤ/N)^ι`

For a finite index type `ι`, the discrete Fourier transform of a function `Φ` on `ι → ZMod N` is

`(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`, `x · k = ∑ᵢ xᵢ kᵢ`, `e(t) = exp (2πi t)`,

without normalizing factor. It is Mathlib's transform `ZMod.dft` applied in each coordinate: on a
product of functions of the single coordinates it is the product of their one-dimensional
transforms (`ZMod.piDFT_prod`). As in dimension one, transforming twice gives `N^{|ι|} Φ (-x)`, and
Parseval's identity carries the factor `N^{|ι|}`.

A translation by `a` multiplies the transform by the character `k ↦ e((a · k) / N)`. So the
transform diagonalizes the finite differences: by Parseval's identity the sum of
`‖Φ x - Φ (x + a)‖²` over `x` is a sum of `‖e((a · k) / N) - 1‖² ‖(piDFT Φ) k‖²` over `k`.

## Main definitions

* `ZMod.piDFT`: the discrete Fourier transform on `ι → ZMod N`, as a linear map.

## Main results

* `ZMod.sum_stdAddChar_dotProduct`: orthogonality of the characters of `ι → ZMod N`.
* `ZMod.piDFT_prod`: the transform of a product of functions of the single coordinates.
* `ZMod.piDFT_comp_add_right`: the transform of a translate.
* `ZMod.piDFT_piDFT`: Fourier inversion.
* `ZMod.sum_inner_piDFT_piDFT` and `ZMod.sum_norm_sq_piDFT`: Parseval's identity.
* `ZMod.sum_norm_sub_comp_add_right_sq`: finite differences in terms of the transform.
-/

public section

open Finset
open scoped InnerProductSpace

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **Orthogonality of the characters of `(ℤ/N)^ι`.** The sum of `e((x · k) / N)` over all `x` is
`N^{|ι|}` if `k = 0` and `0` otherwise. -/
theorem sum_stdAddChar_dotProduct (k : ι → ZMod N) :
    ∑ x : ι → ZMod N, stdAddChar (x ⬝ᵥ k) = if k = 0 then (N : ℂ) ^ Fintype.card ι else 0 := by
  have hprod (x : ι → ZMod N) : stdAddChar (x ⬝ᵥ k) = ∏ i, stdAddChar (x i * k i) := by
    rw [dotProduct, AddChar.map_sum_eq_prod]
  have hsum (i : ι) : ∑ a : ZMod N, stdAddChar (a * k i) = if k i = 0 then (N : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N)]
    split_ifs <;> simp [ZMod.card]
  calc ∑ x : ι → ZMod N, stdAddChar (x ⬝ᵥ k)
      = ∑ x : ι → ZMod N, ∏ i, stdAddChar (x i * k i) := sum_congr rfl fun x _ ↦ hprod x
    _ = ∏ i, ∑ a : ZMod N, stdAddChar (a * k i) :=
        (Fintype.prod_sum fun (i : ι) (a : ZMod N) ↦ stdAddChar (a * k i)).symm
    _ = ∏ i, if k i = 0 then (N : ℂ) else 0 := prod_congr rfl fun i _ ↦ hsum i
    _ = if k = 0 then (N : ℂ) ^ Fintype.card ι else 0 := by
      split_ifs with hk
      · subst hk
        simp
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
        have hi' : k i ≠ 0 := by simpa using hi
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi')

section DFT

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The discrete Fourier transform on the discrete torus `ι → ZMod N`, without normalizing factor:
`(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`. -/
noncomputable def piDFT : ((ι → ZMod N) → E) →ₗ[ℂ] ((ι → ZMod N) → E) where
  toFun Φ k := ∑ x, stdAddChar (-(x ⬝ᵥ k)) • Φ x
  map_add' Φ Ψ := by
    ext k
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' c Φ := by
    ext k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_comm c]

/-- The defining formula `(piDFT Φ) k = ∑ₓ e(-(x · k) / N) Φ x`. -/
theorem piDFT_apply (Φ : (ι → ZMod N) → E) (k : ι → ZMod N) :
    piDFT Φ k = ∑ x, stdAddChar (-(x ⬝ᵥ k)) • Φ x :=
  (rfl)

/-- At the zero frequency the transform is the sum of all values. -/
@[simp]
theorem piDFT_apply_zero (Φ : (ι → ZMod N) → E) : piDFT Φ 0 = ∑ x, Φ x := by
  simp only [piDFT_apply, dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

/-- **The transform acts in each coordinate.** The transform of a product `x ↦ ∏ᵢ fᵢ (xᵢ)` of
functions of the single coordinates is the product of their transforms on `ZMod N`. -/
theorem piDFT_prod (f : ι → ZMod N → ℂ) (k : ι → ZMod N) :
    piDFT (fun x ↦ ∏ i, f i (x i)) k = ∏ i, 𝓕 (f i) (k i) := by
  have hprod (x : ι → ZMod N) : stdAddChar (-(x ⬝ᵥ k)) • ∏ i, f i (x i) =
      ∏ i, stdAddChar (-(x i * k i)) • f i (x i) := by
    rw [dotProduct, ← sum_neg_distrib, AddChar.map_sum_eq_prod]
    simp only [smul_eq_mul, prod_mul_distrib]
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

/-- **Fourier inversion.** Transforming twice gives `N^{|ι|} Φ (-x)`. -/
theorem piDFT_piDFT (Φ : (ι → ZMod N) → E) :
    piDFT (piDFT Φ) = fun x ↦ (N : ℂ) ^ Fintype.card ι • Φ (-x) := by
  funext x
  have h (y : ι → ZMod N) :
      ∑ k : ι → ZMod N, stdAddChar (-(k ⬝ᵥ x)) * stdAddChar (-(y ⬝ᵥ k)) =
        if y = -x then (N : ℂ) ^ Fintype.card ι else 0 := by
    have hchar (k : ι → ZMod N) : stdAddChar (-(k ⬝ᵥ x)) * stdAddChar (-(y ⬝ᵥ k)) =
        stdAddChar (k ⬝ᵥ -(x + y)) := by
      rw [← AddChar.map_add_eq_mul, dotProduct_neg, dotProduct_add, dotProduct_comm y k, neg_add]
    have hiff : -(x + y) = 0 ↔ y = -x := by rw [neg_eq_zero, add_eq_zero_iff_eq_neg']
    rw [sum_congr rfl fun k _ ↦ hchar k, sum_stdAddChar_dotProduct]
    exact if_congr hiff rfl rfl
  calc piDFT (piDFT Φ) x
      = ∑ k, ∑ y, (stdAddChar (-(k ⬝ᵥ x)) * stdAddChar (-(y ⬝ᵥ k))) • Φ y := by
        simp only [piDFT_apply, smul_sum, smul_smul]
    _ = ∑ y, (∑ k : ι → ZMod N, stdAddChar (-(k ⬝ᵥ x)) * stdAddChar (-(y ⬝ᵥ k))) • Φ y := by
        rw [sum_comm]
        simp only [sum_smul]
    _ = (N : ℂ) ^ Fintype.card ι • Φ (-x) := by
        simp only [h, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]

end DFT

section Parseval

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Parseval's identity** for the unnormalized transform on `ι → ZMod N`:
`∑ₖ ⟪(piDFT Φ) k, (piDFT Ψ) k⟫ = N^{|ι|} ∑ₓ ⟪Φ x, Ψ x⟫`. -/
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

/-- **Parseval's identity** in norm form: `∑ₖ ‖(piDFT Φ) k‖² = N^{|ι|} ∑ₓ ‖Φ x‖²`. -/
theorem sum_norm_sq_piDFT (Φ : (ι → ZMod N) → H) :
    ∑ k, ‖piDFT Φ k‖ ^ 2 = (N : ℝ) ^ Fintype.card ι * ∑ x, ‖Φ x‖ ^ 2 := by
  have h := sum_inner_piDFT_piDFT Φ Φ
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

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
