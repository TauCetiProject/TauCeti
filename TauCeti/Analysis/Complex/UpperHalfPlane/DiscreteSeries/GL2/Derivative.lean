/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.GL2.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
public import TauCeti.RepresentationTheory.GL2.CompactCartan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The derivative of the discrete series of `GL(2, ℝ)⁺` on weight vectors

The weight vector `e_j(z) = (z - i) ^ j / (z + i) ^ (n + j)` of the holomorphic discrete series
`A²_n` is moved by `g = !![a, b; c, d] ∈ GL(2, ℝ)⁺` to the function

  `(√ det g) ^ n (N - i D) ^ j / (N + i D) ^ (n + j)`, with `N = d z - b` and `D = a - c z`

(`TauCeti.representative_gl2PosDiscreteSeries_discreteSeriesWeightVector`). Differentiating at
`g = 1` in the direction of a real matrix `X`, with the twist by `det ^ (μ / 2)`, gives

  `(μ x₁ - (n + 2 j) x_H) e_j - j x_X e_{j - 1} + (n + j) x_Y e_{j + 1}`,

where `x_H, x_X, x_Y, x₁` are the coordinates of `X` in the compact Cartan basis `H_c, X_c, Y_c, 1`
of `𝔤𝔩₂(ℂ)`
(`TauCeti.hasDerivAt_cpow_det_mul_representative_gl2PosDiscreteSeries_discreteSeriesWeightVector`).

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public noncomputable section

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- **The action of `GL(2, ℝ)⁺` on a weight vector**: `g = !![a, b; c, d]` moves
`e_j(z) = (z - i) ^ j / (z + i) ^ (n + j)` to
`(√ det g) ^ n (N - i D) ^ j / (N + i D) ^ (n + j)`, with `N = d z - b` and `D = a - c z`. -/
theorem representative_gl2PosDiscreteSeries_discreteSeriesWeightVector (hn : 2 ≤ n) (j : ℕ)
    (g : GL(2, ℝ)⁺) (τ : ℍ) :
    WeightedBergmanSpace.representative
        (gl2PosDiscreteSeries n g (discreteSeriesWeightVector hn j)) τ =
      (√((g : GL (Fin 2) ℝ).det : ℝ) : ℂ) ^ n *
        ((((g : GL (Fin 2) ℝ) 1 1 : ℂ) * τ - (g : GL (Fin 2) ℝ) 0 1) -
          I * ((g : GL (Fin 2) ℝ) 0 0 - (g : GL (Fin 2) ℝ) 1 0 * τ)) ^ j *
        (((((g : GL (Fin 2) ℝ) 1 1 : ℂ) * τ - (g : GL (Fin 2) ℝ) 0 1) +
          I * ((g : GL (Fin 2) ℝ) 0 0 - (g : GL (Fin 2) ℝ) 1 0 * τ)) ^ (n + j))⁻¹ := by
  have hdet : 0 < ((g : GL (Fin 2) ℝ).det : ℝ) := (mem_glpos _).1 g.property
  have hr : (√((g : GL (Fin 2) ℝ).det : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 hdet).ne'
  have hs (i k : Fin 2) : ((GLPos.toSL g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i k =
      (√((g : GL (Fin 2) ℝ).det : ℝ))⁻¹ * (g : GL (Fin 2) ℝ) i k := by
    rw [GLPos.toSL_coe_matrix, Real.sqrt_eq_rpow, Fintype.card_fin]
    simp
  -- the automorphy factor and the numerator of `(toSL g)⁻¹ • τ`
  have hD : denom (SpecialLinearGroup.mapGL ℝ (GLPos.toSL g)⁻¹) τ =
      (√((g : GL (Fin 2) ℝ).det : ℝ) : ℂ)⁻¹ *
        ((g : GL (Fin 2) ℝ) 0 0 - (g : GL (Fin 2) ℝ) 1 0 * τ) := by
    simp only [denom, SpecialLinearGroup.mapGL_coe_matrix]
    simp [hs]
    ring
  have hN : num (SpecialLinearGroup.mapGL ℝ (GLPos.toSL g)⁻¹) τ =
      (√((g : GL (Fin 2) ℝ).det : ℝ) : ℂ)⁻¹ *
        ((g : GL (Fin 2) ℝ) 1 1 * τ - (g : GL (Fin 2) ℝ) 0 1) := by
    simp only [num, SpecialLinearGroup.mapGL_coe_matrix]
    simp [hs]
    ring
  have hD0 := denom_ne_zero (SpecialLinearGroup.mapGL ℝ (GLPos.toSL g)⁻¹) τ
  have hcoe : (((GLPos.toSL g)⁻¹ • τ : ℍ) : ℂ) =
      num (SpecialLinearGroup.mapGL ℝ (GLPos.toSL g)⁻¹) τ /
        denom (SpecialLinearGroup.mapGL ℝ (GLPos.toSL g)⁻¹) τ := by
    rw [← SpecialLinearGroup.mapGL_smul (R := ℝ), coe_smul_of_det_pos (by simp)]
  have hτ := add_I_ne_zero_of_im_nonneg ((GLPos.toSL g)⁻¹ • τ).im_pos.le
  rw [gl2PosDiscreteSeries_apply, representative_holomorphicDiscreteSeries,
    representative_discreteSeriesWeightVector]
  rw [hcoe] at hτ ⊢
  rw [hD] at hD0 hτ ⊢
  rw [hN] at hτ ⊢
  generalize (√((g : GL (Fin 2) ℝ).det : ℝ) : ℂ) = r at *
  generalize ((g : GL (Fin 2) ℝ) 0 0 : ℂ) - (g : GL (Fin 2) ℝ) 1 0 * τ = D at *
  generalize ((g : GL (Fin 2) ℝ) 1 1 : ℂ) * τ - (g : GL (Fin 2) ℝ) 0 1 = N at *
  have hD1 : D ≠ 0 := right_ne_zero_of_mul hD0
  have h1 : r⁻¹ * N / (r⁻¹ * D) - I = (N - I * D) / D := by field_simp
  have h2 : r⁻¹ * N / (r⁻¹ * D) + I = (N + I * D) / D := by field_simp
  rw [h2] at hτ
  have hQ : N + I * D ≠ 0 := (div_ne_zero_iff.1 hτ).1
  rw [h1, h2]
  generalize N - I * D = P
  generalize N + I * D = Q at hQ
  simp only [div_pow, mul_pow, inv_pow, pow_add]
  field_simp

/-- Differentiation of `det ^ (μ / 2) (√ det) ^ n` along a curve through the identity. -/
private theorem hasDerivAt_cpow_mul_sqrt_pow {δ : ℝ → ℝ} {t : ℝ} (n : ℕ) (μ : ℂ) (h0 : δ 0 = 1)
    (h : HasDerivAt δ t 0) :
    HasDerivAt (fun s ↦ (δ s : ℂ) ^ (μ / 2) * (√(δ s) : ℂ) ^ n) ((μ + n) * (t / 2)) 0 := by
  have h1 : HasDerivAt (fun s ↦ (δ s : ℂ) ^ (μ / 2)) (μ / 2 * t) 0 := by
    have h' : HasDerivAt (fun z : ℂ ↦ z ^ (μ / 2)) (μ / 2) (δ 0 : ℂ) := by
      simpa [h0] using (hasDerivAt_id (δ 0 : ℂ)).cpow_const (c := μ / 2) (by simp [h0])
    exact HasDerivAt.comp (h := fun s ↦ (δ s : ℂ)) (0 : ℝ) h' h.ofReal_comp
  have h2 : HasDerivAt (fun s ↦ (√(δ s) : ℂ)) (t / 2) 0 := by
    simpa [h0] using (h.sqrt (by simp [h0])).ofReal_comp
  convert h1.mul (h2.pow n) using 1
  simp only [Pi.pow_apply, h0, Real.sqrt_one, ofReal_one, one_cpow, one_pow]
  ring

/-- The derivative of `N - i D` in the direction `X`, in terms of `z - i` and `z + i`. -/
private theorem numerator_sub_eq_compactCoord (X : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (X 1 1 * z - X 0 1 : ℂ) - I * (X 0 0 - X 1 0 * z) =
      (compactCoordOne (X.map (algebraMap ℝ ℂ)) - compactCoordH (X.map (algebraMap ℝ ℂ))) *
          (z - I) - compactCoordX (X.map (algebraMap ℝ ℂ)) * (z + I) := by
  simp only [compactCoordOne_apply, compactCoordH_apply, compactCoordX_apply, map_apply,
    coe_algebraMap]
  grind [I_sq]

/-- The derivative of `N + i D` in the direction `X`, in terms of `z - i` and `z + i`. -/
private theorem numerator_add_eq_compactCoord (X : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (X 1 1 * z - X 0 1 : ℂ) + I * (X 0 0 - X 1 0 * z) =
      (compactCoordOne (X.map (algebraMap ℝ ℂ)) + compactCoordH (X.map (algebraMap ℝ ℂ))) *
          (z + I) - compactCoordY (X.map (algebraMap ℝ ℂ)) * (z - I) := by
  simp only [compactCoordOne_apply, compactCoordH_apply, compactCoordY_apply, map_apply,
    coe_algebraMap]
  grind [I_sq]

private theorem half_add_eq_compactCoordOne (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ((X 0 0 + X 1 1 : ℝ) : ℂ) / 2 = compactCoordOne (X.map (algebraMap ℝ ℂ)) := by
  simp [compactCoordOne_apply]

/-- The product rule for `t ↦ δ(t) P(t) ^ j / Q(t) ^ (n + j)` at a point where `δ = 1`, `P = p` and
`Q = q`, with `δ' = (μ + n) x₁`, `P' = (x₁ - x_H) p - x_X q` and `Q' = (x₁ + x_H) q - x_Y p`, sorted
by the functions `p ^ i / q ^ (n + i)`. -/
private theorem productRule_eq_weights (hn : 1 ≤ n) (j : ℕ) (μ x₁ xH xX xY p : ℂ) {q : ℂ}
    (hq : q ≠ 0) :
    ((μ + n) * x₁ * p ^ j + j * p ^ (j - 1) * ((x₁ - xH) * p - xX * q)) * (q ^ (n + j))⁻¹ +
        p ^ j * (-((n + j) * q ^ (n + j - 1) * ((x₁ + xH) * q - xY * p)) / (q ^ (n + j)) ^ 2) =
      (μ * x₁ - (n + 2 * j) * xH) * (p ^ j * (q ^ (n + j))⁻¹) -
          j * xX * (p ^ (j - 1) * (q ^ (n + (j - 1)))⁻¹) +
        (n + j) * xY * (p ^ (j + 1) * (q ^ (n + (j + 1)))⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases j with - | j
  · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero, pow_zero,
      Nat.add_sub_cancel, pow_one, one_mul]
    field_simp
    push_cast
    ring
  · rw [show k + 1 + (j + 1) - 1 = k + j + 1 by omega, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-- **The derivative at the identity of the action of `GL(2, ℝ)⁺` on a weight vector.** Let `m` be
a curve in `GL(2, ℝ)` with `m 0 = 1` and derivative `X` at `0`, which stays in `GL(2, ℝ)⁺`. Then
`t ↦ det(m t) ^ (μ / 2) (m t • e_j)` has, at each point of `ℍ`, the derivative
`(μ x₁ - (n + 2 j) x_H) e_j - j x_X e_{j - 1} + (n + j) x_Y e_{j + 1}` at `0`, where
`x_H, x_X, x_Y, x₁` are the coordinates of `X` in the compact Cartan basis `H_c, X_c, Y_c, 1`. For
`j = 0` the term with `e_{j - 1}` vanishes. -/
theorem hasDerivAt_cpow_det_mul_representative_gl2PosDiscreteSeries_discreteSeriesWeightVector
    (hn : 2 ≤ n) (j : ℕ) (μ : ℂ) {m : ℝ → GL(2, ℝ)⁺} (h0 : m 0 = 1) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : ∀ i k, HasDerivAt (fun t ↦ (m t : GL (Fin 2) ℝ) i k) (X i k) 0) (τ : ℍ) :
    HasDerivAt (fun t ↦ (((m t : GL (Fin 2) ℝ).det : ℝ) : ℂ) ^ (μ / 2) *
        WeightedBergmanSpace.representative
          (gl2PosDiscreteSeries n (m t) (discreteSeriesWeightVector hn j)) τ)
      ((μ * compactCoordOne (X.map (algebraMap ℝ ℂ)) -
            (n + 2 * j) * compactCoordH (X.map (algebraMap ℝ ℂ))) *
          WeightedBergmanSpace.representative (discreteSeriesWeightVector hn j) τ -
        j * compactCoordX (X.map (algebraMap ℝ ℂ)) *
          WeightedBergmanSpace.representative (discreteSeriesWeightVector hn (j - 1)) τ +
        (n + j) * compactCoordY (X.map (algebraMap ℝ ℂ)) *
          WeightedBergmanSpace.representative (discreteSeriesWeightVector hn (j + 1)) τ) 0 := by
  have hτ : (τ : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
  have hdet (t : ℝ) : ((m t : GL (Fin 2) ℝ).det : ℝ) =
      (m t : GL (Fin 2) ℝ) 0 0 * (m t : GL (Fin 2) ℝ) 1 1 -
        (m t : GL (Fin 2) ℝ) 0 1 * (m t : GL (Fin 2) ℝ) 1 0 := by
    rw [GeneralLinearGroup.val_det_apply, det_fin_two]
  have hδ : HasDerivAt (fun t ↦ ((m t : GL (Fin 2) ℝ).det : ℝ)) (X 0 0 + X 1 1) 0 := by
    simp only [hdet]
    convert ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0)) using 1
    simp [h0]
  have hc (i k : Fin 2) := (hm i k).ofReal_comp
  have hN := ((hc 1 1).mul_const (τ : ℂ)).sub (hc 0 1)
  have hD := ((hc 0 0).sub ((hc 1 0).mul_const (τ : ℂ))).const_mul I
  have hP := (hN.sub hD).pow j
  have hQ := ((hN.add hD).pow (n + j)).fun_inv (by simp [h0, hτ])
  have h := ((hasDerivAt_cpow_mul_sqrt_pow n μ (by simp [h0]) hδ).mul hP).mul hQ
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)) ?_
  · simp only [representative_gl2PosDiscreteSeries_discreteSeriesWeightVector, Pi.mul_apply,
      Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
    ring
  · -- evaluate the factors at `m 0 = 1`, where `P = τ - i` and `Q = τ + i`
    have h00 : (m 0 : GL (Fin 2) ℝ) 0 0 = 1 := by simp [h0]
    have h01 : (m 0 : GL (Fin 2) ℝ) 0 1 = 0 := by simp [h0]
    have h10 : (m 0 : GL (Fin 2) ℝ) 1 0 = 0 := by simp [h0]
    have h11 : (m 0 : GL (Fin 2) ℝ) 1 1 = 1 := by simp [h0]
    have hd : ((m 0 : GL (Fin 2) ℝ).det : ℝ) = 1 := by simp [h0]
    simp only [representative_discreteSeriesWeightVector, Pi.mul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.pow_apply, h00, h01, h10, h11, hd, Real.sqrt_one, ofReal_one, ofReal_zero,
      one_cpow, one_pow, one_mul, zero_mul, sub_zero, mul_one, Nat.cast_add]
    rw [numerator_sub_eq_compactCoord, numerator_add_eq_compactCoord, half_add_eq_compactCoordOne]
    exact productRule_eq_weights (by omega) j μ _ _ _ _ (τ - I : ℂ) hτ

end TauCeti
