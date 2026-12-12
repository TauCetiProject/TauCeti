/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Matrix.WeakRegularSplitting
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Comparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries

/-!
# The rate of a regular splitting

Let `A = M - N` be a weak regular splitting of a real square matrix: `M` is invertible, and `M⁻¹`
and `G = M⁻¹ * N` are entrywise nonnegative. If `A` is invertible with entrywise nonnegative
inverse, then the spectral radius of `G` over `ℂ` is `τ / (1 + τ)`, where `τ` is the spectral
radius of `T = A⁻¹ * N`. So the stationary iteration converges at the rate `τ / (1 + τ) < 1`.
Regular splittings and their convergence theory are due to Varga (*Matrix Iterative Analysis*).

Let `A` be invertible with entrywise nonnegative inverse. Two regular splittings
`A = M₁ - N₁ = M₂ - N₂` with `N₁ ≤ N₂` entrywise compare in the same direction: the spectral
radius of `M₁⁻¹ * N₁` is at most that of `M₂⁻¹ * N₂`, because
`0 ≤ A⁻¹ * N₁ ≤ A⁻¹ * N₂` and `t ↦ t / (1 + t)` is increasing on `[0, ∞)`.

The proof uses only Perron eigenvectors. A nonnegative eigenvector `x` of `G` for its spectral
radius `g` satisfies `(1 - g) • (T *ᵥ x) = g • x`, and `g < 1` by the convergence criterion of
weak regular splittings, so `g / (1 - g) ≤ τ` by the Collatz–Wielandt bound. A nonnegative
eigenvector `y` of `T` for `τ` satisfies `(1 + τ) • (G *ᵥ y) = τ • y`, so `τ / (1 + τ) ≤ g`.
Both eigenvector relations are instances of
`Matrix.smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul`, for `A = M + (-1) • N` and for
`M = A + 1 • N`.

## Main results

* `Matrix.spectralRadius_inv_mul_eq_of_weakRegular`: for a weak regular splitting `A = M - N` of
  an invertible `A` with entrywise nonnegative inverse, `ρ(M⁻¹ * N) = τ / (1 + τ)` with
  `τ = ρ(A⁻¹ * N)`.
* `Matrix.spectralRadius_inv_mul_eq`: the same identity for a regular splitting.
* `Matrix.isUnit_and_inv_nonneg_of_eq_sub_of_le`: if `A = M - N` is a regular splitting of an
  invertible `A` with entrywise nonnegative inverse and `A = M' - N'` with `0 ≤ N' ≤ N`, then `M'`
  is invertible with entrywise nonnegative inverse.
* `Matrix.spectralRadius_inv_mul_le_spectralRadius_inv_mul_of_le`: if `A` is invertible with
  entrywise nonnegative inverse, and `A = M₁ - N₁ = M₂ - N₂` are two regular splittings with
  `N₁ ≤ N₂`, then the spectral radius of the first is at most that of the second.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 4.4, p. 118, the convergence criterion that this file refines.
* R. S. Varga, *Matrix Iterative Analysis*, Prentice-Hall, Englewood Cliffs, 1962; second
  edition, Springer Series in Computational Mathematics 27, Springer, Berlin, 2000: regular
  splittings and the comparison theorem for regular splittings.
* L. Elsner, *Comparisons of weak regular splittings and multisplitting methods*,
  Numer. Math. 56 (1989), 283-289: Section 3, Lemma, case a), the comparison argument that
  `Matrix.spectralRadius_inv_mul_le_spectralRadius_inv_mul_of_le` follows.
-/

public section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a weak regular splitting `A = M - N` of an invertible `A` with entrywise nonnegative
inverse, the spectral radii of `A⁻¹ * N` and `M⁻¹ * N` are `τ` and `τ / (1 + τ)` for a real
`τ ≥ 0`. -/
private theorem exists_spectralRadius_eq_div_of_weakRegular {A M N : Matrix ι ι ℝ}
    (hAMN : A = M - N) (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j)
    (hG : ∀ i j, 0 ≤ (M⁻¹ * N) i j) (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    ∃ τ : ℝ, 0 ≤ τ ∧ spectralRadius ℂ ((A⁻¹ * N).map ((↑) : ℝ → ℂ)) = ENNReal.ofReal τ ∧
      spectralRadius ℂ ((M⁻¹ * N).map ((↑) : ℝ → ℂ)) = ENNReal.ofReal (τ / (1 + τ)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, le_rfl, by simp [spectralRadius_of_subsingleton]⟩
  have hρ := (spectralRadius_inv_mul_lt_one_iff_of_weakRegular hAMN hM hMinv hG).2 ⟨hA, hAinv⟩
  -- `A⁻¹ * N = (1 - G)⁻¹ * G` is nonnegative by the Neumann series criterion.
  obtain ⟨-, hGinv⟩ := (spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg hG).1 hρ
  have hMd := (isUnit_iff_isUnit_det M).1 hM
  have hTG : A⁻¹ * N = (1 - M⁻¹ * N)⁻¹ * (M⁻¹ * N) := by
    rw [← inv_mul_eq_one_sub_inv_mul hAMN hM, mul_inv_rev, nonsing_inv_nonsing_inv _ hMd,
      Matrix.mul_assoc, mul_nonsing_inv_cancel_left M N hMd]
  have hT (i j : ι) : 0 ≤ (A⁻¹ * N) i j := by
    rw [hTG]
    exact mul_apply_nonneg hGinv hG i j
  obtain ⟨g, hg, hρG, x, hx, hx0, hGx⟩ := exists_mulVec_eq_smul_of_nonneg hG
  obtain ⟨τ, hτ, hρT, y, hy, hy0, hTy⟩ := exists_mulVec_eq_smul_of_nonneg hT
  rw [hρG, ENNReal.ofReal_lt_one] at hρ
  refine ⟨τ, hτ, hρT, hρG.trans (congrArg ENNReal.ofReal (le_antisymm ?_ ?_))⟩
  · -- `T *ᵥ x = (g / (1 - g)) • x`, so `g / (1 - g) ≤ τ`.
    have hTx := smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul (d := -1) hM hA
      (by rw [hAMN, neg_one_smul, sub_eq_add_neg]) hGx
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hT hx hx0 (t := g / (1 - g)) <| by
      rw [div_eq_inv_mul, mul_smul, ← hTx, neg_one_mul, ← sub_eq_add_neg,
        inv_smul_smul₀ (sub_pos.2 hρ).ne']
    rw [hρT, ENNReal.ofReal_le_ofReal_iff hτ, div_le_iff₀ (sub_pos.2 hρ)] at hle
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- `G *ᵥ y = (τ / (1 + τ)) • y`, so `τ / (1 + τ) ≤ g`.
    have hGy := smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul (d := 1) hA hM
      (by rw [hAMN, one_smul, sub_add_cancel]) hTy
    have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hG hy hy0 (t := τ / (1 + τ)) <| by
      rw [div_eq_inv_mul, mul_smul, ← hGy, one_mul, inv_smul_smul₀ (by positivity)]
    rwa [hρG, ENNReal.ofReal_le_ofReal_iff hg] at hle

/-- **The rate of a weak regular splitting.** Let `A = M - N` with `M` invertible, `M⁻¹` and
`M⁻¹ * N` entrywise nonnegative, and `A` invertible with entrywise nonnegative inverse. Then the
spectral radius of `M⁻¹ * N` is `τ / (1 + τ)`, where `τ` is the spectral radius of `A⁻¹ * N`,
both viewed as complex matrices. -/
theorem spectralRadius_inv_mul_eq_of_weakRegular {A M N : Matrix ι ι ℝ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j) (hG : ∀ i j, 0 ≤ (M⁻¹ * N) i j)
    (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    spectralRadius ℂ ((M⁻¹ * N).map ((↑) : ℝ → ℂ)) =
      spectralRadius ℂ ((A⁻¹ * N).map ((↑) : ℝ → ℂ)) /
        (1 + spectralRadius ℂ ((A⁻¹ * N).map ((↑) : ℝ → ℂ))) := by
  obtain ⟨τ, hτ, hρT, hρG⟩ :=
    exists_spectralRadius_eq_div_of_weakRegular hAMN hM hMinv hG hA hAinv
  rw [hρG, hρT, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hτ,
    ENNReal.ofReal_one]

/-- **The rate of a regular splitting.** Let `A = M - N` with `M` invertible, `M⁻¹` and `N`
entrywise nonnegative, and `A` invertible with entrywise nonnegative inverse. Then the spectral
radius of `M⁻¹ * N` is `τ / (1 + τ)`, where `τ` is the spectral radius of `A⁻¹ * N`, both viewed
as complex matrices. -/
theorem spectralRadius_inv_mul_eq {A M N : Matrix ι ι ℝ} (hAMN : A = M - N)
    (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j) (hN : ∀ i j, 0 ≤ N i j)
    (hA : IsUnit A) (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    spectralRadius ℂ ((M⁻¹ * N).map ((↑) : ℝ → ℂ)) =
      spectralRadius ℂ ((A⁻¹ * N).map ((↑) : ℝ → ℂ)) /
        (1 + spectralRadius ℂ ((A⁻¹ * N).map ((↑) : ℝ → ℂ))) :=
  spectralRadius_inv_mul_eq_of_weakRegular hAMN hM hMinv (mul_apply_nonneg hMinv hN) hA hAinv

/-- Let `A = M - N` be a regular splitting of an invertible `A` with entrywise nonnegative
inverse. If `A = M' - N'` with `0 ≤ N' ≤ N` entrywise, then `M'` is invertible with entrywise
nonnegative inverse, so `A = M' - N'` is a regular splitting too. -/
theorem isUnit_and_inv_nonneg_of_eq_sub_of_le {A M N M' N' : Matrix ι ι ℝ} (hAMN : A = M - N)
    (hAMN' : A = M' - N') (hM : IsUnit M) (hMinv : ∀ i j, 0 ≤ M⁻¹ i j)
    (hN' : ∀ i j, 0 ≤ N' i j) (hle : ∀ i j, N' i j ≤ N i j) (hA : IsUnit A)
    (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    IsUnit M' ∧ ∀ i j, 0 ≤ M'⁻¹ i j := by
  -- `M' = M - (N - N')` is a regular splitting of `M'`, and its iteration matrix
  -- `M⁻¹ * (N - N')` lies between `0` and `M⁻¹ * N`.
  have hM' : M' = M - (N - N') := by
    rw [sub_eq_iff_eq_add.1 hAMN'.symm, hAMN]
    abel
  have hD (i j : ι) : 0 ≤ (N - N') i j := sub_nonneg.2 (hle i j)
  have hK (i j : ι) : (M⁻¹ * (N - N')) i j ≤ (M⁻¹ * N) i j := by
    rw [Matrix.mul_apply', Matrix.mul_apply']
    exact dotProduct_le_dotProduct_of_nonneg_left (fun k ↦ sub_le_self _ (hN' k j))
      fun k ↦ hMinv i k
  refine (spectralRadius_inv_mul_lt_one_iff hM' hM hMinv hD).1 <|
    (spectralRadius_le_spectralRadius_of_nonneg_of_le (mul_apply_nonneg hMinv hD) hK).trans_lt <|
      (spectralRadius_inv_mul_lt_one_iff hAMN hM hMinv fun i j ↦
        (hN' i j).trans (hle i j)).2 ⟨hA, hAinv⟩

/-- **Comparison of regular splittings.** Let `A` be invertible with entrywise nonnegative
inverse, and let `A = M₁ - N₁ = M₂ - N₂` with `M₂` invertible, `M₂⁻¹` entrywise nonnegative and
`0 ≤ N₁ ≤ N₂` entrywise. Then the spectral radius of `M₁⁻¹ * N₁` is at most that of `M₂⁻¹ * N₂`,
both viewed as complex matrices.

Both splittings are then regular, and for regular splittings this is Varga's comparison theorem.
The proof follows case a) of the Lemma in Section 3 of Elsner, *Comparisons of weak regular
splittings and multisplitting methods* (1989). -/
theorem spectralRadius_inv_mul_le_spectralRadius_inv_mul_of_le {A M₁ N₁ M₂ N₂ : Matrix ι ι ℝ}
    (hAMN₁ : A = M₁ - N₁) (hAMN₂ : A = M₂ - N₂) (hM₂ : IsUnit M₂) (hM₂inv : ∀ i j, 0 ≤ M₂⁻¹ i j)
    (hN₁ : ∀ i j, 0 ≤ N₁ i j) (hN : ∀ i j, N₁ i j ≤ N₂ i j) (hA : IsUnit A)
    (hAinv : ∀ i j, 0 ≤ A⁻¹ i j) :
    spectralRadius ℂ ((M₁⁻¹ * N₁).map ((↑) : ℝ → ℂ)) ≤
      spectralRadius ℂ ((M₂⁻¹ * N₂).map ((↑) : ℝ → ℂ)) := by
  have hN₂ (i j : ι) : 0 ≤ N₂ i j := (hN₁ i j).trans (hN i j)
  obtain ⟨hM₁, hM₁inv⟩ :=
    isUnit_and_inv_nonneg_of_eq_sub_of_le hAMN₂ hAMN₁ hM₂ hM₂inv hN₁ hN hA hAinv
  obtain ⟨τ₁, hτ₁, hρT₁, hρG₁⟩ := exists_spectralRadius_eq_div_of_weakRegular hAMN₁ hM₁ hM₁inv
    (mul_apply_nonneg hM₁inv hN₁) hA hAinv
  obtain ⟨τ₂, hτ₂, hρT₂, hρG₂⟩ := exists_spectralRadius_eq_div_of_weakRegular hAMN₂ hM₂ hM₂inv
    (mul_apply_nonneg hM₂inv hN₂) hA hAinv
  -- `0 ≤ A⁻¹ * N₁ ≤ A⁻¹ * N₂`, so `τ₁ ≤ τ₂`.
  have hτ : τ₁ ≤ τ₂ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hτ₂, ← hρT₁, ← hρT₂]
    refine spectralRadius_le_spectralRadius_of_nonneg_of_le (mul_apply_nonneg hAinv hN₁)
      fun i j ↦ ?_
    rw [Matrix.mul_apply', Matrix.mul_apply']
    exact dotProduct_le_dotProduct_of_nonneg_left (fun k ↦ hN k j) fun k ↦ hAinv i k
  rw [hρG₁, hρG₂]
  exact ENNReal.ofReal_le_ofReal (TauCeti.div_one_add_mono hτ₁ hτ)

end Matrix
