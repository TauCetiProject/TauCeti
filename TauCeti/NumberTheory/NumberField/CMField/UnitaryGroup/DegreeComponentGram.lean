/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DegreeComponent
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# Unimodular hermitian matrices over `Ô` carried to their part between opposite degrees

Let `E` be a CM field containing a primitive seventh root of unity, let `Ô` be its integral
finite adeles, and give the indices of a square matrix integer weights `w : ι → ℤ`. Let `G` be a
hermitian matrix over `Ô` with unit determinant whose entries vanish when `w i + w j > 0` and
whose inverse has entries vanishing when `w i + w j < 0`. Then the part `G₀` of `G` on the entries
with `w i + w j = 0` (the degree `0` component of `G` from the weights `w` on the columns to `-w`
on the rows) is congruent to `G` by an invertible matrix `n` over `Ô` with `n - 1` raising the
weights: `nᴴ * G * n = G₀`.

This is the algebraic core of the Iwasawa decomposition for the flag of the grades of a graded
hermitian space. There `G` is the Gram matrix of a basis `b` of a lattice such that `b` and `b⁻¹`
do not lower the grades; when the form itself pairs only opposite grades, `G₀` is the Gram matrix
of the part `b₀` of `b` between equal grades (by `Matrix.degreeComponent_mul`). That step needs a
grading of the framed hermitian space and is not done here.

## Main results

* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent`: the congruence
  `nᴴ * G * n = G₀` with `n - 1` raising the weights by at least `1`.

## Method

`G₀` is unimodular, its inverse being the corresponding part of `G⁻¹`
(`Matrix.degreeComponent_nonsing_inv_mul_degreeComponent`). Hence `G = G₀ * (1 + T)` where
`T = G₀⁻¹ * (G - G₀)` raises the weights by at least `1` and is self-adjoint for `G₀`. The Gauss
period `a = -(ζ + ζ ^ 2 + ζ ^ 4)` of a primitive seventh root of unity `ζ` has `a + conj a = 1`,
and `Matrix.exists_conjTranspose_mul_mul_one_add_mul_eq` removes `T`.

## Attribution

The statement is adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Periods/GradedLattice.lean`, declaration `New.exists_gram_eq_degreeZeroPart`.
There the Gram matrix is given as `kᴴ * k` for `k` in `GL(Ô)`; here it is any unimodular
hermitian matrix over `Ô`. The proof is not grh-lean's: removing the self-adjoint error `T` with
the Gauss period, instead of orthonormal frames and Witt's theorem, follows a suggestion of the
Tau Ceti contributor `witeg4`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

public section

open IsDedekindDomain NumberField

namespace Matrix.IsHermitian

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **A unimodular hermitian matrix over `Ô` is congruent to its part between opposite weights,
by a unipotent matrix.** Let `E` contain a primitive seventh root of unity and let `G` be a
hermitian matrix over the integral finite adeles `Ô` with unit determinant. Let `w : ι → ℤ` be
weights with `G i j = 0` when `w i + w j > 0` and `G⁻¹ i j = 0` when `w i + w j < 0`. Then some
invertible `n` over `Ô` with `n - 1` raising the weights by at least `1` carries `G` to its part
on the entries with `w i + w j = 0`. -/
theorem exists_conjTranspose_mul_mul_eq_degreeComponent
    {G : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)} (hG : G.IsHermitian)
    (hdet : IsUnit G.det) {ζ : E} (hζ : IsPrimitiveRoot ζ 7)
    {w : ι → ℤ} (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    ∃ n, IsUnit n ∧ RaisesDegree w 1 (n - 1) ∧ nᴴ * G * n = G.degreeComponent w (-w) 0 := by
  set B := G.degreeComponent w (-w) 0
  have hBG := degreeComponent_nonsing_inv_mul_degreeComponent hdet hG_zero hG_inv_zero
  have hBdet : IsUnit B.det := isUnit_det_of_left_inverse hBG
  have hB : Bᴴ = B := by rw [← degreeComponent_conjTranspose, hG.eq, neg_neg]
  -- the Gauss period `a = -(ζ + ζ ^ 2 + ζ ^ 4)` has `a + conj a = 1`
  obtain ⟨η, rfl⟩ : ∃ η : 𝓞 E, (η : E) = ζ := ⟨⟨ζ, hζ.isIntegral (by norm_num)⟩, rfl⟩
  have ha := congrArg (algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E))
    (IsCMField.add_eq_one_and_mul_eq_two_of_isPrimitiveRoot_seven
      (hζ.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 E) E))).1
  rw [map_add, map_one, ← IsCMField.star_algebraMap_integralAdeles] at ha
  -- `T = B⁻¹ * (G - B)` raises the weights: `B⁻¹` pairs opposite weights and `G - B` lives on the
  -- entries of negative total weight
  have hT : RaisesDegree w 1 (B⁻¹ * (G - B)) := by
    refine raisesDegree_iff.2 fun r s h ↦ ?_
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := left_ne_zero_of_mul hk
    have h₂ := right_ne_zero_of_mul hk
    rw [inv_eq_left_inv hBG] at h₁
    simp only [B, Matrix.sub_apply, degreeComponent_apply, Pi.neg_apply, add_zero] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp only [sub_self, sub_zero, ne_eq, not_true_eq_false] at h₁ h₂
    have : ¬0 < w k + w s := fun h' ↦ h₂ (hG_zero k s h')
    omega
  have hTB : (B⁻¹ * (G - B))ᴴ * B = B * (B⁻¹ * (G - B)) := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_sub, hG.eq, hB,
      nonsing_inv_mul_cancel_right (A := B) _ hBdet, mul_nonsing_inv_cancel_left (A := B) _ hBdet]
  obtain ⟨n, hn, hnG⟩ := exists_conjTranspose_mul_mul_one_add_mul_eq ha hT hTB
  rw [Matrix.mul_add, Matrix.mul_one, mul_nonsing_inv_cancel_left (A := B) _ hBdet,
    add_sub_cancel] at hnG
  exact ⟨n, by simpa using (hn.isNilpotent one_pos).isUnit_one_add, hn, hnG⟩

end Matrix.IsHermitian
