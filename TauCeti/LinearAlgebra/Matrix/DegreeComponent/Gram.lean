/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree

/-!
# Unimodular hermitian matrices carried to their part between opposite degrees

Let `A` be a commutative star ring containing an element `a` with `a + star a = 1`, and give the
indices of a square matrix integer weights `w : ι → ℤ`. Let `G` be a hermitian matrix over `A`
with unit determinant whose entries vanish when `w i + w j > 0` and whose inverse has entries
vanishing when `w i + w j < 0`. Then the part `G₀` of `G` on the entries with `w i + w j = 0`
(the degree `0` component of `G` from the weights `w` on the columns to `-w` on the rows) is
congruent to `G` by an invertible matrix `n` with `n - 1` raising the weights:
`nᴴ * G * n = G₀`.

This is the algebraic core of the Iwasawa decomposition for the flag of the grades of a graded
hermitian space. There `G` is the Gram matrix of a basis `b` of a lattice such that `b` and `b⁻¹`
do not lower the grades; when the form itself pairs only opposite grades, `G₀` is the Gram matrix
of the part `b₀` of `b` between equal grades (by `Matrix.degreeComponent_mul`).

## Main results

* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one`: the
  congruence `nᴴ * G * n = G₀` with `n - 1` raising the weights by at least `1`.
* `Matrix.RaisesDegree.degreeComponent_conjTranspose_mul_mul`: when `J` pairs only opposite
  weights and `b` raises the weights by at least `0`, the part of `bᴴ * J * b` between opposite
  weights is the Gram matrix of the part `b₀` of `b` between equal weights.
* `Matrix.RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree`: if `b` raises the weights by at
  least `0` and has a right inverse `b'`, and `n`, with `n - 1` raising them by at least `1`, gives
  `b * n` the Gram matrix of `b₀`, then `b * n * b'₀` is an isometry of `J` differing from `1` by
  a matrix raising the weights by at least `1`.

## Method

`G₀` is unimodular, its inverse being the corresponding part of `G⁻¹`
(`Matrix.degreeComponent_nonsing_inv_mul_degreeComponent`). Hence `G = G₀ * (1 + T)` where
`T = G₀⁻¹ * (G - G₀)` raises the weights by at least `1` and is self-adjoint for `G₀`, and
`Matrix.exists_conjTranspose_mul_mul_one_add_mul_eq` removes `T` using `a`.

## Attribution

The statement is adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Periods/GradedLattice.lean`, declaration `New.exists_gram_eq_degreeZeroPart`.
There the ring is the integral finite adeles `Ô` of a CM field and the Gram matrix is given as
`kᴴ * k` for `k` in `GL(Ô)`; here it is any unimodular hermitian matrix over a commutative star
ring with an element `a` such that `a + star a = 1`. The proof is not grh-lean's: removing the
self-adjoint error `T`, instead of orthonormal frames and Witt's theorem, follows a suggestion
of the Tau Ceti contributor `witeg4`.

`Matrix.RaisesDegree.sub_degreeComponent`,
`Matrix.RaisesDegree.degreeComponent_conjTranspose_mul_mul` and
`Matrix.RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree` are adapted from
leanprover-community/riemann-hypothesis (at commit bc0e48a9c6, Apache 2.0, descending from
grh-lean), file `src/Lib/Weil/Periods/GradedLattice.lean`, declarations
`New.HasDegreeGe.sub_degreeZeroPart`, `New.Grading.exists_gram_mul_eq_gram_degreeZeroPart` and
`New.Grading.exists_mem_unipotent_lattice_iff`.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

public section

namespace Matrix

variable {ι A : Type*}

/-- The part of a matrix between equal weights raises the weights by at least `0`. -/
theorem raisesDegree_degreeComponent [Zero A] (M : Matrix ι ι A) (w : ι → ℤ) :
    RaisesDegree w 0 (M.degreeComponent w w 0) := raisesDegree_iff.2 fun r s h ↦ by
  simp only [degreeComponent_apply, add_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  omega

/-- Removing from a matrix raising the weights by at least `0` its part between equal weights
leaves a matrix raising them by at least `1`. -/
theorem RaisesDegree.sub_degreeComponent [AddGroup A] {w : ι → ℤ} {b : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) : RaisesDegree w 1 (b - b.degreeComponent w w 0) := by
  refine raisesDegree_iff.2 fun r s h ↦ ?_
  by_cases hrs : w r = w s + 0
  · simp [hrs] at h
  · have := raisesDegree_iff.1 hb r s fun h0 ↦ h (by simp [h0])
    omega

/-- The Gram matrix of a product regroups: `(M N)ᴴ J (M N) = Nᴴ (Mᴴ J M) N`. -/
theorem conjTranspose_mul_mul_mul_same {m n p : Type*} [Fintype m] [Fintype n]
    [NonUnitalSemiring A] [StarRing A] (M : Matrix m n A) (N : Matrix n p A) (J : Matrix m m A) :
    (M * N)ᴴ * J * (M * N) = Nᴴ * (Mᴴ * J * M) * N := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

section Semiring

variable [Fintype ι] [NonUnitalNonAssocSemiring A] [StarAddMonoid A] {w : ι → ℤ}

/-- Let `b` raise the weights `w` by at least `0` and let `J` pair only opposite weights. Then the
entries of `bᴴ * J` vanish where `w i + w j > 0`. -/
theorem RaisesDegree.conjTranspose_mul_apply_eq_zero {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) {i j : ι}
    (h : 0 < w i + w j) : (bᴴ * J) i j = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : b k i = 0
  · simp [hk]
  have := raisesDegree_iff.1 hb k i hk
  simp [hJ k j (by omega)]

/-- Let `b` raise the weights `w` by at least `0` and let `J` pair only opposite weights. Then the
entries of the Gram matrix `bᴴ * J * b` vanish where `w i + w j > 0`. -/
theorem RaisesDegree.conjTranspose_mul_mul_apply_eq_zero {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) {i j : ι}
    (h : 0 < w i + w j) : (bᴴ * J * b) i j = 0 := by
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : b l j = 0
  · simp [hl]
  have := raisesDegree_iff.1 hb l j hl
  simp [hb.conjTranspose_mul_apply_eq_zero hJ (i := i) (j := l) (by omega)]

/-- Let `c` raise the weights `w` by at least `0` and let `K` pair only opposite weights. Then the
entries of `c * K * cᴴ` vanish where `w i + w j < 0`. -/
theorem RaisesDegree.mul_mul_conjTranspose_apply_eq_zero {c K : Matrix ι ι A}
    (hc : RaisesDegree w 0 c) (hK : ∀ i j, w i + w j ≠ 0 → K i j = 0) {i j : ι}
    (h : w i + w j < 0) : (c * K * cᴴ) i j = 0 := by
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : c j l = 0
  · simp [hl]
  have := raisesDegree_iff.1 hc j l hl
  have hcK : (c * K) i l = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : c i k = 0
    · simp [hk]
    have := raisesDegree_iff.1 hc i k hk
    simp [hK k l (by omega)]
  simp [hcK]

/-- Let `b` raise the weights `w` by at least `0` and let `J` pair only opposite weights. Then the
part of the Gram matrix `bᴴ * J * b` between opposite weights is the Gram matrix of the part `b₀`
of `b` between equal weights. -/
theorem RaisesDegree.degreeComponent_conjTranspose_mul_mul {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) :
    (bᴴ * J * b).degreeComponent w (-w) 0 =
      (b.degreeComponent w w 0)ᴴ * J * b.degreeComponent w w 0 := by
  have h₁ := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := w) (dst := -w)
    (M := bᴴ * J) (N := b)
    (fun i l h ↦ hb.conjTranspose_mul_apply_eq_zero hJ (by simp at h; omega))
    (fun l j h ↦ hb.apply_eq_zero (by omega))
  have h₂ := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := -w) (dst := -w)
    (M := bᴴ) (N := J)
    (fun i l h ↦ by
      simp only [Pi.neg_apply] at h
      simpa using hb.apply_eq_zero (r := l) (s := i) (by omega))
    (fun l j h ↦ hJ l j (by simp at h; omega))
  have hJ₀ : J.degreeComponent w (-w) 0 = J := by
    ext i j
    by_cases hij : w i + w j = 0
    · simp [show -w i = w j + 0 by omega]
    · simp [hJ i j hij]
  rw [add_zero] at h₁ h₂
  rw [h₁, h₂, hJ₀, ← degreeComponent_conjTranspose]

end Semiring

variable [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A] {w : ι → ℤ}

/-- **A unipotent isometry from a corrected basis.** Let `b` raise the weights by at least `0` and
have a right inverse `b'`, and let `n`, with `n - 1` raising the weights by at least `1`,
give `b * n` the Gram matrix for `J` of the part `b₀` of `b` between equal weights. Then
`v = b * n * b'₀`, where `b'₀` is the part of `b'` between equal weights, is an isometry of `J`
and `v - 1` raises the weights by at least `1`. -/
theorem RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree {b b' J n : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hbb' : b * b' = 1) (hn : RaisesDegree w 1 (n - 1))
    (hbn : (b * n)ᴴ * J * (b * n) = (b.degreeComponent w w 0)ᴴ * J * b.degreeComponent w w 0) :
    (b * n * b'.degreeComponent w w 0)ᴴ * J * (b * n * b'.degreeComponent w w 0) = J ∧
      RaisesDegree w 1 (b * n * b'.degreeComponent w w 0 - 1) := by
  set d := b.degreeComponent w w 0
  set d' := b'.degreeComponent w w 0
  have hb' : RaisesDegree w 0 b' := by
    rw [← inv_eq_right_inv hbb']
    exact hb.inv
  -- the parts of `b` and `b'` between equal weights are inverse to each other
  have hdd' : d * d' = 1 := by
    have := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := w) (dst := w)
      (fun i l h ↦ hb.apply_eq_zero h) (fun l j h ↦ hb'.apply_eq_zero h)
    rw [add_zero, hbb', degreeComponent_one] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul_mul_mul_same, hbn]
    simp only [← Matrix.mul_assoc, ← conjTranspose_mul, hdd', conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hdd', Matrix.mul_one]
  · have : b * n * d' - 1 = (b - d) * n * d' + d * (n - 1) * d' := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hdd']
      abel
    rw [this]
    have hn₀ : RaisesDegree w 0 n := (hn.mono zero_le_one).of_sub_one
    exact ((hb.sub_degreeComponent.mul hn₀).mul (raisesDegree_degreeComponent _ w)).add
      ((((raisesDegree_degreeComponent _ w).mul hn).mul
        (raisesDegree_degreeComponent _ w)).mono (by omega))

end Matrix

namespace Matrix.IsHermitian

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]

/-- **A unimodular hermitian matrix is congruent to its part between opposite weights, by a
unipotent matrix.** Let `a + star a = 1` and let `G` be a hermitian matrix with unit
determinant. Let `w : ι → ℤ` be weights with `G i j = 0` when `w i + w j > 0` and `G⁻¹ i j = 0`
when `w i + w j < 0`. Then some invertible `n` with `n - 1` raising the weights by at least `1`
carries `G` to its part on the entries with `w i + w j = 0`. -/
theorem exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one {a : A}
    (ha : a + star a = 1) {G : Matrix ι ι A} (hG : G.IsHermitian) (hdet : IsUnit G.det)
    {w : ι → ℤ} (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    ∃ n, IsUnit n ∧ RaisesDegree w 1 (n - 1) ∧ nᴴ * G * n = G.degreeComponent w (-w) 0 := by
  set B := G.degreeComponent w (-w) 0
  have hBG := degreeComponent_nonsing_inv_mul_degreeComponent hdet hG_zero hG_inv_zero
  have hBdet : IsUnit B.det := isUnit_det_of_left_inverse hBG
  have hB : Bᴴ = B := by rw [← degreeComponent_conjTranspose, hG.eq, neg_neg]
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
