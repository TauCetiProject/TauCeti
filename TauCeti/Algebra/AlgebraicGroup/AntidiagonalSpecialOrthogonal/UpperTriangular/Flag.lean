/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The isotropic flag and the middle swap in `SO_l^J`

Let `J_l` be the antidiagonal matrix and `O_l^J = {g : g J_l gᵀ = J_l}`, so that
`SO_l^J = O_l^J ∩ SL_l` (`TauCeti.AntidiagonalSpecialOrthogonal`). The subspaces
`⟨e₁, …, e_k⟩` for `k ≤ l / 2` form an isotropic flag for the form of `J_l`. This file proves two
matrix facts about the upper triangular subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.pointsSubgroup`), which are the
matrix part of the conjugation step in the proof that it is a Borel subgroup.

* **The isotropic flag determines the complete flag.** A matrix of `O_l^J` over any commutative
  ring whose first `l / 2` columns are upper triangular is upper triangular. Its inverse is its
  antitranspose `gᴬ i j = g (rev j) (rev i)`, which is block upper triangular for the blocks
  `{0}, …, {l / 2 - 1}` and the rest, and reflecting this through the antidiagonal covers the
  remaining entries. No assumption on `2` is needed.
* **The middle swap.** For the transposition `σ` of an index `a` and its mirror `rev a`, the
  permutation matrix of `σ` lies in `O_l^J` and has determinant `-1` when `a ≠ rev a`. When
  `rev a = a + 1`, which for even `l = 2n ≥ 2` is the case `a = n - 1`, conjugation by it maps the
  upper triangular subgroup of `SO_l^J` to itself, provided `2` is a unit: the `(a, a)` entry of
  `g J_l gᵀ = J_l` reads `2 g_{aa} g_{a, a+1} = 0`, so `g_{a, a+1} = 0`.

Together they let a change-of-basis matrix in `O_l^J` adapted to an isotropic flag be corrected to
one in `SO_l^J`: for even `l`, compose with the middle swap when the determinant is `-1`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.isUpperTriangular_iff_of_mul_formMatrix_mul_transpose`:
  a matrix of `O_l^J` is upper triangular exactly when its first `l / 2` columns are.
* `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.mem_pointsSubgroup_iff_of_mem`: the
  same statement for the points of `SO_l^J`.
* `TauCeti.AntidiagonalSpecialOrthogonal.revSwapGL`: the permutation matrix of the transposition
  of `a` and `rev a`, with `revSwapGL_mem_constantForm_pointsSubgroup` (it preserves `J_l`),
  `det_revSwapGL` (determinant `-1` when `a ≠ rev a`) and `conj_revSwapGL_mem_pointsSubgroup`
  (conjugation preserves `SO_l^J`).
* `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.apply_rev_eq_zero_of_mem`: an upper
  triangular point of `SO_l^J` vanishes at `(a, a + 1)` when `rev a = a + 1` and `2` is a unit.
* `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.conj_revSwapGL_mem_pointsSubgroup`:
  conjugation by the middle swap preserves the upper triangular points of `SO_l^J`.
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {A : Type*} [CommRing A] {l : ℕ}

/-! ### The isotropic flag determines the complete flag -/

/-- **The isotropic flag determines the complete flag.** A matrix with `g J_l gᵀ = J_l` is upper
triangular exactly when its first `l / 2` columns are. -/
theorem isUpperTriangular_iff_of_mul_formMatrix_mul_transpose {g : Matrix (Fin l) (Fin l) A}
    (hg : g * formMatrix A l * gᵀ = formMatrix A l) :
    g.IsUpperTriangular ↔ ∀ i j : Fin l, (j : ℕ) < l / 2 → j < i → g i j = 0 := by
  refine ⟨fun h i j _ hij ↦ h hij, fun h ↦ ?_⟩
  rw [mul_formMatrix_mul_transpose_eq_iff] at hg
  let b : Fin l → ℕ := fun i ↦ min (i : ℕ) (l / 2)
  have hb : g.BlockTriangular b := fun i j hij ↦ by
    simp only [b] at hij
    exact h i j (by omega) (by rw [Fin.lt_def]; omega)
  let : Invertible g := invertibleOfRightInverse g _ hg
  have hinv := blockTriangular_inv_of_blockTriangular hb
  rw [inv_eq_right_inv hg] at hinv
  intro i j hij
  have hij' : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hij
  by_cases hj : (j : ℕ) < l / 2
  · exact h i j hj (Fin.lt_def.mpr hij')
  have := hinv (i := Fin.rev j) (j := Fin.rev i) (by
    simp only [b, Fin.val_rev]
    omega)
  simpa using this

namespace UpperTriangular

/-- **The upper triangular points of `SO_l^J` are the stabilizer of the isotropic flag.** A point
of `SO_l^J` is upper triangular exactly when its first `l / 2` columns are. -/
theorem mem_pointsSubgroup_iff_of_mem {g : GL (Fin l) A}
    (hg : g ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l A) :
    g ∈ pointsSubgroup l A ↔
      ∀ i j : Fin l, (j : ℕ) < l / 2 → j < i → (g : Matrix (Fin l) (Fin l) A) i j = 0 := by
  rw [mem_pointsSubgroup_iff, ← isUpperTriangular_iff_of_mul_formMatrix_mul_transpose
    ((AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff g).mp hg).2]
  exact and_iff_right hg

end UpperTriangular

/-! ### The middle swap -/

/-- The transposition of an index `a` and its mirror image `rev a`. -/
def revSwap (a : Fin l) : Equiv.Perm (Fin l) :=
  Equiv.swap a (Fin.rev a)

/-- The transposition of `a` and `rev a` commutes with `rev`. -/
theorem rev_revSwap (a i : Fin l) : Fin.rev (revSwap a i) = revSwap a (Fin.rev i) := by
  simp only [revSwap, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- The transposition of `a` and `rev a` is an involution. -/
@[simp]
theorem revSwap_revSwap (a i : Fin l) : revSwap a (revSwap a i) = i :=
  Equiv.swap_apply_self _ _ _

variable (A) in
/-- **The swap matrix**: the permutation matrix of the transposition of `a` and `rev a`, as an
invertible matrix (it is its own inverse). -/
def revSwapGL (a : Fin l) : GL (Fin l) A where
  val := (revSwap a).permMatrix A
  inv := (revSwap a).permMatrix A
  val_inv := by
    rw [← permMatrix_mul, show revSwap a * revSwap a = 1 from Equiv.swap_mul_self _ _,
      permMatrix_one]
  inv_val := by
    rw [← permMatrix_mul, show revSwap a * revSwap a = 1 from Equiv.swap_mul_self _ _,
      permMatrix_one]

/-- The swap matrix is its own inverse. -/
@[simp]
theorem revSwapGL_inv (a : Fin l) : (revSwapGL A a)⁻¹ = revSwapGL A a :=
  Units.ext rfl

/-- Conjugating by the swap matrix permutes rows and columns by the transposition. -/
theorem coe_revSwapGL_mul_mul_revSwapGL (a : Fin l) (M : Matrix (Fin l) (Fin l) A) :
    (revSwapGL A a : Matrix (Fin l) (Fin l) A) * M * (revSwapGL A a : Matrix (Fin l) (Fin l) A) =
      M.submatrix (revSwap a) (revSwap a) := by
  change (revSwap a).toPEquiv.toMatrix * M * (revSwap a).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix]
  ext i j
  simp only [submatrix_apply, Function.comp_apply, id]
  congr 1

/-- **The swap matrix preserves `J_l`**: it lies in `O_l^J`. -/
theorem revSwapGL_mem_constantForm_pointsSubgroup (a : Fin l) :
    revSwapGL A a ∈ ConstantForm.pointsSubgroup (formMatrix A l) := by
  rw [ConstantForm.mem_pointsSubgroup_iff]
  have ht : ((revSwapGL A a : GL (Fin l) A) : Matrix (Fin l) (Fin l) A)ᵀ =
      (revSwapGL A a : Matrix (Fin l) (Fin l) A) := by
    change ((revSwap a).permMatrix A)ᵀ = (revSwap a).permMatrix A
    rw [transpose_permMatrix, revSwap, Equiv.swap_inv]
  rw [ht, coe_revSwapGL_mul_mul_revSwapGL]
  ext i j
  simp only [submatrix_apply, formMatrix_apply, rev_revSwap, Equiv.apply_eq_iff_eq]

/-- **The swap matrix has determinant `-1`** when `a ≠ rev a`. -/
theorem det_revSwapGL {a : Fin l} (ha : a ≠ Fin.rev a) :
    (revSwapGL A a : Matrix (Fin l) (Fin l) A).det = -1 := by
  change ((revSwap a).permMatrix A).det = -1
  rw [det_permutation, revSwap, Equiv.Perm.sign_swap ha, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one]

/-- Conjugation by the swap matrix preserves the points of `SO_l^J`. -/
theorem conj_revSwapGL_mem_pointsSubgroup (a : Fin l) {g : GL (Fin l) A}
    (hg : g ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l A) :
    revSwapGL A a * g * (revSwapGL A a)⁻¹ ∈ AntidiagonalSpecialOrthogonal.pointsSubgroup l A := by
  have hO := revSwapGL_mem_constantForm_pointsSubgroup (A := A) a
  rw [AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff] at hg ⊢
  have hJ : g ∈ ConstantForm.pointsSubgroup (formMatrix A l) :=
    (ConstantForm.mem_pointsSubgroup_iff g).mpr hg.2
  refine ⟨?_, (ConstantForm.mem_pointsSubgroup_iff _).mp (mul_mem (mul_mem hO hJ) (inv_mem hO))⟩
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hg.1, mul_one, ← det_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, det_one]

namespace UpperTriangular

/-- **The entry next to the middle vanishes.** If `rev a = a + 1` and `2` is a unit, an upper
triangular point `g` of `SO_l^J` has `g a (rev a) = 0`: the `(a, a)` entry of `g J_l gᵀ = J_l`
is `2 g_{aa} g_{a, rev a} = 0`. -/
theorem apply_rev_eq_zero_of_mem (h2 : IsUnit (2 : A)) {a : Fin l}
    (ha : (Fin.rev a : ℕ) = a + 1) {g : GL (Fin l) A} (hg : g ∈ pointsSubgroup l A) :
    (g : Matrix (Fin l) (Fin l) A) a (Fin.rev a) = 0 := by
  obtain ⟨hSO, hupper⟩ := (mem_pointsSubgroup_iff g).mp hg
  have hJeq := ((AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff g).mp hSO).2
  have hJ : ((g : Matrix (Fin l) (Fin l) A) * formMatrix A l * (g : Matrix (Fin l) (Fin l) A)ᵀ)
      a a = formMatrix A l a a := by
    rw [hJeq]
  have hne : a ≠ Fin.rev a := fun h ↦ by rw [← h] at ha; omega
  rw [formMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Matrix.mul_apply,
    Finset.sum_eq_add a (Fin.rev a) hne (fun c _ hc ↦ ?_) (by simp) (by simp)] at hJ
  · simp only [mul_formMatrix_apply, transpose_apply, Fin.rev_rev] at hJ
    have hunit : IsUnit ((g : Matrix (Fin l) (Fin l) A) a a) := by
      rw [← UpperTriangularGroup.diag_apply_val ⟨g, UpperTriangularGroup.mem_iff.mpr hupper⟩ a]
      exact Units.isUnit _
    have h2g : (2 * (g : Matrix (Fin l) (Fin l) A) a a) *
        (g : Matrix (Fin l) (Fin l) A) a (Fin.rev a) = 0 := by
      rw [← hJ]
      ring
    exact (h2.mul hunit).mul_right_eq_zero.mp h2g
  · simp only [mul_formMatrix_apply, transpose_apply]
    obtain ⟨hca, hcr⟩ := hc
    rcases lt_or_gt_of_ne hca with h | h
    · rw [hupper h, mul_zero]
    · have hlt : Fin.rev c < a := by
        rw [Fin.lt_def, Fin.val_rev]
        have := c.isLt
        rw [Fin.lt_def] at h
        have : (c : ℕ) ≠ Fin.rev a := fun h' ↦ hcr (Fin.ext h')
        rw [Fin.val_rev] at ha this
        omega
      rw [show (g : Matrix (Fin l) (Fin l) A) a c.rev = 0 from hupper hlt, zero_mul]

/-- **The middle swap normalizes the upper triangular subgroup.** If `rev a = a + 1` and `2` is a
unit, conjugation by the swap matrix of `a` and `rev a` preserves the upper triangular points of
`SO_l^J`. -/
theorem conj_revSwapGL_mem_pointsSubgroup (h2 : IsUnit (2 : A)) {a : Fin l}
    (ha : (Fin.rev a : ℕ) = a + 1) {g : GL (Fin l) A} (hg : g ∈ pointsSubgroup l A) :
    revSwapGL A a * g * (revSwapGL A a)⁻¹ ∈ pointsSubgroup l A := by
  obtain ⟨hSO, hupper⟩ := (mem_pointsSubgroup_iff g).mp hg
  have hzero := apply_rev_eq_zero_of_mem h2 ha hg
  rw [mem_pointsSubgroup_iff]
  refine ⟨AntidiagonalSpecialOrthogonal.conj_revSwapGL_mem_pointsSubgroup a hSO, ?_⟩
  rw [revSwapGL_inv, Units.val_mul, Units.val_mul, coe_revSwapGL_mul_mul_revSwapGL]
  intro i j hij
  rw [submatrix_apply]
  have hij' : j < i := hij
  by_cases hlt : revSwap a j < revSwap a i
  · exact hupper hlt
  · -- Only the pair `(i, j) = (rev a, a)` is reordered by the transposition.
    have hi : i = Fin.rev a ∧ j = a := by
      have hσ (x : Fin l) : ((revSwap a x : Fin l) : ℕ) =
          if x = a then (Fin.rev a : ℕ) else if x = Fin.rev a then (a : ℕ) else x := by
        simp only [revSwap, Equiv.swap_apply_def]
        split_ifs <;> rfl
      rw [not_lt, Fin.le_def, hσ, hσ] at hlt
      rw [Fin.lt_def] at hij'
      simp only [Fin.ext_iff] at hlt ⊢
      split_ifs at hlt <;> omega
    obtain ⟨rfl, rfl⟩ := hi
    simp only [revSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hzero

end UpperTriangular

end TauCeti.AntidiagonalSpecialOrthogonal
