/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.SignedJacobi
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Border
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Covector
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Vector
import Mathlib.Data.Fin.Parity
import Mathlib.Tactic.NoncommRing

/-!
# Bordered quantum Jacobi identity

Contracting the signed Jacobi identity with a vector and a covector operator gives the
quantum determinant formula for the two-by-two matrix of bordered Capelli operators.
Unlike in a commutative determinant identity, moving the operators past the cofactors
changes the spectral parameters. The correction from moving the covector past a cofactor
is precisely the correction from moving the vector past the full determinant.

This is L. Alpöge's bordered identity (`Formalism.FourierDecayAlt.Qr.AlgDet` in
`Formalism/HermitianCurvature/StatementQr.lean` of the formalization announced in
<https://alpo.ge/remark.pdf>). We use `Matrix.quantumComatrix_jacobi` for its unbordered form.
-/

public section

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped BigOperators

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {n : ℕ}

/-- The signed double cofactor with first deleted column `d` and first deleted row `s`.
The second deleted column and row are `j` and `i`, in the original coordinates. The
cofactor is zero for repeated deletions. -/
noncomputable def quantumDoubleCofactor (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s j i : Fin (n + 2)) : A :=
  s.insertNth (α := fun _ ↦ A) 0 (fun i' ↦ d.insertNth (α := fun _ ↦ A) 0
    (fun j' ↦ (-1 : ℤ) ^ ((s.val + i'.val) + (d.val + j'.val)) •
      E.quantumMinor u (i'.removeNth (s.removeNth id)) (j'.removeNth (d.removeNth id))) j) i

/-- The signed double cofactor vanishes if the two deleted rows agree. -/
@[simp] theorem quantumDoubleCofactor_same_row (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s j : Fin (n + 2)) : E.quantumDoubleCofactor u d s j s = 0 := by
  simp [quantumDoubleCofactor]

/-- The signed double cofactor vanishes if the two deleted columns agree. -/
@[simp] theorem quantumDoubleCofactor_same_col (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s i : Fin (n + 2)) : E.quantumDoubleCofactor u d s d i = 0 := by
  rcases Fin.eq_self_or_eq_succAbove s i with rfl | ⟨i, rfl⟩ <;> simp [quantumDoubleCofactor]

/-- In the coordinates after the first deletion, the double cofactor is the signed minor
obtained by deleting row `i` and column `j` of the remaining submatrix. -/
@[simp] theorem quantumDoubleCofactor_succAbove (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s : Fin (n + 2)) (j i : Fin (n + 1)) :
    E.quantumDoubleCofactor u d s (d.succAbove j) (s.succAbove i) =
      (-1 : ℤ) ^ ((s.val + i.val) + (d.val + j.val)) •
        E.quantumMinor u (i.removeNth (s.removeNth id)) (j.removeNth (d.removeNth id)) := by
  simp [quantumDoubleCofactor]

/-- Exchanging the deleted columns of a signed double cofactor negates it. -/
theorem quantumDoubleCofactor_swap_cols (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s j i : Fin (n + 2)) :
    E.quantumDoubleCofactor u j s d i = -E.quantumDoubleCofactor u d s j i := by
  rcases Fin.eq_self_or_eq_succAbove s i with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_self_or_eq_succAbove d j with rfl | ⟨j, rfl⟩
  · simp
  have h := E.quantumDoubleCofactor_succAbove u (d.succAbove j) s (j.predAbove d) i
  rw [Fin.succAbove_succAbove_predAbove, ← Fin.removeNth_removeNth_eq_swap id j d] at h
  rw [h, quantumDoubleCofactor_succAbove, ← neg_smul]
  congr 1
  -- A transposition of the two deletions reverses the orientation of the cofactor.
  have hp := Fin.neg_one_pow_succAbove_add_predAbove (R := ℤ) d j
  rw [pow_add (-1 : ℤ) (s.val + i.val), pow_add (-1 : ℤ) (s.val + i.val), hp, mul_neg]

/-- Exchanging the deleted rows of a signed double cofactor negates it. -/
theorem quantumDoubleCofactor_swap_rows (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (u : K) (d s j i : Fin (n + 2)) :
    E.quantumDoubleCofactor u d i j s = -E.quantumDoubleCofactor u d s j i := by
  rcases Fin.eq_self_or_eq_succAbove d j with rfl | ⟨j, rfl⟩
  · simp
  rcases Fin.eq_self_or_eq_succAbove s i with rfl | ⟨i, rfl⟩
  · simp
  have h := E.quantumDoubleCofactor_succAbove u d (s.succAbove i) j (i.predAbove s)
  rw [Fin.succAbove_succAbove_predAbove, ← Fin.removeNth_removeNth_eq_swap id i s] at h
  rw [h, quantumDoubleCofactor_succAbove, ← neg_smul]
  congr 1
  have hp := Fin.neg_one_pow_succAbove_add_predAbove (R := ℤ) s i
  rw [pow_add (-1 : ℤ) ((s.succAbove i).val + (i.predAbove s).val),
    pow_add (-1 : ℤ) (s.val + i.val), hp, neg_mul]

/-- The signed quantum Jacobi identity in the original coordinates, including coincident
rows or columns. -/
theorem quantumComatrix_jacobi_doubleCofactor [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (d s j i : Fin (n + 2)) :
    E.quantumComatrix (u + 1) j i * E.quantumComatrix u d s -
      E.quantumComatrix (u + 1) j s * E.quantumComatrix u d i =
      E.quantumMinor (u + 1) id id * E.quantumDoubleCofactor u d s j i := by
  rcases Fin.eq_self_or_eq_succAbove s i with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_self_or_eq_succAbove j d with rfl | ⟨k, rfl⟩
  · rw [← neg_sub, E.quantumComatrix_jacobi_same_row hE]
    simp
  calc
    _ = -(E.quantumMinor (u + 1) id id * E.quantumDoubleCofactor u j s (j.succAbove k)
        (s.succAbove i)) := by
      rw [← neg_sub, E.quantumComatrix_jacobi hE, quantumDoubleCofactor_succAbove, mul_smul_comm]
      congr 3
      omega
    _ = _ := by rw [quantumDoubleCofactor_swap_cols, mul_neg, neg_neg]

/-- Move a covector from the left to the right of the signed double cofactors with fixed
first deletions and second deleted column, by raising the spectral parameter by one. -/
theorem sum_covector_mul_quantumDoubleCofactor_eq
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (u : K) (d s j : Fin (n + 2))
    (η : Fin (n + 2) → A) (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0) :
    (∑ i, η i * E.quantumDoubleCofactor (u - 1) d s j i) =
      ∑ i, E.quantumDoubleCofactor u d s j i * η i := by
  rcases Fin.eq_self_or_eq_succAbove d j with rfl | ⟨j, rfl⟩
  · simp
  rw [Fin.sum_univ_succAbove _ s, Fin.sum_univ_succAbove (fun i ↦ _ * η i) s]
  have h := E.sum_covector_mul_quantumMinor_eq u (s.removeNth id) (j.removeNth (d.removeNth id))
    η (fun r k t _ ↦ hη _ _ _)
  -- The sign of the double cofactor is the sign of the row deletion `i` times a constant.
  have hsign (i : Fin (n + 1)) : (-1 : ℤ) ^ ((s.val + i.val) + (d.val + j.val)) =
      (-1 : ℤ) ^ (s.val + d.val + j.val) * (-1 : ℤ) ^ i.val := by
    rw [← pow_add]
    congr 1
    omega
  simp only [quantumDoubleCofactor_same_row, mul_zero, zero_mul, zero_add,
    quantumDoubleCofactor_succAbove, hsign, mul_smul, mul_smul_comm, smul_mul_assoc,
    ← Finset.smul_sum]
  simp only [Fin.removeNth_apply, id_eq] at h
  rw [h]

/-- The commutator of a quantum cofactor with a covector component is the contraction of the
covector with the signed double cofactors, the covector on the right. -/
theorem quantumComatrix_lie_covector (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) (d s i : Fin (n + 2)) (η : Fin (n + 2) → A)
    (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0) :
    ⁅E.quantumComatrix u d s, η i⁆ = ∑ k, E.quantumDoubleCofactor u d s i k * η k := by
  rcases Fin.eq_self_or_eq_succAbove d i with rfl | ⟨i, rfl⟩
  · have h := E.quantumMinor_lie_covector_of_notMem_range u (s.removeNth id) (i.removeNth id)
        η (c := i) (by simp [Set.mem_range, Fin.removeNth]) (fun a b ↦ hη _ _ _)
    rw [quantumComatrix_apply, zsmul_lie, h]
    simp
  rw [quantumComatrix_apply, zsmul_lie, Fin.sum_univ_succAbove _ s]
  have h := E.quantumMinor_lie_covector hE u (s.removeNth id) (d.removeNth id) η i
    (fun k hk ↦ d.succAbove_right_injective hk) (fun a b ↦ hη _ _ _)
  simp only [Fin.removeNth_apply, id_eq] at h
  -- The sign of the double cofactor is the sign of the cofactor times that of the expansion.
  have hsign (k : Fin (n + 1)) : (-1 : ℤ) ^ ((s.val + k.val) + (d.val + i.val)) =
      (-1 : ℤ) ^ (d.val + s.val) * (-1 : ℤ) ^ (i.val + k.val) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h, Finset.smul_sum]
  simp only [quantumDoubleCofactor_same_row, zero_mul, zero_add, quantumDoubleCofactor_succAbove,
    hsign, smul_mul_assoc, smul_smul]

-- The correction to the alternating product is the bracket of the unshifted cofactor with `η`.
private theorem quantumComatrix_mul_covector_mul [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (d s j i : Fin (n + 2)) (η : Fin (n + 2) → A)
    (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0) :
    E.quantumComatrix (u + 1) j i * (η i * E.quantumComatrix u d s) =
      (E.quantumComatrix (u + 1) j s * E.quantumComatrix u d i) * η i +
        E.quantumMinor (u + 1) id id * E.quantumDoubleCofactor u d s j i * η i -
        E.quantumComatrix (u + 1) j i * (∑ k, E.quantumDoubleCofactor u d s i k * η k) := by
  have hj := E.quantumComatrix_jacobi_doubleCofactor hE u d s j i
  have hc := E.quantumComatrix_lie_covector hE u d s i η hη
  rw [Ring.lie_def] at hc
  rw [← hc, ← hj]
  noncomm_ring

/-- Bordered Jacobi with the scalar borders supported at column `d` and row `s`.
The remaining borders are a vector operator `y` and covector operator `η`. Only the
mixed commutators `Commute (η i) (y j)` are needed, not pairwise commutativity within
`y` or within `η`. -/
theorem quantumComatrix_bordered_jacobi_single [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (d s : Fin (n + 2)) (y η : Fin (n + 2) → A)
    (hy : ∀ a b c, ⁅E a b, y c⁆ = if a = c then -y b else 0)
    (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0)
    (hηy : ∀ i j, Commute (η i) (y j)) :
    E.quantumMinor (u + 1) id id * (∑ j, ∑ i, η i * y j * E.quantumDoubleCofactor (u - 1) d s j i) +
      (∑ j, y j * E.quantumComatrix (u + 1) j s) * (∑ i, η i * E.quantumComatrix (u - 1) d i) =
      (∑ j, ∑ i, η i * y j * E.quantumComatrix u j i) * E.quantumComatrix u d s := by
  let B := E.quantumComatrix u
  let P := E.quantumComatrix (u + 1)
  let D := E.quantumMinor (u + 1) id id
  let S := E.quantumDoubleCofactor u d s
  -- Move the covector past the cofactors, once in each singly bordered contraction.
  have hleft := E.sum_covector_mul_quantumComatrix_eq u d η hη
  have hright : ∀ j, ∑ i, η i * y j * B j i = y j * ∑ i, P j i * η i := by
    intro j
    simp_rw [(hηy _ j).eq, mul_assoc, ← Finset.mul_sum]
    simpa [B, P, add_sub_cancel_right] using congrArg (y j * ·)
      (E.sum_covector_mul_quantumComatrix_eq (u + 1) j η hη)
  let C (j) := ∑ i, S j i * η i
  -- Compare the two cofactor products before moving the vector through the determinant.
  have hprod (j i : Fin (n + 2)) :
      P j i * (η i * B d s) = (P j s * B d i) * η i + D * S j i * η i - P j i * C i :=
    E.quantumComatrix_mul_covector_mul hE u d s j i η hη
  have hsum (j : Fin (n + 2)) :
      (∑ i, η i * y j * B j i) * B d s =
        y j * (P j s * (∑ i, B d i * η i) + D * C j - ∑ i, P j i * C i) := by
    rw [hright, mul_assoc, Finset.sum_mul]
    simp_rw [mul_assoc (P j _) (η _) (B d s), hprod, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [C, mul_assoc, Finset.mul_sum]
  have hmove (j : Fin (n + 2)) :
      y j * D - ∑ k, y k * P k j = D * y j := by
    simpa only [P, D, quantumComatrix_apply, mul_smul_comm, add_comm] using
      (E.quantumMinor_id_mul_vector y (u + 1) j hy).symm
  -- Shifting the double cofactor puts the covector back on its left.
  have hswap (j : Fin (n + 2)) :
      (∑ i, η i * y j * E.quantumDoubleCofactor (u - 1) d s j i) = y j * C j := by
    simp_rw [(hηy _ j).eq, mul_assoc, ← Finset.mul_sum]
    rw [E.sum_covector_mul_quantumDoubleCofactor_eq u d s j η hη]
  have hcollect : (∑ j, y j * (∑ i, P j i * C i)) = ∑ i, (∑ j, y j * P j i) * C i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hdet : (∑ j, (D * y j) * C j) =
      (∑ j, y j * (D * C j)) - ∑ j, y j * (∑ i, P j i * C i) := by
    rw [hcollect, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← sub_mul, hmove]
  rw [hleft]
  calc
    _ = (∑ j, (D * y j) * C j) + ∑ j, y j * (P j s * (∑ i, B d i * η i)) := by
      simp_rw [hswap]
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc, D, B, P]
    _ = (∑ j, ∑ i, η i * y j * B j i) * B d s := by
      rw [hdet, Finset.sum_mul]
      simp only [hsum, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      abel

/-- The bordered quantum Jacobi identity. The scalar borders are `x` and `ξ`, and the
operator borders are `y` and `η`. The doubly bordered term is the signed double cofactor
contracted against all four borders, summing over ordered pairs of deleted indices.
The only mutual commutations required of the operator components are between `y` and `η`. -/
theorem quantumComatrix_bordered_jacobi [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (x ξ : Fin (n + 2) → K) (y η : Fin (n + 2) → A)
    (hy : ∀ a b c, ⁅E a b, y c⁆ = if a = c then -y b else 0)
    (hη : ∀ a b c, ⁅E a b, η c⁆ = if b = c then η a else 0)
    (hηy : ∀ i j, Commute (η i) (y j)) :
    E.quantumMinor (u + 1) id id *
        (∑ d, ∑ s, (x d * ξ s) •
          (∑ j, ∑ i, η i * y j * E.quantumDoubleCofactor (u - 1) d s j i)) +
      (∑ s, ξ s • (∑ j, y j * E.quantumComatrix (u + 1) j s)) *
        (∑ d, x d • (∑ i, η i * E.quantumComatrix (u - 1) d i)) =
      (∑ j, ∑ i, η i * y j * E.quantumComatrix u j i) *
        (∑ d, ∑ s, (x d * ξ s) • E.quantumComatrix u d s) := by
  let Y (s : Fin (n + 2)) := ∑ j, y j * E.quantumComatrix (u + 1) j s
  let X (d : Fin (n + 2)) := ∑ i, η i * E.quantumComatrix (u - 1) d i
  have hcross : (∑ s, ξ s • Y s) * (∑ d, x d • X d) =
      ∑ d, ∑ s, (x d * ξ s) • (Y s * X d) := by
    rw [Finset.mul_sum]
    simp only [mul_smul_comm, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
  rw [hcross]
  simp only [Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  exact congrArg ((x d * ξ s) • ·) (E.quantumComatrix_bordered_jacobi_single hE u d s y η hy hη hηy)

end Matrix
