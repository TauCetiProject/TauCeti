/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Submodule
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Weighted forward shifts

The forward shift with wrap entry `v` has `s`-th power equal to the scalar matrix of `v`,
including over a noncommutative semiring. For positive `s` over a nontrivial commutative ring,
the forward shift itself represents multiplication by the root of `X ^ s - C v` in its
power basis. For the weights of the coordinates in `ℤ/s`, the forward shift has weight `1`.

If `T ^ s` multiplies a vector `u` by `v`, the matrix `T` acts as the forward shift on the first `s`
vectors of the orbit of `u` (`Matrix.mul_of_pow_mulVec_eq_mul_weightedShift`), and dually for linear
forms (`Matrix.of_vecMul_pow_mul_eq_weightedShift_mul`).
-/

public section

open Polynomial

namespace Matrix

/-- For positive size `s`, the forward shift has ones on the first subdiagonal, `v` at
the top right, and all remaining entries zero. For size zero, it is the empty matrix. -/
def weightedShift {A : Type*} [Zero A] [One A] (s : ℕ) (v : A) :
    Matrix (Fin s) (Fin s) A :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else
    if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = s then v else 0

/-- The entries of the weighted forward shift. -/
@[simp]
theorem weightedShift_apply {A : Type*} [Zero A] [One A] (s : ℕ) (v : A)
    (i j : Fin s) :
    weightedShift s v i j = if (i : ℕ) = j + 1 then 1 else
      if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = s then v else 0 := by rfl

/-- For positive size over a nontrivial commutative ring, the weighted shift itself
represents multiplication by the root of `X ^ s - C v` in its power basis. -/
theorem weightedShift_eq_toMatrix {R : Type*} [CommRing R] [Nontrivial R]
    (s : ℕ) [NeZero s] (v : R) :
    weightedShift s v = LinearMap.toMatrixAlgEquiv (AdjoinRoot.basisXPowSubC s v)
      (LinearMap.mulLeft R (AdjoinRoot.root (X ^ s - C v : R[X]))) := by
  symm
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply,
    AdjoinRoot.basisXPowSubC_apply, LinearMap.mulLeft_apply, ← pow_succ']
  have hj : (j : ℕ) + 1 ≤ s := j.isLt
  rcases hj.lt_or_eq with h | h
  · rw [AdjoinRoot.basisXPowSubC_repr_root_pow _ _ ⟨j + 1, h⟩, Finsupp.single_apply]
    by_cases hi : (i : ℕ) = j + 1
    · have h1 : i = (⟨j + 1, h⟩ : Fin s) := Fin.ext hi
      simp only [weightedShift, Matrix.of_apply, ite_eq_left hi, ite_eq_left h1]
    · have h1 : i ≠ (⟨j + 1, h⟩ : Fin s) := fun h' => hi (congrArg Fin.val h')
      simp [weightedShift, h1, hi, h.ne]
  · rw [h, AdjoinRoot.basisXPowSubC_repr_root_pow_self, Finsupp.single_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · simp [weightedShift, h, (NeZero.ne s).symm]
    · simp [weightedShift, h, hi, i.isLt.ne]

/-- If the coordinate `i` has weight `j + i` in `ℤ/s`, the weighted shift has weight `1`. -/
theorem weightedShift_mem_weightSubmodule {A : Type*} [Semiring A] {s : ℕ} (v : A) (j : ZMod s) :
    weightedShift s v ∈ weightSubmodule A (fun i : Fin s ↦ j + (i : ℕ)) 1 := by
  refine mem_weightSubmodule.2 fun a b h ↦ ?_
  rw [weightedShift_apply, ite_eq_right fun h' ↦ h ?_, ite_eq_right fun h' ↦ h ?_]
  · have : ((b + 1 : ℕ) : ZMod s) = 0 := by rw [h'.2, ZMod.natCast_self]
    rw [h'.1, Nat.cast_zero, add_sub_add_left_eq_sub, sub_eq_iff_eq_add', ← Nat.cast_add_one, this]
  · rw [h', Nat.cast_add_one, add_sub_add_left_eq_sub, add_sub_cancel_left]

/-- The weighted shift advances a supported column before wrapping. -/
theorem weightedShift_mul_single {A : Type*} [Semiring A] (s : ℕ)
    (v : A) (i j : Fin s) (h : (i : ℕ) + 1 < s) :
    weightedShift s v * Matrix.single i j 1 = Matrix.single ⟨i + 1, h⟩ j 1 := by
  ext k l
  by_cases hl : l = j
  · subst l
    simp only [Matrix.mul_single_apply_same, mul_one, weightedShift, Matrix.of_apply]
    by_cases hk : (k : ℕ) = i + 1
    · have hk' : k = ⟨i + 1, h⟩ := Fin.ext hk
      simp [hk']
    · have hk' : k ≠ ⟨i + 1, h⟩ := fun hh => hk (congrArg Fin.val hh)
      simp [Matrix.single, hk, h.ne, Ne.symm hk']
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]
    simp [Matrix.single, Ne.symm hl]

/-- Right multiplication by the weighted shift moves support from column `j + 1` to column `j`. -/
theorem single_mul_weightedShift {A : Type*} [Semiring A] (s : ℕ)
    (v : A) (i j : Fin s) (h : (j : ℕ) + 1 < s) :
    Matrix.single i ⟨j + 1, h⟩ 1 * weightedShift s v = Matrix.single i j 1 := by
  ext k l
  by_cases hk : k = i
  · subst k
    simp only [Matrix.single_mul_apply_same, one_mul, weightedShift, Matrix.of_apply]
    by_cases hl : (l : ℕ) = j
    · have hl' : l = j := Fin.ext hl
      simp [hl']
    · have hl' : l ≠ j := fun hh => hl (congrArg Fin.val hh)
      simp [Matrix.single, Ne.symm hl, Ne.symm hl']
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
    simp [Matrix.single, Ne.symm hk]

/-- If `T ^ s` multiplies the vector `u` by `v`, then `T` acts on the vectors
`u, T u, …, T ^ (s - 1) u` as the weighted shift. -/
theorem mul_of_pow_mulVec_eq_mul_weightedShift {A J : Type*} [Semiring A] [Fintype J]
    [DecidableEq J] {s : ℕ} {v : A} {T : Matrix J J A} {u : J → A}
    (hu : T ^ s *ᵥ u = MulOpposite.op v • u) :
    (T * of fun z (i : Fin s) ↦ (T ^ (i : ℕ) *ᵥ u) z) =
      (of fun z (i : Fin s) ↦ (T ^ (i : ℕ) *ᵥ u) z) * weightedShift s v := by
  ext z i
  have : NeZero s := ⟨i.pos.ne'⟩
  have h1 : (T * of fun z (i : Fin s) ↦ (T ^ (i : ℕ) *ᵥ u) z) z i =
      (T ^ (i + 1 : ℕ) *ᵥ u) z := by
    rw [pow_succ', ← mulVec_mulVec]
    simp only [Matrix.mul_apply, of_apply, mulVec, dotProduct]
  simp only [h1, Matrix.mul_apply (M := of _) (N := weightedShift s v), of_apply,
    weightedShift_apply]
  rcases Nat.lt_or_eq_of_le (show (i : ℕ) + 1 ≤ s from i.isLt) with hs | hs
  · rw [Finset.sum_eq_single ⟨i + 1, hs⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp
    · simp [show (t : ℕ) ≠ i + 1 from fun h ↦ ht (Fin.ext h), hs.ne]
  · rw [Finset.sum_eq_single 0 (fun t _ ht ↦ ?_) (by simp)]
    · simp [hs, hu, (NeZero.ne s).symm]
    · simp [show (t : ℕ) ≠ i + 1 by lia, ht]

/-- If `T ^ s` multiplies the linear form `φ` by `v`, then `T` acts on the linear forms
`φ T ^ (s - 1), …, φ T, φ` as the weighted shift. -/
theorem of_vecMul_pow_mul_eq_weightedShift_mul {A J : Type*} [Semiring A] [Fintype J]
    [DecidableEq J] {s : ℕ} {v : A} {T : Matrix J J A} {φ : J → A}
    (hφ : φ ᵥ* T ^ s = v • φ) :
    (of fun (i : Fin s) z ↦ (φ ᵥ* T ^ (s - 1 - i : ℕ)) z) * T =
      weightedShift s v * of fun (i : Fin s) z ↦ (φ ᵥ* T ^ (s - 1 - i : ℕ)) z := by
  ext i z
  have : NeZero s := ⟨i.pos.ne'⟩
  have h1 : ((of fun (i : Fin s) z ↦ (φ ᵥ* T ^ (s - 1 - i : ℕ)) z) * T) i z =
      (φ ᵥ* T ^ (s - i : ℕ)) z := by
    rw [show s - (i : ℕ) = s - 1 - i + 1 by lia, pow_succ, ← vecMul_vecMul]
    simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct]
  simp only [h1, Matrix.mul_apply (M := weightedShift s v), of_apply, weightedShift_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · rw [Finset.sum_eq_single ⟨s - 1, by lia⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp [hi, hφ, Nat.sub_add_cancel (NeZero.one_le : 1 ≤ s), (NeZero.ne s).symm]
    · have : (t : ℕ) + 1 ≠ s := fun h ↦ ht (Fin.ext (by simp; lia))
      simp [hi, this]
  · rw [Finset.sum_eq_single ⟨i - 1, by lia⟩ (fun t _ ht ↦ ?_) (by simp)]
    · simp [Nat.sub_add_cancel hi, show s - 1 - (i - 1 : ℕ) = s - i by lia]
    · simp [show (i : ℕ) ≠ t + 1 from fun h ↦ ht (Fin.ext (by simp [h])), hi.ne']

/-- Powers before the wrap send the zeroth diagonal unit to the corresponding column unit. -/
theorem weightedShift_pow_mul_single_zero {A : Type*} [Semiring A] (s : ℕ) [NeZero s]
    (v : A) (i : ℕ) (hi : i < s) :
    weightedShift s v ^ i * Matrix.single 0 0 1 = Matrix.single ⟨i, hi⟩ 0 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih (by omega)]
    exact weightedShift_mul_single s v ⟨i, by omega⟩ 0 hi

/-- After one full turn, the forward shift is the scalar matrix of its wrap entry.
The entry semiring need not be commutative. -/
theorem weightedShift_pow_card {A : Type*} [Semiring A] (s : ℕ) (v : A) :
    weightedShift s v ^ s = Matrix.scalar (Fin s) v := by
  cases s with
  | zero =>
    ext i j
    exact Fin.elim0 i
  | succ n =>
    have hzero : weightedShift (n + 1) v ^ (n + 1) * Matrix.single 0 0 1 =
        Matrix.single 0 0 v := by
      rw [pow_succ', mul_assoc,
        weightedShift_pow_mul_single_zero (n + 1) v n (by omega)]
      ext i j
      by_cases hj : j = 0
      · subst j
        simp only [Matrix.mul_single_apply_same, mul_one, weightedShift_apply]
        by_cases hi : i = 0
        · subst i
          simp
        · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          simp [i.isLt.ne, hi', Ne.symm hi]
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
        simp [Matrix.single, Ne.symm hj]
    ext i j
    have hcol := weightedShift_pow_mul_single_zero (n + 1) v j j.isLt
    have h := calc
      weightedShift (n + 1) v ^ (n + 1) * Matrix.single j 0 1 =
          weightedShift (n + 1) v ^ (n + 1) *
            (weightedShift (n + 1) v ^ (j : ℕ) * Matrix.single 0 0 1) := by rw [hcol]
      _ = weightedShift (n + 1) v ^ (j : ℕ) *
          (weightedShift (n + 1) v ^ (n + 1) * Matrix.single 0 0 1) := by
        rw [← mul_assoc, pow_mul_comm, mul_assoc]
      _ = weightedShift (n + 1) v ^ (j : ℕ) *
          (Matrix.single 0 0 1 * Matrix.single 0 0 v) := by
        rw [hzero, Matrix.single_mul_single_same, one_mul]
      _ = Matrix.single j 0 v := by
        rw [← mul_assoc, hcol, Matrix.single_mul_single_same, one_mul]
    have hij := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) A => M i 0) h
    simp only [Matrix.mul_single_apply_same, mul_one] at hij
    simpa [Matrix.single_apply, Matrix.scalar, Matrix.diagonal, eq_comm] using hij

/-- A supported row multiplied by its index power of the shift returns to column zero. -/
theorem single_mul_weightedShift_pow {A : Type*} [Semiring A] (s : ℕ) [NeZero s]
    (v : A) (k : Fin s) (i : ℕ) (hi : i < s) :
    Matrix.single k ⟨i, hi⟩ 1 * weightedShift s v ^ i = Matrix.single k 0 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, single_mul_weightedShift s v k ⟨i, by omega⟩ hi]
    exact ih (by omega)

/-- Powers of an invertible weighted shift give the matrix units from the zeroth diagonal unit. -/
theorem weightedShift_pow_single_zero_mul_inv_pow {A : Type*} [Semiring A] (s : ℕ) [NeZero s]
    (v : A) (u : (Matrix (Fin s) (Fin s) A)ˣ) (hu : (u : _) = weightedShift s v)
    (i j : Fin s) :
    weightedShift s v ^ (i : ℕ) * Matrix.single 0 0 1 *
      (↑(u⁻¹ ^ (j : ℕ)) : Matrix (Fin s) (Fin s) A) = Matrix.single i j 1 := by
  apply (u ^ (j : ℕ)).isUnit.mul_right_cancel
  rw [mul_assoc, ← Units.val_mul, inv_pow, inv_mul_cancel,
    Units.val_one, mul_one]
  rw [Units.val_pow_eq_pow_val, hu, single_mul_weightedShift_pow s v i j j.isLt,
    weightedShift_pow_mul_single_zero s v i i.isLt]

end Matrix
