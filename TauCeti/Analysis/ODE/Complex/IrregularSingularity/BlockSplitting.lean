/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.SylvesterMap
import TauCeti.RingTheory.Derivation.Matrix
import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# Formal block splitting at an irregular singularity

For the system `X^(r+1) Y' = A Y`, a normalized power-series gauge is constructed by solving
one Sylvester equation on each off-diagonal block at each positive degree. When the leading
blocks have pairwise coprime characteristic polynomials and `r > 0`, these equations are
uniquely solvable over any commutative coefficient ring. The diagonal blocks of the transformed
system are determined by the same recursion.

## Main results

* `TauCeti.IsFormalGauge`: the equation for a gauge from the system with matrix `B` to that
  with matrix `A`.
* `TauCeti.existsUnique_formalBlockSplitting`: existence and uniqueness of the normalized
  block splitting.

## References

* W. Wasow, *Linear Turning Point Theory*, §2.3, formal block diagonalization.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II*, (3.8), the homological
  equation at an irregular singularity.
-/

public section

open Finset Matrix PowerSeries
open scoped PowerSeries

namespace TauCeti

variable {R ι κ : Type*}

/-- The formal gauge equation from the system with matrix `B` to that with matrix `A`:
`X^(r+1) T' = A * T - T * B`, with derivative taken entrywise. -/
def IsFormalGauge [CommRing R] [Fintype ι] (r : ℕ) (A B T : Matrix ι ι R⟦X⟧) : Prop :=
  (X ^ (r + 1) : R⟦X⟧) • T.map d⁄dX = A * T - T * B

/-- A formal gauge satisfies the weighted entrywise derivative equation. -/
theorem isFormalGauge_iff [CommRing R] [Fintype ι] {r : ℕ} {A B T : Matrix ι ι R⟦X⟧} :
    IsFormalGauge r A B T ↔ (X ^ (r + 1) : R⟦X⟧) • T.map d⁄dX = A * T - T * B :=
  (Iff.rfl)

/-- The identity is a gauge exactly when the two system matrices coincide. -/
@[simp]
theorem isFormalGauge_one_iff [CommRing R] [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A B : Matrix ι ι R⟦X⟧} : IsFormalGauge r A B 1 ↔ A = B := by
  rw [isFormalGauge_iff, Derivation.map_matrix_one, smul_zero, Matrix.mul_one, Matrix.one_mul,
    eq_comm (a := (0 : Matrix ι ι R⟦X⟧)), sub_eq_zero]

/-- Gauges compose in the order of matrix multiplication. -/
theorem IsFormalGauge.mul [CommRing R] [Fintype ι] {r : ℕ} {A B C T U : Matrix ι ι R⟦X⟧}
    (hT : IsFormalGauge r A B T) (hU : IsFormalGauge r B C U) :
    IsFormalGauge r A C (T * U) := by
  rw [isFormalGauge_iff, Derivation.map_matrix_mul, smul_add, ← Matrix.smul_mul,
    ← Matrix.mul_smul, isFormalGauge_iff.mp hT, isFormalGauge_iff.mp hU]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- A gauge whose constant term is the identity preserves the leading coefficient matrix. -/
theorem IsFormalGauge.constantCoeff_eq [CommRing R] [Fintype ι] [DecidableEq ι]
    {r : ℕ} {A B T : Matrix ι ι R⟦X⟧} (h : IsFormalGauge r A B T)
    (hT : T.map constantCoeff = 1) : B.map constantCoeff = A.map constantCoeff := by
  have h₀ := congrArg (fun M : Matrix ι ι R⟦X⟧ ↦ M.map constantCoeff) (isFormalGauge_iff.mp h)
  have hzero : ((X ^ (r + 1) : R⟦X⟧) • T.map d⁄dX).map constantCoeff = 0 := by
    ext i j
    simp [pow_succ]
  rw [hzero, Matrix.map_sub _ (map_sub _)] at h₀
  simp only [Matrix.map_mul, hT, Matrix.mul_one, Matrix.one_mul] at h₀
  exact (sub_eq_zero.mp h₀.symm).symm

end TauCeti

namespace Matrix

/-- The constant coefficient matrix restricted to the indices in one block. -/
def constantCoeffBlock [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ) :
    Matrix {i // p i = a} {i // p i = a} R :=
  (A.map constantCoeff).toBlock (fun i ↦ p i = a) (fun j ↦ p j = a)

/-- The entries of a constant coefficient block are the corresponding constant coefficients. -/
@[simp]
theorem constantCoeffBlock_apply [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ)
    (i j : {i // p i = a}) :
    A.constantCoeffBlock p a i j = constantCoeff (A i j) :=
  (rfl)

/-- Extract a leading block by taking the diagonal block of the constant coefficient matrix. -/
theorem constantCoeffBlock_def [Semiring R] (A : Matrix ι ι R⟦X⟧) (p : ι → κ) (a : κ) :
    A.constantCoeffBlock p a = (A.map constantCoeff).toBlock (fun i ↦ p i = a) (fun j ↦ p j = a) :=
  (rfl)

end Matrix

namespace TauCeti

variable [CommRing R] [Fintype ι] [DecidableEq κ]

/-- Restrict the homological equation to the rows of block `a` and columns of block `b`. -/
private theorem homological_toBlock (p : ι → κ) {D : Matrix ι ι R}
    (hD : ∀ i j, p i ≠ p j → D i j = 0) (T B : Matrix ι ι R) (a b : κ) :
    (D * T - T * D - B).toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) =
      (D.toBlock (fun i ↦ p i = a) (fun j ↦ p j = a)) *
        T.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) -
      T.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) *
        (D.toBlock (fun i ↦ p i = b) (fun j ↦ p j = b)) -
      B.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) := by
  have hl := submatrix_val_mul_of_forall D T (Subtype.val : {j // p j = b} → ι)
    (r := fun i ↦ p i = a) (s := fun j ↦ p j = a) fun i j hi hj ↦
      hD i j (fun h ↦ hj (h.symm.trans hi))
  have hr := submatrix_mul_of_injective_right T D (Subtype.val : {i // p i = a} → ι)
    (Subtype.val : {j // p j = b} → ι) (Subtype.val : {j // p j = b} → ι)
    Subtype.val_injective fun i j hij ↦
      ⟨⟨i, by_contra fun hi ↦ hij (hD i j (fun h ↦ hi (h.trans j.property)))⟩, rfl⟩
  simp only [toBlock_def, submatrix_sub, Pi.sub_apply]
  rw [hl, hr]

private theorem homological_eq_iff (p : ι → κ) {D : Matrix ι ι R}
    (hD : ∀ i j, p i ≠ p j → D i j = 0) (T B C : Matrix ι ι R) :
    D * T - T * D - B = C ↔ ∀ a b,
      D.toBlock (fun i ↦ p i = a) (fun j ↦ p j = a) *
        T.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) -
      T.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) *
        D.toBlock (fun i ↦ p i = b) (fun j ↦ p j = b) -
      B.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) =
      C.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · rw [← homological_toBlock p hD, h]
  · have hblock := (homological_toBlock p hD T B (p i) (p j)).trans (h (p i) (p j))
    exact congrFun (congrFun hblock ⟨i, rfl⟩) ⟨j, rfl⟩

variable [DecidableEq ι]

/-- Solve one coefficient equation. The off-diagonal blocks of `T` solve Sylvester equations
and the diagonal blocks of `B` are the negatives of those of the right-hand side. -/
private theorem existsUnique_homological (p : ι → κ) {D : Matrix ι ι R}
    (hD : ∀ i j, p i ≠ p j → D i j = 0)
    (hspec : ∀ a b, a ≠ b →
      IsCoprime (D.toBlock (fun i ↦ p i = a) (fun j ↦ p j = a)).charpoly
        (D.toBlock (fun i ↦ p i = b) (fun j ↦ p j = b)).charpoly)
    (C : Matrix ι ι R) :
    ∃! TB : Matrix ι ι R × Matrix ι ι R,
      (∀ i j, p i = p j → TB.1 i j = 0) ∧
      (∀ i j, p i ≠ p j → TB.2 i j = 0) ∧
      D * TB.1 - TB.1 * D - TB.2 = C := by
  classical
  let d a := D.toBlock (fun i ↦ p i = a) (fun j ↦ p j = a)
  let c a b := C.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b)
  have solve (a b : κ) (h : a ≠ b) :=
    ((Module.End.isUnit_iff _).mp
      (isUnit_sylvesterMap_of_isCoprime (d a) (d b) (hspec a b h))).existsUnique (c a b)
  let t (a b : κ) : Matrix {i // p i = a} {j // p j = b} R :=
    if h : a ≠ b then (solve a b h).exists.choose else 0
  have ht (a b : κ) (h : a ≠ b) : d a * t a b - t a b * d b = c a b := by
    simpa [t, h] using (solve a b h).exists.choose_spec
  let T : Matrix ι ι R := Matrix.of fun i j ↦ t (p i) (p j) ⟨i, rfl⟩ ⟨j, rfl⟩
  let B : Matrix ι ι R := Matrix.of fun i j ↦ if p i = p j then -C i j else 0
  have hT (a b : κ) : T.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) = t a b := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    subst a
    subst b
    rfl
  have hB (a b : κ) :
      B.toBlock (fun i ↦ p i = a) (fun j ↦ p j = b) = if a = b then -c a b else 0 := by
    split <;> ext i j <;> simp_all [B, c, i.property, j.property]
  have eqn : D * T - T * D - B = C := (homological_eq_iff p hD T B C).2 fun a b ↦ by
    rw [hT, hB]
    by_cases hab : a = b
    · simp [t, hab, c]
    · simpa only [ite_eq_right hab, sub_zero] using ht a b hab
  refine ⟨(T, B), ⟨fun i j hij ↦ by simp [T, t, hij],
    fun i j hij ↦ by simp [B, hij], eqn⟩, ?_⟩
  rintro ⟨U, V⟩ ⟨hU, hV, he⟩
  dsimp only at hU hV he
  have hu : U = T := by
    ext i j
    by_cases hij : p i = p j
    · rw [hU i j hij]
      simp [T, t, hij]
    · have hv : V.toBlock (fun k ↦ p k = p i) (fun k ↦ p k = p j) = 0 := by
        ext x y
        exact hV x y (by simpa only [x.property, y.property] using hij)
      have he' := (homological_eq_iff p hD U V C).1 he (p i) (p j)
      rw [hv, sub_zero] at he'
      obtain ⟨x, _, huniq⟩ := solve (p i) (p j) hij
      have hh := (huniq _ (by simpa only [sylvesterMap_apply] using he')).trans
        (huniq _ (by simpa only [sylvesterMap_apply] using ht _ _ hij)).symm
      exact congrFun (congrFun hh ⟨i, rfl⟩) ⟨j, rfl⟩
  subst U
  exact Prod.ext rfl (sub_right_inj.mp (he.trans eqn.symm))

omit [DecidableEq κ] [DecidableEq ι] in
/-- The right side of the coefficient equation at order `n + 1`, from the earlier coefficients. -/
private def homologicalRhs {r : ℕ} (hr : 0 < r) (A : ℕ → Matrix ι ι R) (n : ℕ)
    (prev : Fin (n + 1) → Matrix ι ι R × Matrix ι ι R) : Matrix ι ι R :=
  (n + 1 - r) • (prev ⟨n + 1 - r, by omega⟩).1 -
    (∑ i : Fin (n + 1), A (n + 1 - i) * (prev i).1) +
    ∑ i : Fin n, (prev i.succ).1 * (prev ⟨n - i, by omega⟩).2

omit [DecidableEq κ] in
private theorem isFormalGauge_iff_homological {r : ℕ} (hr : 0 < r)
    {A B T : Matrix ι ι R⟦X⟧} (hT : T.map constantCoeff = 1) :
    IsFormalGauge r A B T ↔ B.map constantCoeff = A.map constantCoeff ∧
      ∀ n : ℕ, A.map constantCoeff * T.map (coeff (n + 1)) -
        T.map (coeff (n + 1)) * A.map constantCoeff - B.map (coeff (n + 1)) =
          homologicalRhs hr (fun k ↦ A.map (coeff k)) n
            (fun i ↦ (T.map (coeff i), B.map (coeff i))) := by
  have hd (k : ℕ) : (((X ^ (r + 1) : R⟦X⟧) • T.map d⁄dX).map (coeff k)) =
      (k - r) • T.map (coeff (k - r)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul', coeff_derivative,
      nsmul_eq_mul]
    split <;> rename_i h
    · rw [← Nat.cast_succ, show (k - (r + 1)).succ = k - r by omega,
        show k - (r + 1) + 1 = k - r by omega, mul_comm]
    · simp [show k - r = 0 by omega]
  have hAT (n : ℕ) : (A * T).map (coeff (n + 1)) =
      (∑ i : Fin (n + 1), A.map (coeff (n + 1 - i)) * T.map (coeff i)) +
        A.map constantCoeff * T.map (coeff (n + 1)) := by
    rw [map_coeff_matrix_mul, ← Nat.sum_antidiagonal_swap,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range]
    simp [coeff_zero_eq_constantCoeff]
  have hTB (n : ℕ) : (T * B).map (coeff (n + 1)) =
      (∑ i : Fin n, T.map (coeff (i + 1)) * B.map (coeff (n - i))) +
        T.map (coeff (n + 1)) * B.map constantCoeff + B.map (coeff (n + 1)) := by
    rw [map_coeff_matrix_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ, Finset.sum_range]
    simp [coeff_zero_eq_constantCoeff, hT, Nat.add_sub_add_right]
  constructor
  · intro h
    have hB := h.constantCoeff_eq hT
    refine ⟨hB, fun n ↦ ?_⟩
    have hn := congrArg (fun M : Matrix ι ι R⟦X⟧ ↦ M.map (coeff (n + 1))) (isFormalGauge_iff.mp h)
    rw [hd, Matrix.map_sub _ (map_sub _), hAT, hTB, hB] at hn
    dsimp [homologicalRhs]
    rw [hn]
    abel
  · rintro ⟨hB, h⟩
    apply isFormalGauge_iff.mpr
    apply PowerSeries.matrix_ext
    intro k
    cases k with
    | zero =>
      rw [hd, Matrix.map_sub _ (map_sub _)]
      simp [coeff_zero_eq_constantCoeff, hT, hB]
    | succ n =>
      rw [hd, Matrix.map_sub _ (map_sub _), hAT, hTB, hB]
      have hn := h n
      dsimp [homologicalRhs] at hn
      linear_combination (norm := abel) -hn

omit [DecidableEq κ] in
/-- Build coefficient pairs with the given solution operator for the homological equation. -/
private noncomputable def splittingCoeff {r : ℕ} (hr : 0 < r) (A : ℕ → Matrix ι ι R)
    (solve : Matrix ι ι R → Matrix ι ι R × Matrix ι ι R) :
    (n : ℕ) → Matrix ι ι R × Matrix ι ι R
  | 0 => (1, A 0)
  | n + 1 => solve (homologicalRhs hr A n (fun i ↦ splittingCoeff hr A solve i))
termination_by n => n
decreasing_by exact i.isLt

omit [DecidableEq κ] in
private theorem eq_splittingCoeff {r : ℕ} (hr : 0 < r) (A : ℕ → Matrix ι ι R)
    (solve : Matrix ι ι R → Matrix ι ι R × Matrix ι ι R)
    {F : ℕ → Matrix ι ι R × Matrix ι ι R} (h₀ : F 0 = (1, A 0))
    (h : ∀ n, F (n + 1) = solve (homologicalRhs hr A n (fun i ↦ F i))) :
    ∀ k, F k = splittingCoeff hr A solve k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa only [splittingCoeff.eq_1] using h₀
    | succ n =>
      have hprev : (fun i : Fin (n + 1) ↦ F i) =
          (fun i : Fin (n + 1) ↦ splittingCoeff hr A solve i) := funext fun i ↦ ih i i.isLt
      rw [h, splittingCoeff.eq_2, hprev]

/-- **Formal block splitting.** If the leading coefficient of `A` is block diagonal for `p`
and the leading blocks have pairwise coprime characteristic polynomials, there is a unique
formal gauge `T` from a block diagonal system `B` to `A` with `T(0) = 1` and zero diagonal
blocks in every positive order. This holds over any commutative coefficient ring and at
every positive Poincaré rank. -/
theorem existsUnique_formalBlockSplitting {r : ℕ} (hr : 0 < r)
    (A : Matrix ι ι R⟦X⟧) (p : ι → κ)
    (hblock : ∀ i j, p i ≠ p j → constantCoeff (A i j) = 0)
    (hspec : ∀ a b, a ≠ b →
      IsCoprime (A.constantCoeffBlock p a).charpoly (A.constantCoeffBlock p b).charpoly) :
    ∃! TB : Matrix ι ι R⟦X⟧ × Matrix ι ι R⟦X⟧,
      TB.1.map constantCoeff = 1 ∧
      (∀ i j, p i = p j → ∀ n, 0 < n → coeff n (TB.1 i j) = 0) ∧
      (∀ i j, p i ≠ p j → TB.2 i j = 0) ∧ IsFormalGauge r A TB.2 TB.1 := by
  let D := A.map constantCoeff
  have step := existsUnique_homological p (D := D) hblock
    (by simpa only [constantCoeffBlock_def] using hspec)
  let solve (C : Matrix ι ι R) := (step C).exists.choose
  let S := splittingCoeff hr (fun k ↦ A.map (coeff k)) solve
  have h0 : S 0 = (1, D) := by simp [S, D, splittingCoeff, coeff_zero_eq_constantCoeff]
  have hs (n : ℕ) : S (n + 1) = solve
      (homologicalRhs hr (fun k ↦ A.map (coeff k)) n (fun i ↦ S i)) :=
    splittingCoeff.eq_2 _ _ _ _
  have hh (n : ℕ) := (step (homologicalRhs hr (fun k ↦ A.map (coeff k)) n
    (fun i ↦ S i))).exists.choose_spec
  let T : Matrix ι ι R⟦X⟧ := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (S k).1 i j
  let B : Matrix ι ι R⟦X⟧ := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (S k).2 i j
  have hT (k : ℕ) : T.map (coeff k) = (S k).1 := by
    ext i j
    simp [T]
  have hB (k : ℕ) : B.map (coeff k) = (S k).2 := by
    ext i j
    simp [B]
  have hT₀ : T.map constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff, hT, h0]
  have hB₀ : B.map constantCoeff = D := by rw [← coeff_zero_eq_constantCoeff, hB, h0]
  have hTB (n : ℕ) :
      (∀ i j, p i = p j → (S (n + 1)).1 i j = 0) ∧
      (∀ i j, p i ≠ p j → (S (n + 1)).2 i j = 0) ∧
      D * (S (n + 1)).1 - (S (n + 1)).1 * D - (S (n + 1)).2 =
        homologicalRhs hr (fun k ↦ A.map (coeff k)) n (fun i ↦ S i) := by
    rw [hs]
    exact hh n
  refine ⟨(T, B), ⟨hT₀, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simpa only [← hT, Matrix.map_apply] using (hTB n).1 i j hij
  · intro i j hij
    ext k
    cases k with
    | zero =>
      have he := congrFun (congrFun hB₀ i) j
      simpa only [coeff_zero_eq_constantCoeff, map_zero, Matrix.map_apply] using
        he.trans (hblock i j hij)
    | succ n => simpa only [← hB, Matrix.map_apply, map_zero] using (hTB n).2.1 i j hij
  · apply (isFormalGauge_iff_homological hr hT₀).2
    exact ⟨hB₀, fun n ↦ by simpa only [hT, hB] using (hTB n).2.2⟩
  · rintro ⟨U, V⟩ ⟨hU, hV₀, hV, hUV⟩
    dsimp only at hU hV₀ hV hUV
    have he := (isFormalGauge_iff_homological hr hU).1 hUV
    have hcoeff := eq_splittingCoeff hr (fun k ↦ A.map (coeff k)) solve
      (F := fun k ↦ (U.map (coeff k), V.map (coeff k)))
      (by simp only [coeff_zero_eq_constantCoeff, hU, he.1]) fun n ↦ by
        refine (step _).unique ⟨fun i j hij ↦ hV₀ i j hij _ n.succ_pos,
          fun i j hij ↦ by simp [hV i j hij], he.2 n⟩ (step _).exists.choose_spec
    exact Prod.ext (PowerSeries.matrix_ext fun k ↦ (congrArg Prod.fst (hcoeff k)).trans (hT k).symm)
      (PowerSeries.matrix_ext fun k ↦ (congrArg Prod.snd (hcoeff k)).trans (hB k).symm)

end TauCeti
