/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.LinearAlgebra.Matrix.Resonance

/-!
# Horizontal maps of constant difference systems

A meromorphic germ matrix `H` from the constant system `A` to the constant system `B` is
horizontal when `H(qz) A = B H(z)`. Its Laurent coefficient in degree `k` intertwines
`q ^ k • A` and `B`. If `q` has infinite multiplicative order and `A` is invertible, there
are only finitely many resonant degrees. This gives a correspondence between horizontal germs
and finite Laurent sums, including rectangular morphisms between systems with Jordan blocks.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup.
  **36** (2003), 925–968, Lemma 2.1.3.2.
-/

public noncomputable section

open TauCeti meromorphicGerms

namespace Matrix

variable {K m n : Type*} [NontriviallyNormedField K]

/-- The matrix of Laurent coefficients in degree `k` of a matrix of meromorphic germs at zero. -/
def meromorphicLaurentCoeff (H : Matrix m n (meromorphicGerms K 0)) (k : ℤ) : Matrix m n K :=
  H.map fun h ↦ (laurentSeries 0 h).coeff k

/-- Laurent coefficients of a germ matrix are taken entry by entry. -/
@[simp] theorem meromorphicLaurentCoeff_apply (H : Matrix m n (meromorphicGerms K 0))
    (k : ℤ) (i : m) (j : n) :
    meromorphicLaurentCoeff H k i j = (laurentSeries 0 (H i j)).coeff k := (rfl)

/-- A germ matrix is determined by the matrices of all its Laurent coefficients. -/
theorem meromorphicLaurentCoeff_injective :
    Function.Injective (meromorphicLaurentCoeff (K := K) (m := m) (n := n)) := by
  intro H G h
  apply Matrix.ext
  intro i j
  apply laurentSeries_injective
  exact HahnSeries.ext (funext fun k ↦ congrArg (fun f : ℤ → Matrix m n K ↦ f k i j) h)

/-- Taking Laurent coefficients commutes with finite sums of germ matrices. -/
@[simp] theorem meromorphicLaurentCoeff_sum {ι : Type*} (s : Finset ι)
    (H : ι → Matrix m n (meromorphicGerms K 0)) (k : ℤ) :
    (∑ i ∈ s, H i).meromorphicLaurentCoeff k = ∑ i ∈ s, (H i).meromorphicLaurentCoeff k := by
  apply Matrix.ext
  intro i j
  simp only [meromorphicLaurentCoeff_apply, Matrix.sum_apply, map_sum, HahnSeries.coeff_sum]

end Matrix

open Matrix (meromorphicLaurentCoeff meromorphicLaurentCoeff_apply
  meromorphicLaurentCoeff_injective meromorphicLaurentCoeff_sum)

namespace TauCeti.meromorphicGerms

variable {K m n : Type*} [NontriviallyNormedField K]

/-- Evaluate a finitely supported family of coefficient matrices as a Laurent sum at zero. -/
def matrixOfLaurentCoeffs (F : ℤ →₀ Matrix m n K) : Matrix m n (meromorphicGerms K 0) :=
  F.sum fun k X ↦ coordinate (0 : K) ^ k • X.map (algebraMap K _)

/-- Evaluation is the sum of the coefficient matrices scaled by their coordinate powers. -/
theorem matrixOfLaurentCoeffs_eq_sum (F : ℤ →₀ Matrix m n K) :
    matrixOfLaurentCoeffs F =
      ∑ k ∈ F.support, coordinate (0 : K) ^ k • (F k).map (algebraMap K _) := (rfl)

/-- A Laurent monomial matrix has its only possibly nonzero coefficient at its own degree. -/
@[simp] theorem meromorphicLaurentCoeff_coordinate_zpow_smul_map
    (d k : ℤ) (X : Matrix m n K) :
    (coordinate (0 : K) ^ d • X.map (algebraMap K _)).meromorphicLaurentCoeff k =
      if k = d then X else 0 := by
  apply Matrix.ext
  intro i j
  simp only [meromorphicLaurentCoeff_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    map_mul, map_zpow₀, laurentSeries_coordinate, ← RatFunc.single_zpow, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
    HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Multiplication on the left by a Laurent polynomial matrix gives finite convolution on
Laurent coefficients. In particular this computes composition of horizontal Laurent maps. -/
theorem meromorphicLaurentCoeff_matrixOfLaurentCoeffs_mul {l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n K) (H : Matrix n l (meromorphicGerms K 0)) (k : ℤ) :
    meromorphicLaurentCoeff (matrixOfLaurentCoeffs F * H) k =
      ∑ d ∈ F.support, F d * meromorphicLaurentCoeff H (k - d) := by
  rw [matrixOfLaurentCoeffs_eq_sum, Matrix.sum_mul, meromorphicLaurentCoeff_sum]
  refine Finset.sum_congr rfl fun d _ ↦ Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_mul, meromorphicLaurentCoeff_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, map_zpow₀,
    laurentSeries_coordinate, ← RatFunc.single_zpow, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_sum,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]

/-- A family supported in one degree evaluates to the corresponding Laurent monomial. -/
@[simp] theorem matrixOfLaurentCoeffs_single (k : ℤ) (X : Matrix m n K) :
    matrixOfLaurentCoeffs (Finsupp.single k X) =
      coordinate (0 : K) ^ k • X.map (algebraMap K _) := by
  rw [matrixOfLaurentCoeffs, Finsupp.sum_single_index]
  simp

/-- The Laurent sum of a finite family has the prescribed coefficient in every degree. -/
@[simp] theorem meromorphicLaurentCoeff_matrixOfLaurentCoeffs (F : ℤ →₀ Matrix m n K) (k : ℤ) :
    meromorphicLaurentCoeff (matrixOfLaurentCoeffs F) k = F k := by
  rw [matrixOfLaurentCoeffs_eq_sum, meromorphicLaurentCoeff_sum]
  simp only [meromorphicLaurentCoeff_coordinate_zpow_smul_map, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

variable [Fintype m] [Fintype n]

/-- Horizontality between constant matrices is equivalent to the twisted intertwining equation
in each Laurent degree. -/
theorem horizontal_iff_forall_meromorphicLaurentCoeff (q : Kˣ) (A : Matrix n n K)
    (B : Matrix m m K) (H : Matrix m n (meromorphicGerms K 0)) :
    H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H ↔
      ∀ k : ℤ, (q : K) ^ k • (H.meromorphicLaurentCoeff k * A) =
        B * H.meromorphicLaurentCoeff k := by
  rw [← meromorphicLaurentCoeff_injective.eq_iff, funext_iff]
  apply forall_congr'
  intro k
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [meromorphicLaurentCoeff_apply, Matrix.mul_apply,
    Matrix.map_apply, Matrix.smul_apply, map_sum, map_mul, HahnSeries.coeff_sum,
    AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_mul_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    laurentSeries_rescale, LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

variable [DecidableEq m] [DecidableEq n] [IsAlgClosed K]

/-- If a horizontal matrix has a nonzero coefficient at a given degree, that degree is resonant. -/
theorem exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero {q : Kˣ} {A : Matrix n n K}
    {B : Matrix m m K} {H : Matrix m n (meromorphicGerms K 0)}
    (h : H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H)
    {k : ℤ} (hk : meromorphicLaurentCoeff H k ≠ 0) :
    ∃ a ∈ spectrum K A, (q : K) ^ k * a ∈ spectrum K B := by
  simpa only [Units.smul_def, Units.val_zpow_eq_zpow_val, smul_eq_mul] using
    (Matrix.exists_ne_zero_smul_mul_eq_mul_iff (q ^ k) A B).mp
      ⟨meromorphicLaurentCoeff H k, hk,
        by simpa only [Units.smul_def, Units.val_zpow_eq_zpow_val] using
          (horizontal_iff_forall_meromorphicLaurentCoeff q A B H).mp h k⟩

/-- **Laurent classification of horizontal maps.** For an infinite-order dilation and
an invertible constant source matrix, taking Laurent coefficients identifies horizontal
meromorphic germ matrices with the finitely supported families satisfying the intertwining
equation in each degree. The inverse evaluates a finite Laurent sum. -/
def horizontalLaurentEquiv (q : Kˣ) (hq : ¬ IsOfFinOrder q) (A : Matrix n n K)
    (hA : IsUnit A) (B : Matrix m m K) :
    {H : Matrix m n (meromorphicGerms K 0) //
      H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H} ≃
    {F : ℤ →₀ Matrix m n K // ∀ k : ℤ, (q : K) ^ k • (F k * A) = B * F k} where
  toFun H := ⟨Finsupp.ofSupportFinite (meromorphicLaurentCoeff H.val)
      ((Matrix.finite_resonantExponents q hq A hA B).subset fun _ hk ↦
        exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero H.property hk),
      (horizontal_iff_forall_meromorphicLaurentCoeff q A B H.val).mp H.property⟩
  invFun F := ⟨matrixOfLaurentCoeffs F.val,
    (horizontal_iff_forall_meromorphicLaurentCoeff q A B _).mpr (by simpa using F.property)⟩
  left_inv H := by
    apply Subtype.ext
    apply meromorphicLaurentCoeff_injective
    funext k
    exact meromorphicLaurentCoeff_matrixOfLaurentCoeffs _ k
  right_inv F :=
    Subtype.ext (Finsupp.ext (meromorphicLaurentCoeff_matrixOfLaurentCoeffs F.val))

/-- The forward horizontal equivalence takes the Laurent coefficient in the specified degree. -/
@[simp] theorem horizontalLaurentEquiv_apply (q : Kˣ) (hq : ¬ IsOfFinOrder q) (A : Matrix n n K)
    (hA : IsUnit A) (B : Matrix m m K) (H) (k : ℤ) :
    (horizontalLaurentEquiv q hq A hA B H).val k = meromorphicLaurentCoeff H.val k := (rfl)

/-- The inverse horizontal equivalence evaluates the Laurent sum of the coefficient matrices. -/
@[simp] theorem horizontalLaurentEquiv_symm_val (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (A : Matrix n n K) (hA : IsUnit A) (B : Matrix m m K) (F) :
    ((horizontalLaurentEquiv q hq A hA B).symm F).val = matrixOfLaurentCoeffs F.val := (rfl)

/-- If both constant spectra lie in the fundamental annulus, every horizontal germ matrix
is the scalar extension of a unique constant intertwiner. -/
theorem horizontal_iff_existsUnique_constantMatrix (q : Kˣ) (hq : ‖(q : K)‖ < 1)
    (A : Matrix n n K) (B : Matrix m m K)
    (hA : ∀ a ∈ spectrum K A, ‖(q : K)‖ < ‖a‖ ∧ ‖a‖ ≤ 1)
    (hB : ∀ b ∈ spectrum K B, ‖(q : K)‖ < ‖b‖ ∧ ‖b‖ ≤ 1)
    (H : Matrix m n (meromorphicGerms K 0)) :
    H.map (rescale q) * A.map (algebraMap K _) = B.map (algebraMap K _) * H ↔
      ∃! X : Matrix m n K, X * A = B * X ∧ H = X.map (algebraMap K _) := by
  constructor
  · intro h
    let X := meromorphicLaurentCoeff H 0
    have hX : X * A = B * X := by
      simpa using (horizontal_iff_forall_meromorphicLaurentCoeff q A B H).mp h 0
    have hvanish (k : ℤ) (hk : k ≠ 0) : meromorphicLaurentCoeff H k = 0 := by
      by_contra hne
      obtain ⟨a, ha, hb⟩ := exists_mul_mem_spectrum_of_meromorphicLaurentCoeff_ne_zero h hne
      have ha' := hA a ha
      have hb' := hB _ hb
      rw [norm_mul, norm_zpow] at hb'
      have hq₀ : 0 < ‖(q : K)‖ := norm_pos_iff.mpr q.ne_zero
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · have hbnd : ‖(q : K)‖⁻¹ ≤ ‖(q : K)‖ ^ k := by
          simpa using zpow_le_zpow_right_of_le_one₀ hq₀ hq.le (show k ≤ -1 by omega)
        have hlarge : 1 < ‖(q : K)‖⁻¹ * ‖a‖ := by
          rw [← div_eq_inv_mul, one_lt_div hq₀]
          exact ha'.1
        exact hb'.2.not_gt (hlarge.trans_le (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)))
      · have hbnd : ‖(q : K)‖ ^ k ≤ ‖(q : K)‖ := by
          simpa using zpow_le_zpow_right_of_le_one₀ hq₀ hq.le (show 1 ≤ k by omega)
        exact hb'.1.not_ge ((mul_le_of_le_one_right (by positivity) ha'.2).trans hbnd)
    have hsum : H = matrixOfLaurentCoeffs (Finsupp.single 0 X) := by
      apply meromorphicLaurentCoeff_injective
      funext k
      rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [X]
      · simp [hvanish k hk, Ne.symm hk]
    have hEval : H = X.map (algebraMap K _) := by simpa using hsum
    refine ⟨X, ⟨hX, hEval⟩, fun Y hY ↦ ?_⟩
    exact Matrix.map_injective (algebraMap K (meromorphicGerms K 0)).injective
      (hY.2.symm.trans hEval)
  · rintro ⟨X, ⟨hX, rfl⟩, _⟩
    have hres : (X.map (algebraMap K _)).map (rescale q) = X.map (algebraMap K _) :=
      Matrix.ext fun i j ↦ (rescale q).commutes (X i j)
    rw [hres, ← Matrix.map_mul, ← Matrix.map_mul, hX]

end TauCeti.meromorphicGerms
