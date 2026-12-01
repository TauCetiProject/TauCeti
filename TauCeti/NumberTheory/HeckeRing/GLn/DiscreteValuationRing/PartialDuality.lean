/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule

/-!
# Duality of lattices containing the first coordinate vectors

Over a discrete valuation ring `R` with uniformizer `ϖ`, an integral lattice between `ϖ Rⁿ`
and `Rⁿ` may be required to contain the first `r` coordinate vectors. For such a lattice,
apply inverse transpose and then multiply the last `n - r` coordinates by `ϖ`. The resulting
lattice has the same containment properties and complementary colength in the remaining
coordinates. This is the change of representatives for dual partial Hecke sums.

The target is the coset correspondence in `New.partialHecke_dual` in
[lsernau/grh-lean, `Lib/LocalGL/Iwahori/HeckeDegrees.lean`][short-proof]. We use integral
matrix factorizations to implement the correspondence.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R]
  {ϖ : R} {n r i j : ℕ}

-- Divide exactly the first `r` rows of `Bᵀ` by `ϖ`, and put the removed factors back in
-- the first `r` columns of the complementary matrix.
private theorem exists_transpose_factorization (hϖ : ϖ ≠ 0) (hrij : r + i + j = n)
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = ϖ • 1) (hA : Associated A.det (ϖ ^ j))
    (hB : ∀ a b : Fin n, (b : ℕ) < r → ϖ ∣ B a b) :
    ∃ C : Matrix (Fin n) (Fin n) R,
      minusculeDiagLift ϖ n r * C = Bᵀ ∧
      C * (Aᵀ * minusculeDiagLift ϖ n r) = ϖ • 1 ∧ Associated C.det (ϖ ^ i) := by
  let E := minusculeDiagLift ϖ n r
  let d : Fin n → R := fun a ↦ if (a : ℕ) < r then ϖ else 1
  have hE : E = diagonal d := minusculeDiagLift_def _ _ _
  have hd (a : Fin n) : d a ≠ 0 := by
    by_cases ha : (a : ℕ) < r <;> simp [d, ha, hϖ]
  have hex (a b : Fin n) : ∃ c : R, B b a = d a * c := by
    by_cases ha : (a : ℕ) < r
    · simpa [d, ha, dvd_def] using hB b a ha
    · exact ⟨B b a, by simp [d, ha]⟩
  choose c hc using hex
  let C := Matrix.of c
  have hEC : E * C = Bᵀ := by
    ext a b
    simpa [hE, diagonal_mul, C] using (hc a b).symm
  have hCD : C * (Aᵀ * E) = ϖ • 1 := by
    have h := calc
      E * (C * (Aᵀ * E)) = (Bᵀ * Aᵀ) * E := by rw [← mul_assoc, hEC, mul_assoc]
      _ = E * (ϖ • 1) := by
        simp [← transpose_mul, hAB]
    ext a b
    exact mul_left_cancel₀ (hd a) (by simpa [hE, diagonal_mul] using congr_fun (congr_fun h a) b)
  have hdet := congrArg Matrix.det hCD
  rw [det_mul, det_mul, det_transpose, det_minusculeDiagLift _ (by omega : r ≤ n), det_smul,
    det_one, mul_one, Fintype.card_fin] at hdet
  have hD : Associated (A.det * ϖ ^ r) (ϖ ^ (j + r)) := by
    rw [pow_add]
    exact hA.mul_right _
  refine ⟨C, hEC, hCD, Associated.of_mul_right ?_ hD ?_⟩
  · rw [hdet, ← pow_add, show i + (j + r) = n by omega]
    exact Associated.refl _
  · exact mul_ne_zero (fun he ↦ (pow_ne_zero j hϖ) (hA.eq_zero_iff.mp he)) (pow_ne_zero r hϖ)

variable {K : Type*} [CommSemiring K] [Nontrivial K] [Algebra R K] {π : Kˣ}

private theorem exists_dual_lift (hπ : algebraMap R K ϖ = π) (hrij : r + i + j = n)
    {g : GL (Fin n) K} {A B : Matrix (Fin n) (Fin n) R}
    (hg : A.map (algebraMap R K) = g) (hAB : A * B = ϖ • 1)
    (hA : Associated A.det (ϖ ^ j)) (hB : ∀ a b : Fin n, (b : ℕ) < r → ϖ ∣ B a b) :
    ∃ C D : Matrix (Fin n) (Fin n) R,
      C.map (algebraMap R K) =
        ↑(diagGL (fun a : Fin n ↦ if (a : ℕ) < r then 1 else π) * inverseTranspose g) ∧
      C * D = ϖ • 1 ∧ Associated C.det (ϖ ^ i) ∧
      ∀ a b : Fin n, (b : ℕ) < r → ϖ ∣ D a b := by
  have hϖ : ϖ ≠ 0 := fun h ↦ π.ne_zero (by simpa [h] using hπ.symm)
  obtain ⟨C, hEC, hCD, hC⟩ := exists_transpose_factorization hϖ hrij hAB hA hB
  refine ⟨C, Aᵀ * minusculeDiagLift ϖ n r, ?_, hCD, hC, ?_⟩
  · have hBmap : B.map (algebraMap R K) = (π : K) • (↑g⁻¹ : Matrix (Fin n) (Fin n) K) := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M.map (algebraMap R K)) hAB
      simp only [Matrix.map_mul, hg, map_smul' _ _ _ (map_mul (algebraMap R K)), hπ] at h
      exact g.isUnit.mul_left_cancel (h.trans (by simp))
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M.map (algebraMap R K)) hEC
    rw [transpose_map, hBmap, transpose_smul] at he
    ext a b
    have hab := congr_fun (congr_fun he a) b
    simp only [Matrix.map_apply, minusculeDiagLift_def, diagonal_mul, map_mul,
      Matrix.smul_apply, smul_eq_mul] at hab
    simp only [Units.val_mul, diagGL_coe, diagonal_mul, coe_inverseTranspose, Matrix.map_apply]
    by_cases ha : (a : ℕ) < r
    · apply π.isUnit.mul_left_cancel
      simpa only [ha, ite_true, hπ, Units.val_one, one_mul] using hab
    · simpa only [ha, ite_false, map_one, one_mul] using hab
  · intro a b hb
    simp [minusculeDiagLift_def, mul_diagonal, hb, dvd_mul_left]

/-- Multiplying `g⁻ᵀ` on the left by `diag(1,…,1,π,…,π)` with `r` leading ones exchanges the
two integral factorization conditions with determinant powers `j` and `i = n - r - j`.
When `R` is a DVR with uniformizer `ϖ` and fraction field `K`, these conditions say that the
lattice has the specified colength, lies between `ϖ Rⁿ` and `Rⁿ`, and contains the first `r`
coordinate vectors.
The last condition is expressed by divisibility of the first `r` columns of the integral
complement `ϖ A⁻¹` of its representative `A`. -/
theorem exists_integral_lift_diagGL_mul_inverseTranspose_iff
    (hπ : algebraMap R K ϖ = π) (hrij : r + i + j = n) (g : GL (Fin n) K) :
    (∃ C D : Matrix (Fin n) (Fin n) R,
      C.map (algebraMap R K) =
        ↑(diagGL (fun a : Fin n ↦ if (a : ℕ) < r then 1 else π) * inverseTranspose g) ∧
      C * D = ϖ • 1 ∧ Associated C.det (ϖ ^ i) ∧
      ∀ a b : Fin n, (b : ℕ) < r → ϖ ∣ D a b) ↔
    ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧ Associated A.det (ϖ ^ j) ∧
      ∀ a b : Fin n, (b : ℕ) < r → ϖ ∣ B a b := by
  let δ : GL (Fin n) K := diagGL fun a : Fin n ↦ if (a : ℕ) < r then 1 else π
  have hδ : inverseTranspose δ = δ⁻¹ := by
    dsimp only [δ]
    rw [inverseTranspose_diagGL, ← map_inv]
    rfl
  constructor
  · rintro ⟨C, D, hC, hCD, hdet, hD⟩
    obtain ⟨A, B, hA, hAB, hd, hB⟩ :=
      exists_dual_lift hπ (r := r) (i := j) (j := i) (by omega : r + j + i = n) hC hCD hdet hD
    have hinv : δ * inverseTranspose (δ * inverseTranspose g) = g := by
      rw [map_mul, inverseTranspose_inverseTranspose, hδ, ← mul_assoc, mul_inv_cancel, one_mul]
    exact ⟨A, B, hA.trans (congrArg Units.val hinv), hAB, hd, hB⟩
  · rintro ⟨A, B, hA, hAB, hdet, hB⟩
    exact exists_dual_lift hπ hrij hA hAB hdet hB

end HeckeRing.GLn
