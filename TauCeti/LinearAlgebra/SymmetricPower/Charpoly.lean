/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Triangular
import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.LinearAlgebra.SymmetricPower.FinTwo

/-!
# Characteristic polynomials on the symmetric powers of a rank-two module

Let `f` be an endomorphism of a free module of rank two whose characteristic polynomial becomes
`(X - α) (X - β)` over a field `K`. Then the characteristic polynomial of the endomorphism
`Sym^n f` induced on the `n`-th symmetric power becomes `∏_{j=0}^{n} (X - α^{n-j} β^j)` over `K`
(`LinearMap.map_charpoly_symmetricPower_map`). This holds whether or not `f` is diagonalizable,
so it applies to unipotent elements in characteristic `p`, where `Sym^n f` is not semisimple.

Over `K`, an eigenvector for `α` completes to a basis `e₀, e₁` in which `f` is upper triangular,
`f e₀ = α e₀` and `f e₁ = c e₀ + β e₁`. Then `Sym^n f` is upper triangular in the monomial basis
`e₀^{n-j} e₁^j`: by the binomial theorem in the symmetric algebra,
`f(e₀)^{n-j} f(e₁)^j = α^{n-j} β^j e₀^{n-j} e₁^j` plus monomials with a larger power of `e₀`.
The matrix of `Sym^n f` is moved between `R` and `K`, and between the two bases, by
`RingHom.map_toMatrix_symmetricPower_map`.

## Main results

* `LinearMap.map_charpoly_symmetricPower_map`: if the characteristic polynomial of `f` maps to
  `(X - α) (X - β)` over a field `K`, that of `Sym^n f` maps to `∏_{j=0}^{n} (X - α^{n-j} β^j)`.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Exercise 6.12 and §11.1, for the eigenvalues of the symmetric powers of the standard
  representation of `GL₂`.
-/

public section

open Module Polynomial
open scoped TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For an upper-triangular `2 × 2` matrix `A`, the binomial theorem in the symmetric algebra
expands `Sym^m A` applied to the monomial `e₀ ^ (m - j) e₁ ^ j` as a combination of the monomials
`e₀ ^ (m - j + i) e₁ ^ (j - i)`, `i ≤ j`. -/
private theorem toSymmetricAlgebra_map_mulVecLin_symFinTwoMonomial
    (A : Matrix (Fin 2) (Fin 2) R) (hA : A 1 0 = 0) {m j : ℕ} (hj : j ≤ m) :
    SymmetricPower.toSymmetricAlgebra R (Fin 2 → R) m
        (SymmetricPower.map (ι := Fin m) A.mulVecLin (symFinTwoMonomial R m j)) =
      ∑ i ∈ Finset.range (j + 1),
        (A 0 0 ^ (m - j) * A 0 1 ^ i * A 1 1 ^ (j - i) * (j.choose i : R)) •
          SymmetricPower.toSymmetricAlgebra R (Fin 2 → R) m (symFinTwoMonomial R m (j - i)) := by
  have h0 : A.mulVecLin (Pi.single 0 1) = A 0 0 • Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [hA]
  have h1 : A.mulVecLin (Pi.single 1 1) = A 0 1 • Pi.single 0 1 + A 1 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [SymmetricPower.toSymmetricAlgebra_map, toSymmetricAlgebra_symFinTwoMonomial hj, map_mul,
    map_pow, map_pow]
  simp only [SymmetricAlgebra.map_apply_ι, h0, h1, map_add, map_smul, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [toSymmetricAlgebra_symFinTwoMonomial (by omega), show m - (j - i) = m - j + i by omega]
  simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
  ring

/-- **`Sym^m` of an upper-triangular `2 × 2` matrix is triangular** in the monomial basis, with
diagonal entries `A₀₀ ^ (m - j) A₁₁ ^ j`; so this is its characteristic polynomial. -/
private theorem charpoly_symmetricPower_map_mulVecLin_of_apply_one_zero
    (A : Matrix (Fin 2) (Fin 2) R) (hA : A 1 0 = 0) (m : ℕ) :
    (SymmetricPower.map (ι := Fin m) A.mulVecLin).charpoly =
      ∏ j : Fin (m + 1), (X - C (A 0 0 ^ (m - j) * A 1 1 ^ (j : ℕ))) := by
  refine (symFinTwoBasis R m).linearMap_charpoly_eq_prod_of_sub_smul_mem_flag fun j => ?_
  have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hsum : SymmetricPower.map (ι := Fin m) A.mulVecLin (symFinTwoMonomial R m j) =
      ∑ i ∈ Finset.range (j + 1),
        (A 0 0 ^ (m - j) * A 0 1 ^ i * A 1 1 ^ ((j : ℕ) - i) * ((j : ℕ).choose i : R)) •
          symFinTwoMonomial R m (j - i) := by
    apply SymmetricPower.toSymmetricAlgebra_injective m
    rw [toSymmetricAlgebra_map_mulVecLin_symFinTwoMonomial A hA hj, map_sum]
    simp only [map_smul]
  -- the term `i = 0` is the diagonal one; the others lie on earlier monomials
  rw [symFinTwoBasis_apply, hsum, Finset.sum_range_succ', sub_eq_add_neg]
  simp only [pow_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    add_neg_cancel_right]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hi : i < j := Finset.mem_range.mp hi
  refine ⟨⟨(j : ℕ) - (i + 1), by omega⟩, ?_, by rw [symFinTwoBasis_apply]⟩
  rw [Set.mem_ofPred_eq, Fin.castSucc_lt_castSucc_iff, Fin.lt_def]
  dsimp only
  omega

end TauCeti

/-- **The characteristic polynomial on the symmetric powers of a rank-two module.** Let `f` be an
endomorphism of a free module of rank two over a commutative ring `R`, and `K` a field over `R`
in which the characteristic polynomial of `f` becomes `(X - α) (X - β)`. Then the characteristic
polynomial of `Sym^n f` becomes `∏_{j=0}^{n} (X - α^{n-j} β^j)` in `K`. No diagonalizability of
`f` is assumed. -/
theorem LinearMap.map_charpoly_symmetricPower_map {R K M : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hM : Module.finrank R M = 2) (f : M →ₗ[R] M) {α β : K}
    (h : f.charpoly.map (algebraMap R K) = (X - C α) * (X - C β)) (n : ℕ) :
    (SymmetricPower.map (ι := Fin n) f).charpoly.map (algebraMap R K) =
      ∏ j ∈ Finset.range (n + 1), (X - C (α ^ (n - j) * β ^ j)) := by
  classical
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  let b := Module.finBasisOfFinrankEq R M hM
  let A := (LinearMap.toMatrix b b f).map (algebraMap R K)
  have hA : A.charpoly = (X - C α) * (X - C β) := by
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix, h]
  -- extend the scalars to `K`, through the matrix `A` of `f` in a basis `b`
  have hbase : (SymmetricPower.map (ι := Fin n) f).charpoly.map (algebraMap R K) =
      (SymmetricPower.map (ι := Fin n) A.mulVecLin).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ (b.symmetricPower n), ← Matrix.charpoly_map,
      (algebraMap R K).map_toMatrix_symmetricPower_map b (Pi.basisFun K (Fin 2)) f
        A.mulVecLin (by simp [A, LinearMap.toMatrix_eq_toMatrix']),
      LinearMap.charpoly_toMatrix]
  -- an eigenvector `v` for `α`, completed to a basis `c` in which `A` becomes the triangular `B`
  have hα : Module.End.HasEigenvalue A.mulVecLin α :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2
      (by simp [Matrix.charpoly_mulVecLin, hA])
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  obtain ⟨w, hvw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := K) (by simp) hv.2
  let c : Basis (Fin 2) K (Fin 2 → K) := basisOfLinearIndependentOfCardEqFinrank hvw (by simp)
  let B : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix c c A.mulVecLin
  have hBcol : c.repr (A.mulVecLin (c 0)) = Finsupp.single 0 α := by
    have hc0 : c 0 = v := by simp [c]
    rw [hc0, hv.apply_eq_smul, map_smul, ← hc0, c.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  have hB10 : B 1 0 = 0 := by simp only [B, LinearMap.toMatrix_apply, hBcol]; simp
  have hB00 : B 0 0 = α := by simp only [B, LinearMap.toMatrix_apply, hBcol]; simp
  have hB11 : B 1 1 = β := by
    have htri : B.charpoly = (X - C α) * (X - C (B 1 1)) := by
      rw [Matrix.charpoly_of_isUpperTriangular B ?_, Fin.prod_univ_two, hB00]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [LinearMap.charpoly_toMatrix, Matrix.charpoly_mulVecLin, hA] at htri
    exact C_injective (sub_right_injective (mul_left_cancel₀ (X_sub_C_ne_zero α) htri).symm)
  have hchange : (SymmetricPower.map (ι := Fin n) A.mulVecLin).charpoly =
      (SymmetricPower.map (ι := Fin n) B.mulVecLin).charpoly := by
    have hmat := (RingHom.id K).map_toMatrix_symmetricPower_map c (Pi.basisFun K (Fin 2))
      A.mulVecLin B.mulVecLin (by simp [B, LinearMap.toMatrix_eq_toMatrix']) n
    rw [RingHom.coe_id, Matrix.map_id] at hmat
    rw [← LinearMap.charpoly_toMatrix _ (c.symmetricPower n), hmat, LinearMap.charpoly_toMatrix]
  rw [hbase, hchange, TauCeti.charpoly_symmetricPower_map_mulVecLin_of_apply_one_zero B hB10, hB00,
    hB11, Fin.prod_univ_eq_prod_range (fun j => X - C (α ^ (n - j) * β ^ j)) (n + 1)]
