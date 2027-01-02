/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.SymmetricPower.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Matrix.Charpoly.Compound
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Charpoly

/-!
# The Clebsch–Gordan rule for characteristic polynomials

Let `A` be a `2 × 2` matrix over a commutative ring. We prove the Clebsch–Gordan rule
`Sym^a ⊗ Sym^b = ⨁ j ≤ min a b, det ^ j ⊗ Sym^(a + b - 2 j)` and the decomposition
`Λ² (Sym^k) = ⨁ i < (k + 1) / 2, det ^ (2 i + 1) ⊗ Sym^(2 (k - 1 - 2 i))` for the characteristic
polynomials of the matrices that the two sides attach to `A`. The modules themselves need not be
isomorphic over a ring in which factorials are not invertible. For example
`Sym^1 ⊗ Sym^2 = Sym^3 ⊕ det ⊗ Sym^1` and `Λ² (Sym^3) = det ⊗ Sym^4 ⊕ det ^ 3`.

If `x` and `y` are the eigenvalues of `A`, then the eigenvalues of both left-hand sides are products
`x ^ (N - s) * y ^ s`, where `s` is the sum of two indices. Grouping them by strings of consecutive
values of `s` gives the right-hand sides. The general case follows from that of the generic matrix.

## Main results

* `Matrix.charpoly_symmetricPower_kronecker_symmetricPower`: the tensor product.
* `Matrix.charpoly_compound_two_symmetricPower`: the exterior square.

## References

* W. Fulton, J. Harris, *Representation theory. A first course*, §11.
-/

public section

open Polynomial
open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of `det A ^ c • Sym^k A`, if `α` are the eigenvalues of `A`: its
roots are a string of monomials of degree `N = k + 2 c` in `α 0` and `α 1`. -/
private theorem charpoly_det_pow_smul_symmetricPower [IsDomain R] {A : Matrix (Fin 2) (Fin 2) R}
    {α : Fin 2 → R} (h : A.IsEigenvalueEnumeration α) {c k N : ℕ} (hN : k + 2 * c = N) :
    (A.det ^ c • A.symmetricPower k).charpoly =
      ∏ l ∈ Finset.range (k + 1), (X - C (α 0 ^ (N - (c + l)) * α 1 ^ (c + l))) := by
  have hdet : A.det = α 0 * α 1 := by rw [← h.prod_eq_det, Fin.prod_univ_two]
  rw [← charpoly_reindex ((TauCeti.symFinTwoEquiv k).trans Fin.revPerm),
    ← coe_reindexLinearEquiv R R, map_smul, coe_reindexLinearEquiv,
    isEigenvalueEnumeration_iff_charpoly_eq_prod.1 ((h.reindex_symmetricPower_fin_two k).smul _),
    Finset.prod_range]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [show N - (c + l) = c + (k - l) by omega, Pi.smul_apply, smul_eq_mul, hdet]
  ring_nf

private theorem map_charpoly_det_pow_smul_symmetricPower {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (c k : ℕ) :
    (A.det ^ c • A.symmetricPower k).charpoly.map f =
      ((A.map f).det ^ c • (A.map f).symmetricPower k).charpoly := by
  rw [← charpoly_map, Matrix.map_smul' _ _ _ (map_mul f), symmetricPower_map, map_pow, f.map_det,
    RingHom.mapMatrix_apply]

/-- Every `2 × 2` matrix is the image of the generic matrix, whose coefficient ring embeds in an
algebraically closed field, where the matrix has an enumeration of its eigenvalues. So polynomials
that are compatible with ring homomorphisms can be compared in terms of eigenvalues. -/
private theorem exists_map_eq_and_isEigenvalueEnumeration (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ (G : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℤ))
      (f : MvPolynomial (Fin 2 × Fin 2) ℤ →+* R)
      (g : MvPolynomial (Fin 2 × Fin 2) ℤ →+*
        AlgebraicClosure (FractionRing (MvPolynomial (Fin 2 × Fin 2) ℤ))) (α : Fin 2 → _),
      G.map f = A ∧ Function.Injective g ∧ (G.map g).IsEigenvalueEnumeration α := by
  let P := MvPolynomial (Fin 2 × Fin 2) ℤ
  let g : P →+* AlgebraicClosure (FractionRing P) := (algebraMap (FractionRing P) _).comp
    (algebraMap P _)
  obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration ((mvPolynomialX (Fin 2) (Fin 2) ℤ).map g)
  exact ⟨_, MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ A p.1 p.2, g, α,
    mvPolynomialX_map_eval₂ _ A,
    (algebraMap (FractionRing P) _).injective.comp (IsFractionRing.injective P _), hα⟩

private theorem map_charpoly_symmetricPower_kronecker {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (a b : ℕ) :
    (A.symmetricPower a ⊗ₖ A.symmetricPower b).charpoly.map f =
      ((A.map f).symmetricPower a ⊗ₖ (A.map f).symmetricPower b).charpoly := by
  rw [← charpoly_map, map_kronecker, symmetricPower_map, symmetricPower_map]

/-- **The Clebsch–Gordan rule** for the characteristic polynomials of a `2 × 2` matrix on the two
sides of `Sym^a ⊗ Sym^b = ⨁ j ≤ min a b, det ^ j ⊗ Sym^(a + b - 2 j)`. -/
theorem charpoly_symmetricPower_kronecker_symmetricPower (A : Matrix (Fin 2) (Fin 2) R) (a b : ℕ) :
    (A.symmetricPower a ⊗ₖ A.symmetricPower b).charpoly =
      ∏ j ∈ Finset.range (min a b + 1),
        (A.det ^ j • A.symmetricPower (a + b - 2 * j)).charpoly := by
  obtain ⟨G, f, g, α, rfl, hg, h⟩ := exists_map_eq_and_isEigenvalueEnumeration A
  simp only [← map_charpoly_symmetricPower_kronecker, ← map_charpoly_det_pow_smul_symmetricPower,
    ← Polynomial.map_prod]
  refine congrArg _ (Polynomial.map_injective g hg ?_)
  rw [map_charpoly_symmetricPower_kronecker, Polynomial.map_prod]
  simp only [map_charpoly_det_pow_smul_symmetricPower]
  have hk (k : ℕ) := h.reindex_symmetricPower_fin_two k
  rw [Finset.prod_congr rfl fun j hj ↦ charpoly_det_pow_smul_symmetricPower h (N := a + b)
      (by have := Finset.mem_range.1 hj; omega),
    ← Finset.prod_range_prod_range_add fun s ↦ X - C (α 0 ^ (a + b - s) * α 1 ^ s),
    ← charpoly_reindex (((TauCeti.symFinTwoEquiv a).trans Fin.revPerm).prodCongr
      ((TauCeti.symFinTwoEquiv b).trans Fin.revPerm)), ← kroneckerMap_reindex,
    isEigenvalueEnumeration_iff_charpoly_eq_prod.1 ((hk a).kronecker (hk b)),
    Fintype.prod_prod_type, Finset.prod_range]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [show a + b - (p + q) = (a - p) + (b - q) by omega]
  ring_nf

private theorem map_charpoly_compound_reindex_symmetricPower {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) {k : ℕ} (e : Sym (Fin 2) k ≃ Fin (k + 1)) :
    ((reindex e e (A.symmetricPower k)).compound 2).charpoly.map f =
      ((reindex e e ((A.map f).symmetricPower k)).compound 2).charpoly := by
  rw [← charpoly_map, ← compound_map, symmetricPower_map, reindex_apply, reindex_apply,
    submatrix_map]

/-- **The exterior square of a symmetric power**: the characteristic polynomials of a `2 × 2` matrix
on the two sides of `Λ² (Sym^k) = ⨁ i < (k + 1) / 2, det ^ (2 i + 1) ⊗ Sym^(2 (k - 1 - 2 i))`. To
form the compound matrix, the monomials are listed as `x ^ k, x ^ (k - 1) y, …, y ^ k`. -/
theorem charpoly_compound_two_symmetricPower (A : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    ((reindex ((TauCeti.symFinTwoEquiv k).trans Fin.revPerm)
      ((TauCeti.symFinTwoEquiv k).trans Fin.revPerm) (A.symmetricPower k)).compound 2).charpoly =
        ∏ i ∈ Finset.range ((k + 1) / 2),
          (A.det ^ (2 * i + 1) • A.symmetricPower (2 * (k - 1 - 2 * i))).charpoly := by
  obtain ⟨G, f, g, α, rfl, hg, h⟩ := exists_map_eq_and_isEigenvalueEnumeration A
  simp only [← map_charpoly_compound_reindex_symmetricPower,
    ← map_charpoly_det_pow_smul_symmetricPower, ← Polynomial.map_prod]
  refine congrArg _ (Polynomial.map_injective g hg ?_)
  rw [map_charpoly_compound_reindex_symmetricPower, Polynomial.map_prod]
  simp only [map_charpoly_det_pow_smul_symmetricPower]
  rw [Finset.prod_congr rfl fun i hi ↦ charpoly_det_pow_smul_symmetricPower h (N := 2 * k)
      (by have := Finset.mem_range.1 hi; omega),
    ← Finset.prod_range_prod_range_self_add fun s ↦ X - C (α 0 ^ (2 * k - s) * α 1 ^ s),
    isEigenvalueEnumeration_iff_charpoly_eq_prod.1
      ((h.reindex_symmetricPower_fin_two k).compound 2),
    Set.powersetCard.prod_eq_prod_powersetCard_univ 2
      fun S : Finset (Fin (k + 1)) ↦ X - C (∏ i ∈ S, α 0 ^ (k - i : ℕ) * α 1 ^ (i : ℕ)),
    Finset.prod_powersetCard_two, Finset.prod_range]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map, Finset.filter_gt_eq_Iio]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.prod_pair (Finset.mem_Iio.1 hp).ne, Fin.valEmbedding_apply,
    show 2 * k - (p + q) = (k - p) + (k - q) by omega]
  ring_nf

end Matrix
