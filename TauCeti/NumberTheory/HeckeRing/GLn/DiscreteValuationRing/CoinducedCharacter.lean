/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.UpperTriangular

/-!
# The minuscule Hecke eigenvalues of an unramified principal series of `GL_n`

Let `R` be a discrete valuation ring embedded in a field `K`, with uniformizer `ϖ` with image `π` in
`K` and residue field of `q` elements, let `K₀ = GL_n(R)`, and let `B` be the upper triangular
subgroup of `GL_n(K)`. Let `σ` be a representation of `B` on its coefficient ring `A` which is
trivial on `B ∩ K₀`, that is a character of `B` for which the coinduced representation is spherical.
We compute the eigenvalue on the spherical line of the Hecke operator of the double coset
`K₀ η_j K₀`, where `η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag π n j`), for all
`0 ≤ j ≤ n`. In terms of the values `y_i` of `σ` at the diagonal matrices with entry `π` at `i` and
`1` elsewhere it is

`∑ S, q ^ #{(a, b) | a < b, a ∈ S, b ∉ S} * ∏ i ∈ S, y_i`,

where `S` runs over the `j`-element subsets of `{0, …, n - 1}`.

The normalization by half the modulus character of `B` replaces `y_i` by the *Satake parameters*
`t_i`, with `y_i = q ^ (i - (n - 1) / 2) * t_i`, and turns the eigenvalue into
`q ^ (j (n - j) / 2) * e_j(t)`, where `e_j` is the elementary symmetric polynomial. This is the
Satake transform of the minuscule double cosets. It is symmetric in `t`, unlike the formula in
terms of the `y_i`, and it shows that the eigenvalues determine `t` up to permutation, that is the
conjugacy class of `diag(t)` in the dual group. We use a unit `s` of `A` with `s ^ 2 = q` in place
of a square root of `q`; the formula in terms of the `y_i` needs no such choice.

The sum over the `S` comes from the decomposition of the Grassmannian of `kⁿ`, `k` the residue
field, into Schubert cells: the left cosets of `K₀` in `K₀ η_j K₀` correspond to the
`j`-dimensional subspaces of `kⁿ`, and the spherical vector is constant on each cell
(`HeckeRing.GLn.exists_isCosetSystem_minusculeDiag_upperUnitriangular_mul_diagonal`).

## Main results

* `Representation.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag`: the first formula.
* `Representation.natCard_pow_choose_two_mul_coindHeckeCharacter_minusculeDiag`: `q ^ (j choose 2)`
  times the eigenvalue is `e_j` of the values `q ^ (n - 1 - i) * y_i`.
* `Representation.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag_of_eq_sq`: the eigenvalue
  is `s ^ (j (n - j)) * e_j(t)`.
* `Representation.glnHeckePolynomial_coindHeckeCharacter`,
  `Representation.glnHeckePolynomial_coindHeckeCharacter_of_eq_sq`: the Hecke polynomial of these
  eigenvalues has the roots `q ^ (n - 1 - i) * y_i`, that is `s ^ (n - 1) * t_i`.
* `Representation.isConj_diagonal_iff_forall_coindHeckeCharacter_eq`: over a domain, two such `σ`
  have the same eigenvalues exactly when their Satake parameters `diag(t)` are conjugate.

The Hecke operators are defined when `K₀ η_j K₀` is a finite union of left cosets of `K₀`, which we
assume. It holds if the residue field is finite, by
`HeckeRing.GLn.isFiniteRelIndex_conjAct_minusculeDiag`.

For `n = 2` and `j = 1` compare
`Representation.coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq`, which allows more general
rings `R`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `𝔭`-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5–69.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford (1995),
  Chapter V, §§2–3.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.2.
-/

public section

open Matrix Module IsLocalRing Finset
open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

namespace Representation

open TauCeti HeckeRing.GLn Polynomial

variable {R K A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

section CommSemiring

variable [CommSemiring A] (σ : Representation A (upperTriangularGroup (Fin n) K) A)

/-- The value of `σ` at the diagonal matrix with entry `π` at the elements of `S` and `1` elsewhere
is the product of its values at the matrices with a single entry `π`. -/
private theorem map_diagonalHom_ite_one (S : Finset (Fin n)) (π : Kˣ) :
    σ (UpperTriangularGroup.diagonalHom fun i ↦ if i ∈ S then π else 1) 1 =
      ∏ i ∈ S, σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 := by
  have hmul (f : A →ₗ[A] A) (a : A) : f a = a * f 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let χ : (Fin n → Kˣ) →* A :=
    { toFun t := σ (UpperTriangularGroup.diagonalHom t) 1
      map_one' := by simp
      map_mul' t t' := by
        rw [map_mul, map_mul, mul_apply_eq_comp, hmul, mul_comm] }
  have hS : (fun i ↦ if i ∈ S then π else 1) = ∏ i ∈ S, Pi.mulSingle i π := by
    funext i
    simp [Finset.prod_apply, Pi.mulSingle_apply]
  rw [hS]
  exact map_prod χ _ S

variable (hBK : ∀ g : GL (Fin n) K, ∃ b ∈ upperTriangularGroup (Fin n) K,
    ∃ k ∈ integralGL R K (Fin n), g = b * k)
  (hσ : ∀ b : upperTriangularGroup (Fin n) K,
    (b : GL (Fin n) K) ∈ integralGL R K (Fin n) → σ b = 1)

/-- **The minuscule Hecke eigenvalues, Schubert cell by Schubert cell.** For `j ≤ n`, the Hecke
operator of `K₀ η_j K₀` acts on the spherical line of the coinduction of `σ` by the sum over the
`j`-element sets `S` of indices of `q ^ #{(a, b) | a < b, a ∈ S, b ∉ S} * ∏ i ∈ S, y_i`, where `y_i`
is the value of `σ` at the diagonal matrix with entry `π` at `i` and `1` elsewhere. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    [(ConjAct.toConjAct (minusculeDiag π n j) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))] :
    σ.coindHeckeCharacter hBK hσ
        (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j)) =
      ∑ S ∈ powersetCard j univ, (Nat.card (ResidueField R) : A) ^ #{x ∈ S ×ˢ Sᶜ | x.1 < x.2} *
        ∏ i ∈ S, σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 := by
  obtain ⟨u, hsys⟩ :=
    exists_isCosetSystem_minusculeDiag_upperUnitriangular_mul_diagonal (n := n) hϖ hπ hj
  have := hsys.finite_of_isFiniteRelIndex
  have := Fintype.ofFinite {U : Submodule (ResidueField R) (Fin n → ResidueField R) //
    finrank (ResidueField R) U = j}
  set b := (Pi.basisFun (ResidueField R) (Fin n)).reindex Fin.revPerm
  let f (P : Finset (Fin n)) : A :=
    σ (UpperTriangularGroup.diagonalHom fun i : Fin n ↦ if i.rev ∈ P then π else 1) 1
  -- the spherical vector depends only on the pivots of `U`
  have hval (U : Submodule (ResidueField R) (Fin n → ResidueField R)) :
      ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val
        (GeneralLinearGroup.map (algebraMap R K) (u U) * GeneralLinearGroup.diagonal
          fun i : Fin n ↦ if i.rev ∈ b.flagPivots U then π else 1) = f (b.flagPivots U) := by
    let v : upperTriangularGroup (Fin n) K :=
      ⟨GeneralLinearGroup.map (algebraMap R K) (u U),
        UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup <|
          UpperUnitriangularGroup.mem_iff.mpr
            ((UpperUnitriangularGroup.isUpperUnitriangular (u U)).map (algebraMap R K))⟩
    have hv : σ v = 1 := hσ v <| MonoidHom.mem_range.mpr ⟨(u U : GL (Fin n) R), rfl⟩
    have h := σ.coindSphericalEquiv_symm_apply_mul hBK hσ 1 (v * UpperTriangularGroup.diagonalHom
      fun i : Fin n ↦ if i.rev ∈ b.flagPivots U then π else 1) (integralGL R K (Fin n)).one_mem
    rw [map_mul, hv, one_mul, mul_one, Subgroup.coe_mul, UpperTriangularGroup.coe_diagonalHom] at h
    exact h
  rw [σ.coindHeckeCharacter_indicatorDoubleCoset hBK hσ hsys]
  simp only [hval]
  rw [b.sum_flagPivots_eq_sum_powersetCard f]
  refine (sum_equiv (Equiv.finsetCongr Fin.revPerm) (fun S ↦ by simp) fun S _ ↦ ?_).symm
  rw [Equiv.finsetCongr_apply, card_echelonFreeEntries_map_revPerm, ← map_diagonalHom_ite_one]
  simp [f]

/-- The eigenvalue of the Hecke operator of `K₀ η_j K₀` on the spherical line of the coinduction of
`σ`, multiplied by `q ^ (j choose 2)`, is the `j`-th elementary symmetric function of the values
`q ^ (n - 1 - i) * y_i`, where `y_i` is the value of `σ` at the diagonal matrix with entry `π` at
`i` and `1` elsewhere. No square root of `q` is needed. -/
theorem natCard_pow_choose_two_mul_coindHeckeCharacter_minusculeDiag
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    [(ConjAct.toConjAct (minusculeDiag π n j) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))] :
    (Nat.card (ResidueField R) : A) ^ j.choose 2 * σ.coindHeckeCharacter hBK hσ
        (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j)) =
      (univ.val.map fun i : Fin n ↦ (Nat.card (ResidueField R) : A) ^ (i.rev : ℕ) *
        σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1).esymm j := by
  rw [σ.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag hBK hσ hϖ hπ hj,
    Finset.esymm_map_val, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have h := card_echelonFreeEntries_add_choose_two (S.map Fin.revPerm.toEmbedding)
  rw [card_echelonFreeEntries_map_revPerm, card_map, mem_powersetCard_univ.mp hS, sum_map] at h
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, add_comm, h]
  rfl

/-- **The Satake transform of the minuscule double cosets of `GL_n`.** Let `q = s²` for a unit `s`
of `A`, and let `σ` take the value `s ^ (2 i - (n - 1)) * t_i` at the diagonal matrix with entry `π`
at `i` and `1` elsewhere; the power of `s` is the square root of the modulus character. Then for
`j ≤ n` the Hecke operator of `K₀ η_j K₀` acts on the spherical line of the coinduction of `σ` by
`s ^ (j (n - j)) * e_j(t)`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag_of_eq_sq
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    [(ConjAct.toConjAct (minusculeDiag π n j) •
      integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]
    (s : Aˣ) (t : Fin n → A) (hq : (Nat.card (ResidueField R) : A) = (s : A) ^ 2)
    (ht : ∀ i : Fin n, σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 =
      ((s ^ (2 * (i : ℤ) - (n - 1)) : Aˣ) : A) * t i) :
    σ.coindHeckeCharacter hBK hσ
        (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j)) =
      (s : A) ^ (j * (n - j)) * (univ.val.map t).esymm j := by
  have h := σ.natCard_pow_choose_two_mul_coindHeckeCharacter_minusculeDiag
    hBK hσ hϖ hπ hj
  have hterm (i : Fin n) : (Nat.card (ResidueField R) : A) ^ (i.rev : ℕ) *
      σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 = (s : A) ^ (n - 1) * t i := by
    rw [ht, hq, ← mul_assoc, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_add, Fin.val_rev]
    congr 4
    have := i.isLt
    omega
  refine ((s ^ (2 * j.choose 2)).isUnit).mul_left_cancel ?_
  rw [Units.val_pow_eq_pow_val, pow_mul, ← hq, h, funext hterm, hq, ← mul_assoc, ← pow_mul,
    ← pow_add, Nat.two_mul_choose_two_add_mul_sub hj, pow_mul, ← smul_eq_mul (a := (_ ^ _) ^ _),
    Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

end CommSemiring

section CommRing

variable [CommRing A] (σ σ' : Representation A (upperTriangularGroup (Fin n) K) A)
  (hBK : ∀ g : GL (Fin n) K, ∃ b ∈ upperTriangularGroup (Fin n) K,
    ∃ k ∈ integralGL R K (Fin n), g = b * k)
  (hσ : ∀ b : upperTriangularGroup (Fin n) K,
    (b : GL (Fin n) K) ∈ integralGL R K (Fin n) → σ b = 1)
  (hσ' : ∀ b : upperTriangularGroup (Fin n) K,
    (b : GL (Fin n) K) ∈ integralGL R K (Fin n) → σ' b = 1)
  [∀ j : ℕ, (ConjAct.toConjAct (minusculeDiag π n j) •
    integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

/-- The Hecke polynomial of the eigenvalues of the Hecke operators of the `K₀ η_j K₀` on the
spherical line of the coinduction of `σ` has the roots `q ^ (n - 1 - i) * y_i`, where `y_i` is the
value of `σ` at the diagonal matrix with entry `π` at `i` and `1` elsewhere. -/
theorem glnHeckePolynomial_coindHeckeCharacter (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    glnHeckePolynomial n (Nat.card (ResidueField R) : A) (fun j ↦ σ.coindHeckeCharacter hBK hσ
        (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j))) =
      ∏ i : Fin n, (X - C ((Nat.card (ResidueField R) : A) ^ (i.rev : ℕ) *
        σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1)) :=
  glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun j ↦
    σ.natCard_pow_choose_two_mul_coindHeckeCharacter_minusculeDiag hBK hσ hϖ hπ j.is_le

/-- **The Hecke polynomial of an unramified principal series of `GL_n`.** Let `q = s²` for a unit
`s` of `A`, and let `σ` take the value `s ^ (2 i - (n - 1)) * t_i` at the diagonal matrix with entry
`π` at `i` and `1` elsewhere. Then the Hecke polynomial of the eigenvalues of the Hecke operators of
the `K₀ η_j K₀` on the spherical line of the coinduction of `σ` is
`∏ i, (X - s ^ (n - 1) * t_i)`. -/
theorem glnHeckePolynomial_coindHeckeCharacter_of_eq_sq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (s : Aˣ) (t : Fin n → A)
    (hq : (Nat.card (ResidueField R) : A) = (s : A) ^ 2)
    (ht : ∀ i : Fin n, σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 =
      ((s ^ (2 * (i : ℤ) - (n - 1)) : Aˣ) : A) * t i) :
    glnHeckePolynomial n (Nat.card (ResidueField R) : A) (fun j ↦ σ.coindHeckeCharacter hBK hσ
        (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j))) =
      ∏ i : Fin n, (X - C ((s : A) ^ (n - 1) * t i)) := by
  rw [hq, glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm s.isUnit]
  exact fun j ↦ σ.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag_of_eq_sq hBK hσ hϖ hπ
    j.is_le s t hq ht

/-- **The Satake parameter is determined up to conjugacy.** Let `A` be a domain and `q = s²` for a
unit `s` of `A`. Let `σ` and `σ'` take the values `s ^ (2 i - (n - 1)) * t_i` and
`s ^ (2 i - (n - 1)) * t'_i` at the diagonal matrix with entry `π` at `i` and `1` elsewhere. Then
`diag(t)` and `diag(t')` are conjugate exactly when all the Hecke operators of the `K₀ η_j K₀` have
the same eigenvalue on the spherical lines of the coinductions of `σ` and `σ'`. -/
theorem isConj_diagonal_iff_forall_coindHeckeCharacter_eq [IsDomain A] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (s : Aˣ) (t t' : Fin n → A)
    (hq : (Nat.card (ResidueField R) : A) = (s : A) ^ 2)
    (ht : ∀ i : Fin n, σ (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 =
      ((s ^ (2 * (i : ℤ) - (n - 1)) : Aˣ) : A) * t i)
    (ht' : ∀ i : Fin n, σ' (UpperTriangularGroup.diagonalHom (Pi.mulSingle i π)) 1 =
      ((s ^ (2 * (i : ℤ) - (n - 1)) : Aˣ) : A) * t' i) :
    IsConj (Matrix.diagonal t) (Matrix.diagonal t') ↔ ∀ j ≤ n,
      σ.coindHeckeCharacter hBK hσ
          (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j)) =
        σ'.coindHeckeCharacter hBK hσ'
          (indicatorDoubleCoset (integralGL R K (Fin n)) A (minusculeDiag π n j)) := by
  rw [isConj_diagonal_iff_exists_perm]
  constructor
  · rintro ⟨τ, rfl⟩ j hj
    rw [σ.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag_of_eq_sq hBK hσ hϖ hπ hj s t hq ht,
      σ'.coindHeckeCharacter_indicatorDoubleCoset_minusculeDiag_of_eq_sq hBK hσ' hϖ hπ hj s _ hq
        ht', ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · intro h
    have hP := σ'.glnHeckePolynomial_coindHeckeCharacter_of_eq_sq hBK hσ' hϖ hπ s t' hq ht'
    rw [← funext fun j : Fin (n + 1) ↦ h j j.is_le,
      σ.glnHeckePolynomial_coindHeckeCharacter_of_eq_sq hBK hσ hϖ hπ s t hq ht,
      ← charpoly_diagonal, ← charpoly_diagonal, eq_comm, charpoly_diagonal_eq_iff_exists_perm] at hP
    obtain ⟨τ, hτ⟩ := hP
    exact ⟨τ, funext fun i ↦ (s.isUnit.pow (n - 1)).mul_left_cancel (congrFun hτ i)⟩

end CommRing

end Representation
