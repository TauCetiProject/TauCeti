/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Characteristic roots of diagonal matrices

Over an integral domain, the characteristic roots of a diagonal matrix are its diagonal entries,
counted with multiplicity. A diagonal with distinct entries is therefore determined by its
characteristic polynomial up to permutation, with one diagonal for each permutation. This gives
the multiplicity `n!` in the spectral change of variables of Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), §4.1. With repeated entries the permutation still
exists, but it is not unique.

A matrix conjugate to a diagonal matrix has the same characteristic polynomial, so the diagonal
entries of a diagonalisation are the characteristic roots of the matrix.

## Main results

* `Matrix.charpoly_mul_transpose_self_mul_mul_transpose_self` — an orthogonal factorization of
  `Uᵀ * L` with diagonal entries `η i` gives the characteristic polynomial of `U * Uᵀ * (L * Lᵀ)`
  as the product of `X - C (η i ^ 2)`, padded with powers of `X` for a thin factorization.
* `Matrix.roots_charpoly_diagonal` — the characteristic roots of a diagonal are its entries.
* `Matrix.IsUpperUnitriangular.charpoly_diagonal_mul` — multiplication by an upper unitriangular
  matrix does not change the characteristic polynomial of a diagonal matrix.
* `Matrix.charpoly_eq_prod_of_mul_eq_mul_diagonal`, `Matrix.roots_charpoly_of_mul_eq_mul_diagonal`,
  `Matrix.mem_roots_charpoly_of_mul_eq_mul_diagonal` — the diagonal entries of a diagonalisation
  `M * P = P * diagonal d` are the characteristic roots of `M`, with multiplicity.
* `Matrix.det_eq_prod_of_mul_eq_mul_diagonal` — the determinant of a diagonalisable matrix is the
  product of the diagonal entries.
* `Matrix.charpoly_diagonal_eq_iff_exists_perm`, `Matrix.isConj_diagonal_iff_exists_perm` — over an
  integral domain, two diagonal matrices have the same characteristic polynomial, or are conjugate,
  if and only if their entries agree up to a permutation.
* `Matrix.diagonalCharpolyFiber` — the diagonals with the same characteristic polynomial as a
  given diagonal.
* `Matrix.permEquivDiagonalCharpolyFiber` — permutations parametrize that fiber when the given
  diagonal is simple.
* `Matrix.natCard_diagonalCharpolyFiber` — that fiber has `card ι !` elements.
-/

public section

open Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The diagonals whose diagonal matrix has the same characteristic polynomial as that of `d`. -/
def diagonalCharpolyFiber (d : ι → R) : Set (ι → R) :=
  {e | (diagonal e).charpoly = (diagonal d).charpoly}

/-- Membership in the fiber is equality of characteristic polynomials of the diagonal matrices. -/
@[simp] theorem mem_diagonalCharpolyFiber {d e : ι → R} :
    e ∈ diagonalCharpolyFiber d ↔ (diagonal e).charpoly = (diagonal d).charpoly :=
  Iff.rfl

/-- Multiplying a diagonal matrix by an upper unitriangular matrix does not change its
characteristic polynomial. -/
theorem IsUpperUnitriangular.charpoly_diagonal_mul {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι R} (hM : M.IsUpperUnitriangular) (d : ι → R) :
    (diagonal d * M).charpoly = (diagonal d).charpoly := by
  have hM' := (isUpperUnitriangular_def M).1 hM
  rw [charpoly_of_isUpperTriangular _ (.mul (blockTriangular_diagonal d) hM'.1), charpoly_diagonal]
  simp [hM'.2]

/-- A matrix conjugate to `diagonal d` by `P` has characteristic polynomial `∏ i, (X - C (d i))`.
-/
theorem charpoly_eq_prod_of_mul_eq_mul_diagonal {M : Matrix ι ι R} {P : GL ι R} {d : ι → R}
    (hP : M * P = P * diagonal d) : M.charpoly = ∏ i, (X - C (d i)) := by
  have hM : M = (P : Matrix ι ι R) * diagonal d * (P : Matrix ι ι R)⁻¹ := by
    simpa only [coe_units_inv] using (Units.eq_mul_inv_iff_mul_eq (c := P)).2 hP
  rw [hM, charpoly_units_conj, charpoly_diagonal]

/-- A matrix conjugate to `diagonal d` by `P` has determinant `∏ i, d i`. -/
theorem det_eq_prod_of_mul_eq_mul_diagonal {M : Matrix ι ι R} {P : GL ι R} {d : ι → R}
    (hP : M * P = P * diagonal d) : M.det = ∏ i, d i := by
  rw [(Units.eq_mul_inv_iff_mul_eq (c := P)).2 hP, det_units_conj, det_diagonal]

/-- If `Uᵀ * L = Z * diagonal η * Yᵀ` with orthonormal columns in `Z` and `Y`, the
characteristic polynomial of `U * Uᵀ * (L * Lᵀ)` has one factor `X - C (η i ^ 2)` per diagonal
entry and one factor `X` per remaining dimension. -/
theorem charpoly_mul_transpose_self_mul_mul_transpose_self
    {u v r : Type*} [Fintype u] [Fintype v] [Fintype r] [DecidableEq r]
    (U : Matrix ι u R) {L : Matrix ι v R} {Z : Matrix u r R} {Y : Matrix v r R} {η : r → R}
    (hr : Fintype.card r ≤ Fintype.card ι) (hZ : Zᵀ * Z = 1) (hY : Yᵀ * Y = 1)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) :
    (U * Uᵀ * (L * Lᵀ)).charpoly =
      X ^ (Fintype.card ι - Fintype.card r) * ∏ i, (X - C (η i ^ 2)) := by
  have ht : Lᵀ * U = Y * diagonal η * Zᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      using congrArg Matrix.transpose h
  have hd : Yᵀ * (Lᵀ * U) * Z = diagonal η := by
    rw [ht, ← Matrix.mul_assoc Yᵀ, ← Matrix.mul_assoc Yᵀ, hY, Matrix.one_mul,
      Matrix.mul_assoc, hZ, Matrix.mul_one]
  calc
    _ = (U * Z * (diagonal η * (Yᵀ * Lᵀ))).charpoly := by
      rw [U.mul_transpose_self_mul_mul_transpose_self_eq_of_mul_eq h]
    _ = X ^ (Fintype.card ι - Fintype.card r) *
        (diagonal η * (Yᵀ * (Lᵀ * U) * Z)).charpoly := by
      rw [charpoly_mul_comm_of_le _ _ hr]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hd, diagonal_mul_diagonal, charpoly_diagonal]; simp only [sq]

variable [IsDomain R]

/-- The characteristic roots of a diagonal matrix are its diagonal entries with multiplicity. -/
theorem roots_charpoly_diagonal (d : ι → R) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal, roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _

/-- The characteristic roots of a matrix `M` with a diagonalisation `M * P = P * diagonal d` are
the diagonal entries `d i`, with multiplicity. -/
theorem roots_charpoly_of_mul_eq_mul_diagonal {M : Matrix ι ι R} {P : GL ι R} {d : ι → R}
    (hP : M * P = P * diagonal d) : M.charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_eq_prod_of_mul_eq_mul_diagonal hP, ← charpoly_diagonal, roots_charpoly_diagonal]

/-- The diagonal entries of a diagonalisation `M * P = P * diagonal d` are roots of the
characteristic polynomial of `M`. -/
theorem mem_roots_charpoly_of_mul_eq_mul_diagonal {M : Matrix ι ι R} {P : GL ι R} {d : ι → R}
    (hP : M * P = P * diagonal d) (i : ι) : d i ∈ M.charpoly.roots := by
  rw [roots_charpoly_of_mul_eq_mul_diagonal hP]
  exact Multiset.mem_map_of_mem d (Finset.mem_univ_val i)

/-- **Diagonal matrices with the same characteristic polynomial.** Over an integral domain, two
diagonal matrices have the same characteristic polynomial if and only if their entries agree up to
a permutation. The entries may be repeated. -/
theorem charpoly_diagonal_eq_iff_exists_perm {d e : ι → R} :
    (diagonal e).charpoly = (diagonal d).charpoly ↔ ∃ σ : Equiv.Perm ι, e = d ∘ σ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hr := congrArg roots h
    rw [roots_charpoly_diagonal, roots_charpoly_diagonal] at hr
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq hr
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    exact charpoly_eq_of_isConj (isConj_diagonal_comp_perm d σ)

/-- **Conjugate diagonal matrices.** Over an integral domain, two diagonal matrices are conjugate by
an invertible matrix if and only if their entries agree up to a permutation. -/
theorem isConj_diagonal_iff_exists_perm {d e : ι → R} :
    IsConj (diagonal d) (diagonal e) ↔ ∃ σ : Equiv.Perm ι, e = d ∘ σ := by
  refine ⟨fun h ↦ charpoly_diagonal_eq_iff_exists_perm.1 (charpoly_eq_of_isConj h), ?_⟩
  rintro ⟨σ, rfl⟩
  exact isConj_diagonal_comp_perm d σ

/-- All diagonals with the same characteristic polynomial as a simple diagonal
are its permutations, with a unique permutation for each diagonal. -/
noncomputable def permEquivDiagonalCharpolyFiber (d : ι → R) (hd : Function.Injective d) :
    Equiv.Perm ι ≃ diagonalCharpolyFiber d := by
  let f (σ : Equiv.Perm ι) : diagonalCharpolyFiber d :=
    ⟨d ∘ σ, mem_diagonalCharpolyFiber.2 (charpoly_diagonal_eq_iff_exists_perm.2 ⟨σ, rfl⟩)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro σ τ h
    exact Equiv.ext fun i ↦ hd (congrFun (congrArg Subtype.val h) i)
  · intro ⟨e, he⟩
    obtain ⟨σ, rfl⟩ := charpoly_diagonal_eq_iff_exists_perm.1 (mem_diagonalCharpolyFiber.1 he)
    exact ⟨σ, rfl⟩

/-- The permutation-to-diagonal map evaluates the original diagonal at permuted indices. -/
@[simp] theorem permEquivDiagonalCharpolyFiber_apply (d : ι → R) (hd : Function.Injective d)
    (σ : Equiv.Perm ι) (i : ι) :
    (permEquivDiagonalCharpolyFiber d hd σ : ι → R) i = d (σ i) := (rfl)

/-- A diagonal with distinct entries has exactly `card ι !` orderings of its spectrum. -/
theorem natCard_diagonalCharpolyFiber (d : ι → R) (hd : Function.Injective d) :
    Nat.card (diagonalCharpolyFiber d) = (Fintype.card ι).factorial := by
  rw [← Nat.card_congr (permEquivDiagonalCharpolyFiber d hd), Nat.card_eq_fintype_card,
    Fintype.card_perm]

/-- If `γ` has the characteristic polynomial of `diagonal c` and `k⁻¹ * γ * k = diagonal c'` where
`c' i = c l → i = l`, then `aeval γ z = k * diagonal (z.eval ∘ c) * k⁻¹`. -/
theorem aeval_eq_conj_diagonal_eval_of_charpoly_eq {R m : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [DecidableEq m] {c c' : m → R} {k : GL m R} {γ : Matrix m m R}
    (hγ : γ.charpoly = (diagonal c).charpoly)
    (h_conj : (k⁻¹ : Matrix m m R) * γ * (k : Matrix m m R) = diagonal c')
    (h_inj : ∀ i l : m, c' i = c l → i = l) (z : R[X]) :
    Polynomial.aeval γ z =
      (k : Matrix m m R) * diagonal (fun i : m ↦ z.eval (c i)) * (k⁻¹ : Matrix m m R) := by
  have hcp : (diagonal c').charpoly = (diagonal c).charpoly := by
    rw [← h_conj, ← coe_units_inv, Matrix.charpoly_mul_comm, ← mul_assoc, Units.mul_inv,
      Matrix.one_mul, hγ]
  have h_eq : c' = c := funext fun i ↦ by
    have hmem : c' i ∈ (diagonal c).charpoly.roots := by
      rw [← hcp, roots_charpoly_diagonal]; simp
    obtain ⟨l, -, hl⟩ := Multiset.mem_map.mp (roots_charpoly_diagonal c ▸ hmem)
    rw [← hl, h_inj i l hl.symm]
  have hγ_eq : γ = (k : Matrix m m R) * diagonal c * (k⁻¹ : Matrix m m R) := by
    rw [← h_eq, ← h_conj, ← coe_units_inv]
    simp [mul_assoc]
  rw [hγ_eq, ← coe_units_inv, aeval_conj_diagonal]

/-- If `σ ^ p = 1`, `c i = ∏ l < p, (σ ^ l) (e i)` are distinct, and `z.eval (c i) = e i`, then
`(diagonal c).charpoly ∣ N_σ(z) - X`. -/
theorem charpoly_diagonal_dvd_twistedNorm_sub_X {K m : Type*} [CommRing K] [IsDomain K]
    [Fintype m] [DecidableEq m] {σ : K →+* K} {p : ℕ} (hσ : σ ^ p = 1) {c e : m → K}
    (hc_inj : Function.Injective c)
    (hc : ∀ i : m, c i = ∏ l ∈ Finset.range p, (σ ^ l) (e i)) {z : K[X]}
    (hz : ∀ i : m, z.eval (c i) = e i) :
    (diagonal c).charpoly ∣
      MonoidHom.twistedNorm (Polynomial.mapRingHom σ : K[X] →* K[X]) p z - Polynomial.X := by
  set q := MonoidHom.twistedNorm (Polynomial.mapRingHom σ : K[X] →* K[X]) p z - Polynomial.X
  by_cases hq : q = 0
  · simp [hq]
  have hroot (i : m) : q.IsRoot (c i) := by
    have hfix : Function.IsFixedPt σ (c i) := by
      rw [hc i]; exact Finset.isFixedPt_prod_range_pow_apply hσ (e i)
    have heval_norm :
        (MonoidHom.twistedNorm (Polynomial.mapRingHom σ : K[X] →* K[X]) p z).eval (c i) = c i := by
      rw [MonoidHom.twistedNorm_eq_prod_iterate, Polynomial.eval_prod]
      exact (Finset.prod_congr rfl fun l _ ↦ by
        have hfl : (σ ^ l) (c i) = c i := by rw [RingHom.coe_pow]; exact hfix.iterate l
        rw [MonoidHom.coe_ofClass, Polynomial.mapRingHom_iterate_apply, ← hfl,
          Polynomial.eval_map_apply, hz i]).trans (hc i).symm
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, heval_norm, sub_self]
  have hle : Finset.univ.val.map c ≤ q.roots :=
    (Multiset.le_iff_subset (Finset.univ.nodup.map hc_inj)).mpr fun a ha ↦ by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
      exact (Polynomial.mem_roots hq).mpr (hroot i)
  rw [charpoly_diagonal]
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def] using
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hq _).mpr hle

end Matrix
