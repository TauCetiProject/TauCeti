/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Characteristic roots of diagonal matrices

Over an integral domain, the characteristic roots of a diagonal matrix are its diagonal entries,
counted with multiplicity. A diagonal with distinct entries is therefore determined by its
characteristic polynomial up to permutation, with one diagonal for each permutation. This gives
the multiplicity `n!` in the spectral change of variables of Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), §4.1.

A matrix conjugate to a diagonal matrix has the same characteristic polynomial, so the diagonal
entries of a diagonalisation are the characteristic roots of the matrix.

## Main results

* `Matrix.eq_scalar_of_charpoly_eq_of_isFinitelySemisimple` — a semisimple matrix with the same
  characteristic polynomial as a scalar matrix equals that scalar matrix.

* `Matrix.roots_charpoly_diagonal` — the characteristic roots of a diagonal are its entries.
* `Matrix.charpoly_eq_prod_of_mul_eq_mul_diagonal`, `Matrix.roots_charpoly_of_mul_eq_mul_diagonal`,
  `Matrix.mem_roots_charpoly_of_mul_eq_mul_diagonal` — the diagonal entries of a diagonalisation
  `M * P = P * diagonal d` are the characteristic roots of `M`, with multiplicity.
* `Matrix.det_eq_prod_of_mul_eq_mul_diagonal` — the determinant of a diagonalisable matrix is the
  product of the diagonal entries.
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

private theorem injective_of_roots_charpoly_diagonal_eq {d e : ι → R} (hd : Function.Injective d)
    (h : (diagonal e).charpoly.roots = (diagonal d).charpoly.roots) : Function.Injective e := by
  simp only [roots_charpoly_diagonal] at h
  have hn : (Finset.univ.val.map e).Nodup := h ▸ (Finset.univ.nodup.map hd)
  exact fun i j hij ↦ Multiset.inj_on_of_nodup_map hn i (by simp) j (by simp) hij

/-- All diagonals with the same characteristic polynomial as a simple diagonal
are its permutations, with a unique permutation for each diagonal. -/
noncomputable def permEquivDiagonalCharpolyFiber (d : ι → R) (hd : Function.Injective d) :
    Equiv.Perm ι ≃ diagonalCharpolyFiber d := by
  let f (σ : Equiv.Perm ι) : diagonalCharpolyFiber d :=
    ⟨d ∘ σ, by
      simp only [mem_diagonalCharpolyFiber, charpoly_diagonal, Function.comp_apply]
      exact Equiv.prod_comp σ (fun i ↦ X - C (d i))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro σ τ h
    exact Equiv.ext fun i ↦ hd (congrFun (congrArg Subtype.val h) i)
  · intro ⟨e, he⟩
    have hr := congrArg roots (mem_diagonalCharpolyFiber.mp he)
    have hi := injective_of_roots_charpoly_diagonal_eq hd hr
    have hmem (i : ι) : e i ∈ Set.range d := by
      have h : e i ∈ (diagonal e).charpoly.roots := by simp [roots_charpoly_diagonal]
      rw [hr, roots_charpoly_diagonal] at h
      simpa using h
    choose σ hσ using hmem
    have hs : Function.Injective σ := fun i j hij ↦ hi (by rw [← hσ i, ← hσ j, hij])
    exact ⟨Equiv.ofBijective σ ⟨hs, Finite.surjective_of_injective hs⟩,
      Subtype.ext (funext hσ)⟩

/-- The permutation-to-diagonal map evaluates the original diagonal at permuted indices. -/
@[simp] theorem permEquivDiagonalCharpolyFiber_apply (d : ι → R) (hd : Function.Injective d)
    (σ : Equiv.Perm ι) (i : ι) :
    (permEquivDiagonalCharpolyFiber d hd σ : ι → R) i = d (σ i) := (rfl)

/-- A diagonal with distinct entries has exactly `card ι !` orderings of its spectrum. -/
theorem natCard_diagonalCharpolyFiber (d : ι → R) (hd : Function.Injective d) :
    Nat.card (diagonalCharpolyFiber d) = (Fintype.card ι).factorial := by
  rw [← Nat.card_congr (permEquivDiagonalCharpolyFiber d hd), Nat.card_eq_fintype_card,
    Fintype.card_perm]

omit [IsDomain R] in
/-- A matrix whose action on `ι → R` is semisimple and whose characteristic polynomial equals
that of `Matrix.scalar ι a` is itself `Matrix.scalar ι a`. -/
theorem eq_scalar_of_charpoly_eq_of_isFinitelySemisimple {A : Matrix ι ι R} {a : R}
    (h : A.charpoly = (scalar ι a).charpoly) (hs : Module.End.IsFinitelySemisimple A.mulVecLin) :
    A = scalar ι a := by
  have hc : (A - scalar ι a).charpoly = X ^ Fintype.card ι := by
    rw [charpoly_sub_scalar, h, ← charpoly_sub_scalar, sub_self, charpoly_zero]
  have hn : IsNilpotent (A - scalar ι a) := by
    refine ⟨Fintype.card ι, ?_⟩
    simpa only [hc, aeval_X_pow] using aeval_self_charpoly (A - scalar ι a)
  have he : toLinAlgEquiv' (scalar ι a) = algebraMap R (Module.End R (ι → R)) a := by
    simpa only [algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self_apply,
      scalar_apply] using
      (toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] Module.End R (ι → R)).commutes a
  have hlin : toLinAlgEquiv' A = A.mulVecLin := by
    apply LinearMap.ext
    intro v
    rw [toLinAlgEquiv'_apply, mulVecLin_apply]
  have hf : Module.End.IsFinitelySemisimple (toLinAlgEquiv' (A - scalar ι a)) := by
    rw [map_sub, he, Module.End.isFinitelySemisimple_sub_algebraMap_iff, hlin]
    exact hs
  have hz : toLinAlgEquiv' (A - scalar ι a) = 0 :=
    Module.End.eq_zero_of_isNilpotent_of_isFinitelySemisimple (hn.map toLinAlgEquiv') hf
  exact sub_eq_zero.mp (toLinAlgEquiv'.injective (hz.trans (map_zero toLinAlgEquiv').symm))

end Matrix
