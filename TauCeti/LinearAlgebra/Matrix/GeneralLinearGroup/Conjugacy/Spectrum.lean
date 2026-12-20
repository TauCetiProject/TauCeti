/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm

/-!
# Conjugacy classes of matrices with prescribed eigenvalues

Let `L` be an algebraically closed field. The Jordan form of a square matrix `A` over `L` has only
the entries `0`, `1` and the eigenvalues of `A`. Hence the matrices with eigenvalues in a fixed
finite set form finitely many conjugacy classes. Conjugation is by invertible matrices, and the
matrices themselves need not be invertible. For the set `{0}` these are the nilpotent classes.

For invertible matrices the same holds in the general linear group. The set `{1}` gives the
finiteness of the unipotent classes. Fargues and Scholze use this finiteness, for reductive groups,
in the proof of Lemma VIII.1.4. A set of roots of unity of bounded order contains the eigenvalues of
each invertible matrix that is conjugate to its `q`-th power, for a fixed `q ≥ 2` and a fixed size.

## Main declarations

* `Matrix.finite_conjClasses_of_spectrum_subset`: finitely many classes of matrices.
* `Matrix.GeneralLinearGroup.finite_conjClasses_of_spectrum_subset`: finitely many classes in the
  general linear group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VIII.1.4, for the case of the unipotent classes.
-/

public section

namespace Matrix

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] [IsAlgClosed L]

/-- Each matrix is conjugate to a matrix with the entries `0`, `1` and eigenvalues. -/
private theorem exists_isConj_entries (A : Matrix ι ι L) :
    ∃ B : Matrix ι ι L, IsConj B A ∧ ∀ i j, B i j ∈ insert 0 (insert 1 (spectrum L A)) := by
  classical
  obtain ⟨p, m, μ, e, Z, hZ, hm, hA, hi⟩ := exists_jordanForm A
  have hμ (k : Fin p) : μ k ∈ spectrum L A := by
    rw [← TauCeti.jordanIndex_pos_iff, hi]
    exact (hm k).trans_le (Finset.le_sup (f := m) (by simp))
  refine ⟨Matrix.reindex e e (blockDiagonal' fun k ↦ TauCeti.jordanBlock (m k) (μ k)),
    ⟨hZ.unit, ?_⟩, fun i j ↦ ?_⟩
  · rw [IsUnit.unit_spec, SemiconjBy, hA,
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det Z).mp hZ)]
  · rw [Matrix.reindex_apply, submatrix_apply, blockDiagonal'_apply]
    split_ifs with h
    · rw [TauCeti.jordanBlock_apply]
      split_ifs
      · exact .inr (.inr (hμ _))
      · exact .inr (.inl rfl)
      · exact .inl rfl
    · exact .inl rfl

/-- **The matrices with eigenvalues in a fixed finite set form finitely many conjugacy classes**
under the invertible matrices. -/
theorem finite_conjClasses_of_spectrum_subset {S : Set L} (hS : S.Finite) :
    {c : ConjClasses (Matrix ι ι L) | ∃ A : Matrix ι ι L, spectrum L A ⊆ S ∧
      ConjClasses.mk A = c}.Finite := by
  have hF : {M : Matrix ι ι L | ∀ i j, M i j ∈ insert 0 (insert 1 S)}.Finite := by
    simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, of_symm_apply] using
      (Set.Finite.pi' fun _ : ι ↦ Set.Finite.pi' fun _ : ι ↦ (hS.insert 1).insert 0).preimage
        (of (m := ι) (n := ι) (α := L)).symm.injective.injOn
  refine (hF.image ConjClasses.mk).subset ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, h⟩ := exists_isConj_entries A
  exact ⟨B, fun i j ↦ Set.insert_subset_insert (Set.insert_subset_insert hA) (h i j),
    ConjClasses.mk_eq_mk_iff_isConj.mpr hB⟩

/-- **The invertible matrices with eigenvalues in a fixed finite set form finitely many conjugacy
classes** in the general linear group. -/
theorem GeneralLinearGroup.finite_conjClasses_of_spectrum_subset {S : Set L} (hS : S.Finite) :
    {c : ConjClasses (GL ι L) | ∃ u : GL ι L, spectrum L u.val ⊆ S ∧
      ConjClasses.mk u = c}.Finite := by
  -- The map of classes is a quotient lift, so it computes on the class of an element.
  have hmap (u : GL ι L) : ConjClasses.map (Units.coeHom (Matrix ι ι L)) (ConjClasses.mk u) =
      ConjClasses.mk u.val := rfl
  -- The classes of invertible matrices inject into the classes of all matrices.
  have hinj : Function.Injective (ConjClasses.map (Units.coeHom (Matrix ι ι L))) := by
    refine ConjClasses.forall_isConj.mpr fun u ↦ ConjClasses.forall_isConj.mpr fun v h ↦ ?_
    rw [hmap, hmap, ConjClasses.mk_eq_mk_iff_isConj] at h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.units_val_iff.mp h)
  refine ((Matrix.finite_conjClasses_of_spectrum_subset hS).preimage hinj.injOn).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.val, hu, (hmap u).symm⟩

end Matrix
