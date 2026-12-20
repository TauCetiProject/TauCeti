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

* `Set.Finite.conjClasses_matrix_of_spectrum_subset`: finitely many classes of matrices.
* `Set.Finite.conjClasses_generalLinearGroup_of_spectrum_subset`: finitely many classes in the
  general linear group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VIII.1.4, for the case of the unipotent classes.
-/

public section

open Matrix

namespace Set.Finite

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] [IsAlgClosed L]

/-- **The matrices with eigenvalues in a fixed finite set form finitely many conjugacy classes**
under the invertible matrices. -/
theorem conjClasses_matrix_of_spectrum_subset {S : Set L} (hS : S.Finite) :
    {c : ConjClasses (Matrix ι ι L) | ∃ A : Matrix ι ι L, spectrum L A ⊆ S ∧
      ConjClasses.mk A = c}.Finite := by
  have hF : {M : Matrix ι ι L | ∀ i j, M i j ∈ insert 0 (insert 1 S)}.Finite := by
    simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, of_symm_apply] using
      (Set.Finite.pi' fun _ : ι ↦ Set.Finite.pi' fun _ : ι ↦ (hS.insert 1).insert 0).preimage
        (of (m := ι) (n := ι) (α := L)).symm.injective.injOn
  refine (hF.image ConjClasses.mk).subset ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, h⟩ := Matrix.exists_isConj_forall_mem_insert_spectrum A
  exact ⟨B, fun i j ↦ Set.insert_subset_insert (Set.insert_subset_insert hA) (h i j),
    ConjClasses.mk_eq_mk_iff_isConj.mpr hB⟩

/-- **The invertible matrices with eigenvalues in a fixed finite set form finitely many conjugacy
classes** in the general linear group. -/
theorem conjClasses_generalLinearGroup_of_spectrum_subset {S : Set L} (hS : S.Finite) :
    {c : ConjClasses (GL ι L) | ∃ u : GL ι L, spectrum L u.val ⊆ S ∧
      ConjClasses.mk u = c}.Finite := by
  -- The classes of invertible matrices inject into the classes of all matrices.
  refine (hS.conjClasses_matrix_of_spectrum_subset.preimage
    (ConjClasses.map_coeHom_injective (Matrix ι ι L)).injOn).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.val, hu, (ConjClasses.map_mk (Units.coeHom (Matrix ι ι L)) u).symm⟩

end Set.Finite
