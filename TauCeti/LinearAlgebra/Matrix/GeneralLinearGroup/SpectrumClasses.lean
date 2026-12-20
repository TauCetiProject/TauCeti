/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm

/-!
# Conjugacy classes of invertible matrices with prescribed eigenvalues

Let `L` be an algebraically closed field. The Jordan form of an invertible matrix `u` over `L` has
only the entries `0`, `1` and the eigenvalues of `u`. This file draws two conclusions.

* If all eigenvalues of `u` lie in a subfield, then `u` is conjugate to a matrix over the subfield.
* The matrices with eigenvalues in a fixed finite set form finitely many conjugacy classes.

Both apply to the image `u` of a generator of tame inertia under a representation of the Weil group.
Such a matrix is conjugate to `u ^ q`, so its eigenvalues are roots of unity of bounded order.
Fargues and Scholze use the finiteness of the classes to bound the dimension of the space of
Langlands parameters.

## Main declarations

* `Matrix.GeneralLinearGroup.exists_isConj_map_of_spectrum_subset`: representatives over a subfield.
* `Matrix.GeneralLinearGroup.finite_conjClasses_of_spectrum_subset`: finitely many classes.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Field L] [IsAlgClosed L]

/-- Each invertible matrix is conjugate to a matrix with the entries `0`, `1` and eigenvalues. -/
private theorem exists_isConj_entries (u : GL ι L) :
    ∃ v : GL ι L, IsConj v u ∧ ∀ i j, v.val i j ∈ insert 0 (insert 1 (spectrum L u.val)) := by
  classical
  obtain ⟨p, m, μ, e, Z, hZ, hm, hu, hi⟩ := exists_jordanForm u.val
  obtain ⟨z, rfl⟩ := hZ
  have hμ (k : Fin p) : μ k ∈ spectrum L u.val := by
    rw [← TauCeti.jordanIndex_pos_iff, hi]
    exact (hm k).trans_le (Finset.le_sup (f := m) (by simp))
  have hv : (z⁻¹ * u * z).val =
      Matrix.reindex e e (blockDiagonal' fun k ↦ TauCeti.jordanBlock (m k) (μ k)) := by
    rw [Units.val_mul, Units.val_mul, hu, coe_units_inv, mul_assoc, mul_assoc, mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp z.isUnit), mul_one, ← mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp z.isUnit), one_mul]
  refine ⟨z⁻¹ * u * z, isConj_iff.mpr ⟨z, by group⟩, fun i j ↦ ?_⟩
  rw [hv, Matrix.reindex_apply, submatrix_apply, blockDiagonal'_apply]
  split_ifs with h
  · rw [TauCeti.jordanBlock_apply]
    split_ifs
    · exact .inr (.inr (hμ _))
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · exact .inl rfl

/-- **An invertible matrix with eigenvalues in a subfield is conjugate to a matrix over the
subfield.** -/
theorem exists_isConj_map_of_spectrum_subset (f : K →+* L) {u : GL ι L}
    (hu : spectrum L u.val ⊆ Set.range f) :
    ∃ v : GL ι K, IsConj (GeneralLinearGroup.map f v) u := by
  obtain ⟨v, hv, h⟩ := exists_isConj_entries u
  have h' (i j) : ∃ a, f a = v.val i j := by
    rcases h i j with h | h | h
    · exact ⟨0, f.map_zero.trans h.symm⟩
    · exact ⟨1, f.map_one.trans h.symm⟩
    · exact hu h
  choose M hM using h'
  have hM' : (of M).map f = v.val := Matrix.ext hM
  have hd : IsUnit (of M).det := by
    have hv := (isUnit_iff_isUnit_det _).mp v.isUnit
    rw [← hM', ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
    exact (isUnit_map_iff f _).mp hv
  obtain ⟨w, hw⟩ := (isUnit_iff_isUnit_det _).mpr hd
  refine ⟨w, ?_⟩
  have : GeneralLinearGroup.map f w = v := Units.ext ((congrArg (·.map f) hw).trans hM')
  rwa [this]

/-- **The invertible matrices with eigenvalues in a fixed finite set form finitely many conjugacy
classes.** -/
theorem finite_conjClasses_of_spectrum_subset {S : Set L} (hS : S.Finite) :
    {c : ConjClasses (GL ι L) | ∃ u : GL ι L, spectrum L u.val ⊆ S ∧
      ConjClasses.mk u = c}.Finite := by
  have hF : {M : Matrix ι ι L | ∀ i j, M i j ∈ insert 0 (insert 1 S)}.Finite := by
    have := Set.Finite.pi' fun _ : ι ↦ Set.Finite.pi' fun _ : ι ↦ (hS.insert 1).insert 0
    exact this
  refine ((hF.preimage Units.val_injective.injOn).image ConjClasses.mk).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, h⟩ := exists_isConj_entries u
  exact ⟨v, fun i j ↦ Set.insert_subset_insert (Set.insert_subset_insert hu) (h i j),
    ConjClasses.mk_eq_mk_iff_isConj.mpr hv⟩

end Matrix.GeneralLinearGroup
