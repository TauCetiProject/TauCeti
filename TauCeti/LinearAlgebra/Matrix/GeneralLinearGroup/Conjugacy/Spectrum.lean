/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Algebra.Group.Conj
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Descent
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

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

The Jordan form also shows that a square matrix with eigenvalues in a subfield `k` of `L` is
conjugate to a matrix over `k`. If `k` is algebraically closed, this applies to each matrix that is
conjugate to its `q`-th power, for `q ≠ 1`.

## Main declarations

* `Set.Finite.conjClasses_matrix_of_spectrum_subset`: finitely many classes of matrices.
* `Set.Finite.conjClasses_generalLinearGroup_of_spectrum_subset`: finitely many classes in the
  general linear group.
* `Matrix.exists_isConj_map_of_spectrum_subset_range`: a matrix over an algebraically closed field
  with eigenvalues in a subfield is conjugate to a matrix over this subfield.
* `Matrix.exists_isConj_map_of_mul_mul_inv_eq_pow`: for `q ≠ 1`, a matrix that is conjugate to its
  `q`-th power is conjugate to a matrix over each algebraically closed subfield.
* `Matrix.GeneralLinearGroup.exists_isConj_map_of_spectrum_subset_range`,
  `Matrix.GeneralLinearGroup.exists_isConj_map_of_mul_mul_inv_eq_pow`: the same in the general
  linear group.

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

namespace Matrix

/-- **Rational representatives of similarity classes.** A square matrix over an algebraically closed
extension `L` of a field `k` is conjugate to a matrix over `k` if its eigenvalues are in `k`. -/
theorem exists_isConj_map_of_spectrum_subset_range {ι k L : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] [Field L] [IsAlgClosed L] [Algebra k L] (A : Matrix ι ι L)
    (hA : spectrum L A ⊆ Set.range (algebraMap k L)) :
    ∃ C : Matrix ι ι k, IsConj (C.map (algebraMap k L)) A := by
  obtain ⟨B, hB, h⟩ := exists_isConj_forall_mem_insert_spectrum A
  have hr : insert 0 (insert 1 (spectrum L A)) ⊆ Set.range (algebraMap k L) :=
    Set.insert_subset ⟨0, map_zero _⟩ (Set.insert_subset ⟨1, map_one _⟩ hA)
  choose C hC using fun i j ↦ hr (h i j)
  obtain rfl : (of C).map (algebraMap k L) = B := by ext i j; exact hC i j
  exact ⟨of C, hB⟩

/-- The case of an algebraically closed field `L` in `exists_isConj_map_of_mul_mul_inv_eq_pow`. -/
private theorem exists_isConj_map_of_mul_mul_inv_eq_pow_of_isAlgClosed {ι k L : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] [IsAlgClosed k] [Field L] [IsAlgClosed L] [Algebra k L] {q : ℕ}
    (hq : q ≠ 1) {g : GL ι L} {A : Matrix ι ι L} (h : g.val * A * (g⁻¹).val = A ^ q) :
    ∃ C : Matrix ι ι k, IsConj (C.map (algebraMap k L)) A := by
  refine exists_isConj_map_of_spectrum_subset_range A fun μ hμ ↦ ?_
  have hgA : A * (g⁻¹).val = (g⁻¹).val * A ^ q := by
    rw [← h, mul_assoc, Units.inv_mul_cancel_left]
  have hmul : A.mulVecLin * (g⁻¹).val.mulVecLin = (g⁻¹).val.mulVecLin * A.mulVecLin ^ q := by
    simpa only [mulVecLin_mul, mulVecLin_pow, ← Module.End.mul_eq_comp] using
      congrArg mulVecLin hgA
  have hinj : Function.Injective (g⁻¹).val.mulVecLin :=
    Matrix.mulVec_injective_of_isUnit (g⁻¹).isUnit
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨i, hi, hpow⟩ := hμ.exists_pow_pow_eq_self_of_mul_eq_mul_pow hmul hinj
  have hqi : q ^ i ≠ 1 := fun h ↦ hq ((Nat.pow_eq_one.mp h).resolve_right (by grind))
  rw [← RingHom.coe_range, SetLike.mem_coe, ← TauCeti.IsAlgClosed.isIntegral_iff_mem_range]
  exact TauCeti.isIntegral_of_pow_eq_self hqi hpow

/-- Let `L` be an extension of an algebraically closed field `k`, and `q ≠ 1`. A square matrix over
`L` that is conjugate to its `q`-th power is conjugate to a matrix over `k`: each of its eigenvalues
`μ` satisfies `μ ^ q ^ i = μ` for some `i ≥ 1`, so it is algebraic over `k`. For `q = 1` this fails
for the scalar matrices that are not over `k`. -/
theorem exists_isConj_map_of_mul_mul_inv_eq_pow {ι k L : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {q : ℕ}
    (hq : q ≠ 1) {g : GL ι L} {A : Matrix ι ι L} (h : g.val * A * (g⁻¹).val = A ^ q) :
    ∃ C : Matrix ι ι k, IsConj (C.map (algebraMap k L)) A := by
  let f := (algebraMap L (AlgebraicClosure L)).mapMatrix (m := ι)
  obtain ⟨C, P, hP⟩ := exists_isConj_map_of_mul_mul_inv_eq_pow_of_isAlgClosed (k := k) hq
    (g := Units.map f g) (A := f A) (by
      simpa only [map_mul, map_pow, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass] using
        congrArg f h)
  obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_mul_of_map (k' := AlgebraicClosure L)
    (A := C.map (algebraMap k L)) (B := A) ⟨P, by
      simpa only [f, RingHom.mapMatrix_apply, map_map, ← RingHom.coe_comp,
        ← IsScalarTower.algebraMap_eq] using hP.eq⟩
  exact ⟨C, Q, hQ⟩

namespace GeneralLinearGroup

/-- An invertible matrix over an algebraically closed extension `L` of a field `k` is conjugate to
an invertible matrix over `k` if its eigenvalues are in `k`. This is
`Matrix.exists_isConj_map_of_spectrum_subset_range` in the general linear group. -/
theorem exists_isConj_map_of_spectrum_subset_range {ι k L : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] [Field L] [IsAlgClosed L] [Algebra k L] (u : GL ι L)
    (hu : spectrum L u.val ⊆ Set.range (algebraMap k L)) :
    ∃ v : GL ι k, IsConj (v.map (algebraMap k L)) u :=
  exists_isConj_map_iff.mpr (Matrix.exists_isConj_map_of_spectrum_subset_range u.val hu)

/-- For an extension `L` of an algebraically closed field `k` and `q ≠ 1`, an invertible matrix over
`L` that is conjugate to its `q`-th power is conjugate to an invertible matrix over `k`. This is
`Matrix.exists_isConj_map_of_mul_mul_inv_eq_pow` in the general linear group. -/
theorem exists_isConj_map_of_mul_mul_inv_eq_pow {ι k L : Type*} [Fintype ι]
    [DecidableEq ι] [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {q : ℕ}
    (hq : q ≠ 1) {g u : GL ι L} (h : g * u * g⁻¹ = u ^ q) :
    ∃ v : GL ι k, IsConj (v.map (algebraMap k L)) u :=
  exists_isConj_map_iff.mpr <| Matrix.exists_isConj_map_of_mul_mul_inv_eq_pow hq (g := g) <| by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val h

end GeneralLinearGroup

end Matrix
