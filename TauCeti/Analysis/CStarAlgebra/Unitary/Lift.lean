/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Exponential
import TauCeti.Analysis.CStarAlgebra.Unitary.Connected
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Lifting unitaries of the identity component along surjections

Let `φ : A → B` be a surjective unital star homomorphism of unital C⋆-algebras. Every unitary of
`B` in the path component of `1` is the image of a unitary of `A` in the path component of `1`
(`Unitary.exists_map_eq_of_mem_pathComponentOne`). Indeed the path component of `1` consists of
the finite products of exponential unitaries `exp (i h)` of self-adjoint elements `h`
(`Unitary.mem_pathComponentOne_iff`); a self-adjoint element of `B` is the image of the real part
of any of its preimages, and `φ` commutes with exponential unitaries
(`selfAdjoint.map_expUnitary`).

Unitaries outside the path component of `1` need not lift: restriction `C(𝔻) → C(𝕋)` from the
closed disc to the circle is surjective, but the coordinate function `z` of `C(𝕋)` is not the
restriction of a unitary of `C(𝔻)`, since `z` has winding number one.

In particular a self-adjoint unitary lifts to a unitary
(`IsSelfAdjoint.exists_mem_unitary_map_eq`), because it lies in the path component of `1`
(`Unitary.joined_one_of_isSelfAdjoint`). Applied to the C⋆-algebras of matrices, a unitary matrix
over `B` in the path component of `1` is the entrywise image of a unitary matrix over `A`
(`Unitary.exists_mem_unitary_matrix_map_eq_of_mem_pathComponentOne`), and so is a self-adjoint
unitary matrix (`IsSelfAdjoint.exists_mem_unitary_matrix_map_eq`); this is the lifting step of
half-exactness of `K₀`. For every unitary matrix `u` over `B` the block-diagonal unitary
`diag(u, u⋆)` lifts (`Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks`), since it is the
product of the self-adjoint unitaries `[[0, u], [u⋆, 0]]` and `[[0, 1], [1, 0]]`; this is the
lifting step of the index map of `K`-theory. A unitary lift of `T X`, for a unitary matrix `X` over
`B` and a scalar matrix `T`, gives a unitary lift of `X`
(`Unitary.exists_mem_unitary_matrix_map_eq_of_map_eq_map_algebraMap_mul`).

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Lemma 2.1.7.
-/

public section

open Complex
open scoped ComplexStarModule CStarAlgebra

variable {A B F : Type*} [CStarAlgebra A] [CStarAlgebra B] [FunLike F A B]
  [AlgHomClass F ℂ A B] [StarHomClass F A B]

/-- **Unitaries of the identity component lift along surjections.** For a surjective unital star
homomorphism `φ : A → B` of C⋆-algebras, every unitary of `B` in the path component of `1` is the
image of a unitary of `A` in the path component of `1`. -/
theorem Unitary.exists_map_eq_of_mem_pathComponentOne (φ : F) (hφ : Function.Surjective φ)
    {u : unitary B} (hu : u ∈ pathComponent 1) :
    ∃ v : unitary A, v ∈ pathComponent 1 ∧ φ (v : A) = u := by
  -- Each self-adjoint element of `B` is the image of a self-adjoint element of `A`.
  have hlift (x : selfAdjoint B) : ∃ y : selfAdjoint A, φ (y : A) = x := by
    obtain ⟨a, ha⟩ := hφ x
    exact ⟨ℜ a, by rw [map_realPart, ha, x.property.coe_realPart]⟩
  choose s hs using hlift
  obtain ⟨l, rfl⟩ := Unitary.mem_pathComponentOne_iff.1 hu
  refine ⟨((l.map s).map selfAdjoint.expUnitary).prod,
    Unitary.mem_pathComponentOne_iff.2 ⟨_, rfl⟩, ?_⟩
  clear hu
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (⟨φ (s x), (s x).property.map φ⟩ : selfAdjoint B) = x := Subtype.ext (hs x)
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul, ih,
      selfAdjoint.map_expUnitary, hx]

/-- **Self-adjoint unitaries lift along surjections.** For a surjective unital star homomorphism
`φ : A → B` of C⋆-algebras, every self-adjoint unitary of `B` is the image of a unitary of `A`. -/
theorem IsSelfAdjoint.exists_mem_unitary_map_eq (φ : F) (hφ : Function.Surjective φ) {w : B}
    (hw : w ∈ unitary B) (hsa : IsSelfAdjoint w) : ∃ u ∈ unitary A, φ u = w := by
  obtain ⟨v, -, hv⟩ := Unitary.exists_map_eq_of_mem_pathComponentOne φ hφ
    (u := ⟨w, hw⟩) (Unitary.joined_one_of_isSelfAdjoint ⟨w, hw⟩ hsa)
  exact ⟨v, v.property, hv⟩

/-- **Unitary matrices of the identity component lift along surjections.** For a surjective unital
star homomorphism `φ : A → B` of C⋆-algebras, every unitary matrix over `B` in the path component
of `1` is the entrywise image of a unitary matrix over `A`. -/
theorem Unitary.exists_mem_unitary_matrix_map_eq_of_mem_pathComponentOne {n : Type*} [Fintype n]
    [DecidableEq n] (φ : F) (hφ : Function.Surjective φ) {w : unitary (Matrix n n B)}
    (hw : w ∈ pathComponent 1) : ∃ u ∈ unitary (Matrix n n A), u.map φ = w := by
  -- `CStarMatrix n n A` and `CStarMatrix n n B` are C⋆-algebras for the spectral orders.
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  -- Entrywise application of `φ`, as a unital star homomorphism of C⋆-algebras of matrices.
  let Φ : CStarMatrix n n A →⋆ₐ[ℂ] CStarMatrix n n B :=
    { CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.ofClass φ) with
      map_one' := Matrix.map_one _ (map_zero φ) (map_one φ)
      commutes' := fun r ↦ by
        ext i j
        simp [CStarMatrix.algebraMap_apply, apply_ite φ, AlgHomClass.commutes] }
  -- `Φ` applies `φ` to the entries, by definition of `CStarMatrix.mapₙₐ`.
  have hΦ (M : CStarMatrix n n A) :
      Φ M = CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm M).map φ) :=
    rfl
  have h1 : Matrix.toCStarMatrixUnitary (1 : unitary (Matrix n n B)) = 1 :=
    Subtype.ext (CStarMatrix.ofMatrix.symm.injective (by simp))
  obtain ⟨v, -, hv⟩ := Unitary.exists_map_eq_of_mem_pathComponentOne Φ
    (fun M ↦ ⟨M.map (Function.surjInv hφ), by
      ext i j
      simp [hΦ, Function.surjInv_eq hφ]⟩) (h1 ▸ hw.map Matrix.toCStarMatrixUnitary.continuous)
  exact ⟨CStarMatrix.ofMatrix.symm v, CStarMatrix.ofMatrix_symm_mem_unitary_iff.2 v.prop,
    CStarMatrix.ofMatrix.injective (by rw [← hΦ, hv, Matrix.coe_toCStarMatrixUnitary])⟩

/-- **Self-adjoint unitary matrices lift along surjections.** For a surjective unital star
homomorphism `φ : A → B` of C⋆-algebras, every self-adjoint unitary matrix over `B` is the
entrywise image of a unitary matrix over `A`. -/
theorem IsSelfAdjoint.exists_mem_unitary_matrix_map_eq {n : Type*} [Fintype n] [DecidableEq n]
    (φ : F) (hφ : Function.Surjective φ) {w : Matrix n n B} (hw : w ∈ unitary (Matrix n n B))
    (hsa : IsSelfAdjoint w) : ∃ u ∈ unitary (Matrix n n A), u.map φ = w := by
  refine Unitary.exists_mem_unitary_matrix_map_eq_of_mem_pathComponentOne φ hφ (w := ⟨w, hw⟩) ?_
  -- A self-adjoint unitary of the C⋆-algebra `CStarMatrix n n B` is joined to `1`.
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  have h1 : Matrix.toCStarMatrixUnitary.symm (1 : unitary (CStarMatrix n n B)) = 1 :=
    Subtype.ext (by simp)
  rw [mem_pathComponent_iff]
  have hsa' : IsSelfAdjoint (Matrix.toCStarMatrixUnitary ⟨w, hw⟩ : CStarMatrix n n B) := by
    rw [Matrix.coe_toCStarMatrixUnitary]
    exact CStarMatrix.isSelfAdjoint_ofMatrix_iff.2 hsa
  simpa [h1] using (Unitary.joined_one_of_isSelfAdjoint _ hsa').map
    Matrix.toCStarMatrixUnitary.symm.continuous

open Matrix in
/-- **`diag(u, u⋆)` lifts along surjections.** For a surjective unital star homomorphism
`φ : A → B` of C⋆-algebras and a unitary matrix `u` over `B`, which need not lift, the
block-diagonal unitary `diag(u, u⋆)` is the entrywise image of a unitary matrix over `A`: it is
the product of the self-adjoint unitaries `[[0, u], [u⋆, 0]]` and `[[0, 1], [1, 0]]`. -/
theorem Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks {n : Type*} [Fintype n]
    [DecidableEq n] (φ : F) (hφ : Function.Surjective φ) {u : Matrix n n B}
    (hu : u ∈ unitary (Matrix n n B)) :
    ∃ W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) A), W.map φ = fromBlocks u 0 0 (star u) := by
  have hSa : IsSelfAdjoint (fromBlocks 0 u (star u) 0) :=
    (isHermitian_zero.fromBlocks (star_eq_conjTranspose u).symm isHermitian_zero).isSelfAdjoint
  have hS : fromBlocks 0 u (star u) 0 ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) B) := by
    rw [Unitary.mem_iff, hSa.star_eq]
    simp [fromBlocks_multiply, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu,
      fromBlocks_one]
  obtain ⟨V, hV, hVS⟩ := hSa.exists_mem_unitary_matrix_map_eq φ hφ hS
  have hT : fromBlocks 0 1 1 0 ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) A) := by
    simp [Unitary.mem_iff, star_fromBlocks, fromBlocks_multiply, fromBlocks_one]
  refine ⟨V * fromBlocks 0 1 1 0, mul_mem hV hT, ?_⟩
  rw [Matrix.map_mul, hVS]
  simp [fromBlocks_map, fromBlocks_multiply, Matrix.map_one]

/-- **Removing a scalar factor from a unitary lift.** For a unital star homomorphism `φ : A → B`
of C⋆-algebras with `B` nontrivial, if a unitary matrix `b` over `A` lifts `T X` for a scalar
matrix `T` and a unitary matrix `X` over `B`, then `T` is unitary and the unitary `T⋆ b` lifts
`X`. -/
theorem Unitary.exists_mem_unitary_matrix_map_eq_of_map_eq_map_algebraMap_mul [Nontrivial B]
    {m : Type*} [Fintype m] [DecidableEq m] (φ : F) {X : Matrix m m B}
    (hX : X ∈ unitary (Matrix m m B)) {b : Matrix m m A} (hb : b ∈ unitary (Matrix m m A))
    {T : Matrix m m ℂ} (hbT : b.map φ = T.map (algebraMap ℂ B) * X) :
    ∃ a ∈ unitary (Matrix m m A), a.map φ = X := by
  -- `T` is unitary, since `T.map algebraMap = φ(b) X⋆` is.
  have hT : T ∈ unitary (Matrix m m ℂ) := by
    rw [← Matrix.map_mem_unitary_iff (algebraMap ℂ B).injective algebraMap_star_comm]
    have h' : T.map (algebraMap ℂ B) = b.map φ * star X := by
      rw [hbT, Matrix.mul_assoc, Unitary.mul_star_self_of_mem hX, Matrix.mul_one]
    rw [h']
    exact mul_mem (Matrix.map_mem_unitary (φ : A →+* B) (map_star φ) hb) (Unitary.star_mem hX)
  refine ⟨(star T).map (algebraMap ℂ A) * b,
    mul_mem (Matrix.map_mem_unitary _ algebraMap_star_comm (Unitary.star_mem hT)) hb, ?_⟩
  have hφT : ((star T).map (algebraMap ℂ A)).map φ = (star T).map (algebraMap ℂ B) :=
    Matrix.map_map_algebraMap (AlgHom.ofClass φ) _
  rw [Matrix.map_mul, hφT, hbT, ← Matrix.mul_assoc,
    ← Matrix.map_mul, Unitary.star_mul_self_of_mem hT, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]
