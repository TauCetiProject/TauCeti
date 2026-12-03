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
import TauCeti.Analysis.CStarAlgebra.Unitary.Connected

/-!
# Lifting unitaries of the identity component along surjections

Let `φ : A → B` be a surjective unital star homomorphism of unital C⋆-algebras. Every unitary of
`B` in the path component of `1` is the image of a unitary of `A` in the path component of `1`
(`Unitary.exists_map_eq_of_mem_pathComponent_one`). Indeed the path component of `1` consists of
the finite products of exponential unitaries `exp (i h)` of self-adjoint elements `h`
(`Unitary.mem_pathComponentOne_iff`); a self-adjoint element of `B` is the image of the real part
of any of its preimages, and `φ` commutes with exponential unitaries
(`selfAdjoint.map_expUnitary`).

Unitaries outside the path component of `1` need not lift: restriction `C(𝔻) → C(𝕋)` from the
closed disc to the circle is surjective, but the coordinate function `z` of `C(𝕋)` is not the
restriction of a unitary of `C(𝔻)`, since `z` has winding number one.

In particular a self-adjoint unitary lifts to a unitary
(`IsSelfAdjoint.exists_mem_unitary_map_eq`), because it lies in the path component of `1`
(`Unitary.joined_one_of_isSelfAdjoint`). Applied to the C⋆-algebras of matrices, a self-adjoint
unitary matrix over `B` is the entrywise image of a unitary matrix over `A`
(`IsSelfAdjoint.exists_mem_unitary_matrix_map_eq`); this is the lifting step of half-exactness of
`K₀`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Lemma 2.1.7.
-/

public section

open NormedSpace Complex
open scoped ComplexStarModule CStarAlgebra

variable {A B F : Type*} [CStarAlgebra A] [CStarAlgebra B] [FunLike F A B]
  [AlgHomClass F ℂ A B] [StarHomClass F A B]

/-- A unital star homomorphism of C⋆-algebras commutes with exponential unitaries:
`φ (exp (i h)) = exp (i φ(h))`. -/
theorem selfAdjoint.map_expUnitary (φ : F) (h : selfAdjoint A) :
    φ (selfAdjoint.expUnitary h : A) =
      (selfAdjoint.expUnitary ⟨φ h, h.property.map φ⟩ : B) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe, map_exp φ (map_continuous φ),
    map_smul]

/-- **Unitaries of the identity component lift along surjections.** For a surjective unital star
homomorphism `φ : A → B` of C⋆-algebras, every unitary of `B` in the path component of `1` is the
image of a unitary of `A` in the path component of `1`. -/
theorem Unitary.exists_map_eq_of_mem_pathComponent_one (φ : F) (hφ : Function.Surjective φ)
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
  obtain ⟨v, -, hv⟩ := Unitary.exists_map_eq_of_mem_pathComponent_one φ hφ
    (u := ⟨w, hw⟩) (Unitary.joined_one_of_isSelfAdjoint ⟨w, hw⟩ hsa)
  exact ⟨v, v.property, hv⟩

/-- **Self-adjoint unitary matrices lift along surjections.** For a surjective unital star
homomorphism `φ : A → B` of C⋆-algebras, every self-adjoint unitary matrix over `B` is the
entrywise image of a unitary matrix over `A`. -/
theorem IsSelfAdjoint.exists_mem_unitary_matrix_map_eq {n : Type*} [Fintype n] [DecidableEq n]
    (φ : F) (hφ : Function.Surjective φ) {w : Matrix n n B} (hw : w ∈ unitary (Matrix n n B))
    (hsa : IsSelfAdjoint w) : ∃ u ∈ unitary (Matrix n n A), u.map φ = w := by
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
  obtain ⟨u, hu, hΦu⟩ := IsSelfAdjoint.exists_mem_unitary_map_eq Φ
    (fun M ↦ ⟨M.map (Function.surjInv hφ), by
      ext i j
      simp [hΦ, Function.surjInv_eq hφ]⟩)
    (CStarMatrix.ofMatrix_mem_unitary_iff.2 hw) (CStarMatrix.isSelfAdjoint_ofMatrix_iff.2 hsa)
  exact ⟨CStarMatrix.ofMatrix.symm u, CStarMatrix.ofMatrix_symm_mem_unitary_iff.2 hu,
    CStarMatrix.ofMatrix.injective (by rw [← hΦ, hΦu])⟩
