/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Family

/-!
# Families of matrix units and the minimal tensor product

Let `e : κ → κ → K` be a family of matrix units in a C⋆-algebra `K`
(`TauCeti.IsStarMatrixUnits`), for instance the rank-one operators `bᵢ ⊗ bⱼ*` of a Hilbert basis
in the compact operators. For a finite type `n`, an embedding `v : n ↪ κ` and a C⋆-algebra `A`,
tensoring the homomorphism `M_n(ℂ) → K` of the family with `A` gives a star homomorphism
`M_n(A) → A ⊗min K` (`TauCeti.IsStarMatrixUnits.tensorHom`) sending the matrix with the single
entry `a` in position `(i, j)` to `a ⊗ e (v i) (v j)`. On the corner `a ↦ a eᵢᵢ` it is the corner
embedding `a ↦ a ⊗ e (v i) (v i)`
(`TauCeti.IsStarMatrixUnits.tensorHom_comp_singleNonUnitalStarAlgHom`). It is injective when the
diagonal matrix units are nonzero. When the span of the matrix units is dense in `K`, the ranges of
these homomorphisms for the finite subsets of `κ` form an increasing family with dense union
(`TauCeti.IsStarMatrixUnits.dense_iUnion_range_tensorHom`), so `A ⊗min K` is the limit of the
matrix algebras `M_F(A)` over the finite subsets `F` of `κ`. For the standard matrix units of
`M_n(ℂ)` it is the isomorphism `M_n(A) ≅ A ⊗min M_n(ℂ)`
(`CStarMatrix.tensorHom_matrixUnit_bijective`).
-/
public section

noncomputable section

open TensorProduct
open scoped ComplexOrder

namespace TauCeti

namespace IsStarMatrixUnits

section Tensor

open CStarTensorProduct MinTensorProduct

variable {κ K : Type*} [NonUnitalCStarAlgebra K] {e : κ → κ → K}
  (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The star homomorphism `M_n(A) → A ⊗min K` given by a family of matrix units in `K` and an
embedding of the finite index type `n`, sending the matrix with the single entry `a` in position
`(i, j)` to `a ⊗ e (v i) (v j)`. -/
def tensorHom (he : IsStarMatrixUnits e) (v : n ↪ κ) :
    CStarMatrix n n A →⋆ₙₐ[ℂ] MinTensorProduct A K :=
  (map (.id ℂ A) (((he.comp v).matrixHom ℂ).comp
      CStarMatrix.ofMatrixStarAlgEquiv.symm.toNonUnitalStarAlgHom)).comp <|
    (commHom (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))).comp
      (cstarMatrixEquiv n A).symm.toNonUnitalStarAlgHom

variable {A}

@[simp]
theorem tensorHom_single (he : IsStarMatrixUnits e) (v : n ↪ κ) (i j : n) (a : A) :
    he.tensorHom A v (CStarMatrix.ofMatrix (Matrix.single i j a)) =
      of (minCStarTensorNorm A K) (a ⊗ₜ e (v i) (v j)) := by
  have h : (cstarMatrixEquiv n A).symm (CStarMatrix.ofMatrix (Matrix.single i j a)) =
      of (minCStarTensorNorm (CStarMatrix n n ℂ) A) (CStarMatrix.matrixUnit i j ⊗ₜ a) := by
    rw [StarAlgEquiv.symm_apply_eq, cstarMatrixEquiv_of]
    ext k l
    rw [cstarMatrixTensorEquiv_apply_tmul, CStarMatrix.matrixUnit_apply, ite_smul, one_smul,
      zero_smul, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  simp [tensorHom, h, CStarMatrix.matrixUnit_eq_ofMatrixStarAlgEquiv]

/-- On the corner `a ↦ a eᵢᵢ` of `M_n(A)`, the homomorphism `M_n(A) → A ⊗min K` of a family of
matrix units is the corner embedding `a ↦ a ⊗ e (v i) (v i)`. -/
theorem tensorHom_comp_singleNonUnitalStarAlgHom (he : IsStarMatrixUnits e) (v : n ↪ κ)
    (i : n) :
    (he.tensorHom A v).comp (CStarMatrix.singleNonUnitalStarAlgHom A i) =
      tmulProjection (he.isStarProjection (v i)) := by
  refine NonUnitalStarAlgHom.ext fun a ↦ ?_
  rw [NonUnitalStarAlgHom.comp_apply, CStarMatrix.singleNonUnitalStarAlgHom_apply,
    tmulProjection_apply]
  exact he.tensorHom_single v i i a

/-- The homomorphism `M_n(A) → A ⊗min K` of a family of matrix units with nonzero diagonal members
is injective. -/
theorem tensorHom_injective (he : IsStarMatrixUnits e) (h0 : ∀ i, e i i ≠ 0) (v : n ↪ κ) :
    Function.Injective (he.tensorHom A v) := by
  have h₁ := map_injective_right (A := A)
    (ψ := ((he.comp v).matrixHom ℂ).comp
      CStarMatrix.ofMatrixStarAlgEquiv.symm.toNonUnitalStarAlgHom)
    (((he.comp v).matrixHom_injective fun i _ hc ↦
      (smul_eq_zero.1 hc).resolve_right (h0 (v i))).comp
        CStarMatrix.ofMatrixStarAlgEquiv.symm.injective)
  have h₂ : Function.Injective
      (commHom (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))) :=
    Function.LeftInverse.injective (commHom_commHom _ minCStarTensorNorm_comm)
  exact h₁.comp (h₂.comp (cstarMatrixEquiv n A).symm.injective)

/-- Enlarging the finite index set enlarges the range of `M_n(A) → A ⊗min K`. -/
theorem range_tensorHom_subset (he : IsStarMatrixUnits e) {m : Type*} [Fintype m]
    [DecidableEq m] {v : n ↪ κ} {w : m ↪ κ} (h : Set.range v ⊆ Set.range w) :
    Set.range (he.tensorHom A v) ⊆ Set.range (he.tensorHom A w) := by
  rintro _ ⟨M, rfl⟩
  rw [CStarMatrix.eq_sum_ofMatrix_single M, map_sum]
  refine sum_mem (S := NonUnitalStarAlgHom.range (he.tensorHom A w)) fun i _ ↦ ?_
  rw [map_sum]
  refine sum_mem (S := NonUnitalStarAlgHom.range (he.tensorHom A w)) fun j _ ↦ ?_
  obtain ⟨i', hi⟩ := h ⟨i, rfl⟩
  obtain ⟨j', hj⟩ := h ⟨j, rfl⟩
  exact ⟨CStarMatrix.ofMatrix (Matrix.single i' j' (M i j)), by
    refine (he.tensorHom_single w ..).trans ?_
    rw [hi, hj]
    exact (he.tensorHom_single v ..).symm⟩

/-- **Matrix units exhaust the tensor product.** If the span of the matrix units is dense in `K`,
the ranges of the homomorphisms `M_F(A) → A ⊗min K` for the finite subsets `F` of a cofinal family
have dense union. -/
theorem dense_iUnion_range_tensorHom (he : IsStarMatrixUnits e)
    (hd : Dense (Submodule.span ℂ (Set.range (Function.uncurry e)) : Set K))
    [DecidableEq κ] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {s : ι → Finset κ}
    (hs : Monotone s) (hcof : ∀ F, ∃ i, F ⊆ s i) :
    Dense (⋃ i, Set.range (he.tensorHom A (.subtype (· ∈ s i)))) := by
  let R (i : ι) : Submodule ℂ (MinTensorProduct A K) :=
    (NonUnitalStarAlgHom.range (he.tensorHom A (.subtype (· ∈ s i)))).toSubmodule
  have hR : Monotone R := fun i j h ↦ he.range_tensorHom_subset <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, hs h x.property⟩, rfl⟩
  have hU : (⋃ i, Set.range (he.tensorHom A (.subtype (· ∈ s i)))) =
      ((⨆ i, R i : Submodule ℂ _) : Set (MinTensorProduct A K)) :=
    (Submodule.coe_iSup_of_directed R hR.directed_le).symm
  rw [hU, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  rintro u -
  refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le (.id ℂ _)
    (Submodule.isClosed_topologicalClosure _) (s := Set.univ) (by simp) hd ?_ u
  rintro a - _ ⟨⟨i, j⟩, rfl⟩
  refine Submodule.le_topologicalClosure _ ?_
  obtain ⟨k, hk⟩ := hcof {i, j}
  refine Submodule.mem_iSup_of_mem k ⟨CStarMatrix.ofMatrix
    (Matrix.single ⟨i, hk (by simp)⟩ ⟨j, hk (by simp)⟩ a), ?_⟩
  exact he.tensorHom_single ..

end Tensor

end IsStarMatrixUnits

end TauCeti

/-! ### The standard matrix units -/

namespace CStarMatrix

open TauCeti CStarTensorProduct MinTensorProduct

variable {n : Type*} [DecidableEq n]

/-- For the standard matrix units of `M_n(ℂ)`, `TauCeti.IsStarMatrixUnits.tensorHom` is the
isomorphism `M_n(A) ≅ A ⊗min M_n(ℂ)`. -/
theorem tensorHom_matrixUnit_bijective [Fintype n] {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective ((isStarMatrixUnits_matrixUnit n).tensorHom A (.refl n)) := by
  have h : (((isStarMatrixUnits_matrixUnit n).comp (.refl n)).matrixHom ℂ).comp
      ofMatrixStarAlgEquiv.symm.toNonUnitalStarAlgHom = .id ℂ _ :=
    NonUnitalStarAlgHom.ext fun M ↦ by
      refine (IsStarMatrixUnits.matrixHom_apply _ (ofMatrix.symm M)).trans
        (.trans ?_ (eq_sum_smul_ofMatrix_single_one M).symm)
      simp only [Function.Embedding.refl_apply, ofMatrix_symm_apply, ← ofMatrix_symm_matrixUnit,
        Equiv.apply_symm_apply]
  have h' : Function.Bijective (commHom
      (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))) :=
    Function.bijective_iff_has_inverse.2 ⟨commHom minCStarTensorNorm_comm,
      commHom_commHom _ _, commHom_commHom _ _⟩
  rw [IsStarMatrixUnits.tensorHom, h, MinTensorProduct.map_id]
  exact h'.comp (cstarMatrixEquiv n A).symm.bijective

end CStarMatrix
