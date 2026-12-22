/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit

/-!
# Families of matrix units in a C⋆-algebra

A family of matrix units in a star algebra `K`, indexed by a possibly infinite type `κ`, is a
family `e : κ → κ → K` with `e i j * e j k = e i k`, `e i j * e k l = 0` for `j ≠ k`, and
`star (e i j) = e j i` (`TauCeti.IsMatrixUnitFamily`). The rank-one operators `bᵢ ⊗ bⱼ*` of a
Hilbert basis are such a family in the compact operators, with dense linear span.

For a finite type `n` and an embedding `v : n ↪ κ`, the family gives a star homomorphism
`M_n(ℂ) → K` and, after tensoring with a C⋆-algebra `A`, a star homomorphism `M_n(A) → A ⊗min K`
(`TauCeti.IsMatrixUnitFamily.tensorHom`) sending the matrix with the single entry `a` in position
`(i, j)` to `a ⊗ e (v i) (v j)`. It is injective when the diagonal matrix units are nonzero. When
the span of the matrix units is dense in `K`, the ranges of these homomorphisms for the finite
subsets of `κ` form an increasing family with dense union
(`TauCeti.IsMatrixUnitFamily.dense_iUnion_range_tensorHom`), so `A ⊗min K` is the limit of the
matrix algebras `M_F(A)` over the finite subsets `F` of `κ`.
-/

public section

noncomputable section

open TensorProduct
open scoped ComplexOrder

namespace TauCeti

/-- A family of matrix units in a star algebra, indexed by a possibly infinite type. -/
structure IsMatrixUnitFamily {κ K : Type*} [Mul K] [Zero K] [Star K] (e : κ → κ → K) :
    Prop where
  /-- Matrix units with matching inner indices multiply to a matrix unit. -/
  mul_same (i j k : κ) : e i j * e j k = e i k
  /-- Matrix units with distinct inner indices multiply to zero. -/
  mul_of_ne (i : κ) {j k : κ} (l : κ) (h : j ≠ k) : e i j * e k l = 0
  /-- The star of a matrix unit swaps its indices. -/
  star_eq (i j : κ) : star (e i j) = e j i

namespace IsMatrixUnitFamily

section Star

variable {κ K : Type*} [NonUnitalSemiring K] [StarRing K] {e : κ → κ → K}

/-- The diagonal matrix units are projections. -/
theorem isStarProjection (he : IsMatrixUnitFamily e) (i : κ) : IsStarProjection (e i i) :=
  ⟨he.mul_same i i i, he.star_eq i i⟩

/-- A subfamily of a family of matrix units is a family of matrix units. -/
theorem comp (he : IsMatrixUnitFamily e) {n : Type*} (v : n ↪ κ) :
    IsMatrixUnitFamily fun i j ↦ e (v i) (v j) where
  mul_same _ _ _ := he.mul_same _ _ _
  mul_of_ne _ _ _ _ h := he.mul_of_ne _ _ (v.injective.ne h)
  star_eq _ _ := he.star_eq _ _

variable {n : Type*} [Fintype n] [DecidableEq n] [Module ℂ K] [IsScalarTower ℂ K K]
  [SMulCommClass ℂ K K] [StarModule ℂ K]

/-- The star homomorphism `M_n(ℂ) → K` given by a finite family of matrix units, sending `M` to
`∑ i j, M i j • e i j`. -/
def matrixHom {e : n → n → K} (he : IsMatrixUnitFamily e) : CStarMatrix n n ℂ →⋆ₙₐ[ℂ] K where
  toFun M := ∑ i, ∑ j, M i j • e i j
  map_smul' c M := by simp [Finset.smul_sum, smul_smul]
  map_zero' := by simp
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' M N := by
    have h (i j k l : n) : (M i j • e i j) * (N k l • e k l) =
        if j = k then (M i j * N k l) • e i l else 0 := by
      split_ifs with hjk
      · rw [hjk, smul_mul_smul_comm, he.mul_same]
      · rw [smul_mul_smul_comm, he.mul_of_ne _ _ hjk, smul_zero]
    simp only [Finset.sum_mul, Finset.mul_sum, h, CStarMatrix.mul_apply, Finset.sum_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  map_star' M := by
    simp only [star_sum, star_smul, he.star_eq, CStarMatrix.star_apply]
    exact Finset.sum_comm

theorem matrixHom_apply {e : n → n → K} (he : IsMatrixUnitFamily e) (M : CStarMatrix n n ℂ) :
    he.matrixHom M = ∑ i, ∑ j, M i j • e i j :=
  (rfl)

/-- The homomorphism of a family of matrix units sends the standard matrix units to the family. -/
@[simp]
theorem matrixHom_matrixUnit {e : n → n → K} (he : IsMatrixUnitFamily e) (i j : n) :
    he.matrixHom (CStarMatrix.matrixUnit i j) = e i j := by
  rw [matrixHom_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The homomorphism of a family of matrix units with nonzero diagonal members is injective. -/
theorem matrixHom_injective {e : n → n → K} (he : IsMatrixUnitFamily e) (h0 : ∀ i, e i i ≠ 0) :
    Function.Injective he.matrixHom := by
  refine (injective_iff_map_eq_zero _).2 fun M hM ↦ CStarMatrix.ext fun i j ↦ ?_
  have h : e i i * he.matrixHom M * e j i = M i j • e i i := by
    rw [matrixHom_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_same]
    · intro k _ hk
      rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_of_ne _ _ hk, smul_zero]
    · simp
    · intro k _ hk
      simp [Finset.mul_sum, mul_smul_comm, he.mul_of_ne _ _ hk.symm]
    · simp
  rw [hM, mul_zero, zero_mul, eq_comm, smul_eq_zero] at h
  exact h.resolve_right (h0 i)

end Star

section Tensor

open CStarTensorProduct MinTensorProduct

variable {κ K : Type*} [NonUnitalCStarAlgebra K] {e : κ → κ → K}
  (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The star homomorphism `M_n(A) → A ⊗min K` given by a family of matrix units in `K` and an
embedding of the finite index type `n`, sending the matrix with the single entry `a` in position
`(i, j)` to `a ⊗ e (v i) (v j)`. -/
def tensorHom (he : IsMatrixUnitFamily e) (v : n ↪ κ) :
    CStarMatrix n n A →⋆ₙₐ[ℂ] MinTensorProduct A K :=
  (map (.id ℂ A) (he.comp v).matrixHom).comp <|
    (commHom (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))).comp
      (cstarMatrixEquiv n A).symm.toNonUnitalStarAlgHom

variable {A}

@[simp]
theorem tensorHom_single (he : IsMatrixUnitFamily e) (v : n ↪ κ) (i j : n) (a : A) :
    he.tensorHom A v (CStarMatrix.ofMatrix (Matrix.single i j a)) =
      of (minCStarTensorNorm A K) (a ⊗ₜ e (v i) (v j)) := by
  have h : (cstarMatrixEquiv n A).symm (CStarMatrix.ofMatrix (Matrix.single i j a)) =
      of (minCStarTensorNorm (CStarMatrix n n ℂ) A) (CStarMatrix.matrixUnit i j ⊗ₜ a) := by
    rw [StarAlgEquiv.symm_apply_eq, cstarMatrixEquiv_of]
    ext k l
    rw [cstarMatrixTensorEquiv_apply_tmul, CStarMatrix.matrixUnit_apply, ite_smul, one_smul,
      zero_smul]
    exact Matrix.single_apply ..
  simp [tensorHom, h]

/-- The homomorphism `M_n(A) → A ⊗min K` of a family of matrix units with nonzero diagonal members
is injective. -/
theorem tensorHom_injective (he : IsMatrixUnitFamily e) (h0 : ∀ i, e i i ≠ 0) (v : n ↪ κ) :
    Function.Injective (he.tensorHom A v) := by
  have h₁ := map_injective_right (A := A) ((he.comp v).matrixHom_injective fun i ↦ h0 (v i))
  have h₂ : Function.Injective
      (commHom (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))) :=
    Function.LeftInverse.injective (commHom_commHom _ minCStarTensorNorm_comm)
  exact h₁.comp (h₂.comp (cstarMatrixEquiv n A).symm.injective)

/-- Enlarging the finite index set enlarges the range of `M_n(A) → A ⊗min K`. -/
theorem range_tensorHom_subset (he : IsMatrixUnitFamily e) {m : Type*} [Fintype m]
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
theorem dense_iUnion_range_tensorHom (he : IsMatrixUnitFamily e)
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

end IsMatrixUnitFamily

end TauCeti

/-! ### The standard matrix units -/

namespace CStarMatrix

open TauCeti CStarTensorProduct MinTensorProduct

variable (n : Type*) [DecidableEq n]

/-- The standard matrix units of `M_n(ℂ)` are a family of matrix units. -/
theorem isMatrixUnitFamily_matrixUnit [Fintype n] :
    IsMatrixUnitFamily (matrixUnit : n → n → CStarMatrix n n ℂ) where
  mul_same := matrixUnit_mul_matrixUnit
  mul_of_ne i _ _ l h := matrixUnit_mul_matrixUnit_of_ne i l h
  star_eq := star_matrixUnit

variable {n}

theorem matrixUnit_self_ne_zero (i : n) : (matrixUnit i i : CStarMatrix n n ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) <| by simpa using congr_fun₂ h i i

/-- Every matrix is the sum of its multiples of the standard matrix units. -/
private theorem eq_sum_smul_matrixUnit [Fintype n] (M : CStarMatrix n n ℂ) :
    M = ∑ i, ∑ j, M i j • matrixUnit i j := by
  conv_lhs => rw [eq_sum_smul_ofMatrix_single_one M]
  simp only [← ofMatrix_symm_matrixUnit, Equiv.apply_symm_apply]

/-- The standard matrix units span a dense subspace of `M_n(ℂ)`. -/
theorem dense_span_range_matrixUnit [Finite n] : Dense (Submodule.span ℂ
    (Set.range (Function.uncurry (matrixUnit : n → n → CStarMatrix n n ℂ))) :
      Set (CStarMatrix n n ℂ)) := by
  have := Fintype.ofFinite n
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun M ↦ subset_closure ?_)
  rw [SetLike.mem_coe, eq_sum_smul_matrixUnit M]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- For the standard matrix units of `M_n(ℂ)`, `TauCeti.IsMatrixUnitFamily.tensorHom` is the
isomorphism `M_n(A) ≅ A ⊗min M_n(ℂ)`. -/
theorem tensorHom_matrixUnit_bijective [Fintype n] {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective ((isMatrixUnitFamily_matrixUnit n).tensorHom A (.refl n)) := by
  have h : ((isMatrixUnitFamily_matrixUnit n).comp (.refl n)).matrixHom = .id ℂ _ :=
    NonUnitalStarAlgHom.ext fun M ↦ (eq_sum_smul_matrixUnit M).symm
  have h' : Function.Bijective (commHom
      (minCStarTensorNorm_comm (A := CStarMatrix n n ℂ) (B := A))) :=
    Function.bijective_iff_has_inverse.2 ⟨commHom minCStarTensorNorm_comm,
      commHom_commHom _ _, commHom_commHom _ _⟩
  rw [IsMatrixUnitFamily.tensorHom, h, MinTensorProduct.map_id]
  exact h'.comp (cstarMatrixEquiv n A).symm.bijective

end CStarMatrix
