/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix

/-!
# Faithfulness of the representation of a multiplicative matrix

A multiplicative square matrix `Y` over a commutative Hopf algebra `H` over `k`, one whose entries
comultiply as `Δ Yᵢⱼ = ∑ₗ Yᵢₗ ⊗ Yₗⱼ` and counit to the identity matrix, makes the column space
`kⁿ` a comodule (`TauCeti.Comodule.matrixComodule`), that is, a representation of the affine group
`Spec H`. This representation is faithful if the entries of `Y` and their antipodes generate `H` as
an algebra.

## Main results

* `TauCeti.Comodule.isFaithful_matrixComodule`: the criterion.
-/

public section

namespace TauCeti.Comodule

universe u

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {ι : Type} [Fintype ι]

/-- **A generating multiplicative matrix gives a faithful representation.** If the entries of a
multiplicative matrix `Y` over `H` and their antipodes generate `H` as an algebra, then the
comodule `kⁿ` of `Y` is faithful. -/
theorem isFaithful_matrixComodule (Y : Matrix ι ι H)
    (hcomul : Y.map (Bialgebra.comulAlgHom k H) =
      Y.map (Algebra.TensorProduct.includeLeft (R := k) (S := k)) *
        Y.map (Algebra.TensorProduct.includeRight (R := k)))
    (hcounit : ∀ i j, Coalgebra.counit (R := k) (Y i j) =
      (Pi.basisFun k ι).repr ((Pi.basisFun k ι) j) i)
    (hgen : Algebra.adjoin k (Set.range (fun q : ι × ι ↦ Y q.1 q.2) ∪
      Set.range (fun q : ι × ι ↦ HopfAlgebra.antipode k (Y q.1 q.2))) = ⊤) :
    letI := matrixComodule k Y hcomul hcounit
    IsFaithful (k := k) (H := H) (V := ι → k) := by
  let _ := matrixComodule k Y hcomul hcounit
  have hY (i j : ι) : Y i j ∈ matrixCoefficientSubalgebra (R := k) (C := H) (M := ι → k) := by
    rw [← coefficientMatrix_matrixComodule k Y hcomul hcounit, coefficientMatrix_apply]
    exact matrixCoefficient_mem_subalgebra _ _
  refine (isFaithful_iff_matrixCoefficientSubalgebra_sup_antipode_eq_top
    ((Pi.basisFun k ι).reindex (Fintype.equivFin ι))).mpr (eq_top_iff.mpr ?_)
  rw [← hgen, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff,
    Set.range_subset_iff]
  exact ⟨fun q ↦ (le_sup_left : _ ≤ _ ⊔ Subalgebra.map _ _) (hY q.1 q.2),
    fun q ↦ (le_sup_right : _ ≤ matrixCoefficientSubalgebra ⊔ _)
      (Subalgebra.mem_map.mpr ⟨_, hY q.1 q.2, rfl⟩)⟩

end TauCeti.Comodule
