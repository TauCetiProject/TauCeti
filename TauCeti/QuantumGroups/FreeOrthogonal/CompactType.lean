/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
public import TauCeti.QuantumGroups.FreeOrthogonal.Star
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Coefficients

/-!
# Compact type of the free orthogonal Hopf star algebra

The entries of the fundamental matrix generate the entire algebra: the conjugate matrix
is a scalar-matrix conjugate of the fundamental one. Its unitary coefficients therefore
span the core under tensor products, and the core has a positive Haar functional.

The argument uses Neshveyev and Tuset, *Compact Quantum Groups and Their Representation
Categories*, Theorem 1.6.6, through the existing compact-type criterion, as in
`TauCeti.OqSL2.span_unitaryCoefficientSet_eq_top`.
-/

public section

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)

/-- The fundamental right comodule on column vectors. Its matrix in the coordinate basis
is computed by `Comodule.coefficientMatrix_matrixComodule`. -/
@[instance_reducible]
noncomputable def fundamentalComodule : Comodule ℂ (FreeOrthogonalAlgebra F) (n → ℂ) :=
  Comodule.matrixComodule ℂ (fundamentalMatrix F) (map_comulAlgHom_fundamentalMatrix F)
    (Comodule.counit_basisFun_of_map_counit ℂ _ (map_counitAlgHom_fundamentalMatrix F))

variable [Invertible F]

/-- The fundamental entries generate the core as a complex algebra. -/
theorem adjoin_range_fundamentalMatrix :
    Algebra.adjoin ℂ (Set.range fun ij : n × n ↦ fundamentalMatrix F ij.1 ij.2) = ⊤ := by
  set s := Set.range fun ij : n × n ↦ fundamentalMatrix F ij.1 ij.2
  have hu (i j : n) : fundamentalMatrix F i j ∈ Algebra.adjoin ℂ s :=
    Algebra.subset_adjoin ⟨(i, j), rfl⟩
  rw [eq_top_iff, ← adjoin_range_generator F, Algebra.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  cases g with
  | entry i j =>
    rw [generator_entry]
    exact SetLike.mem_coe.mpr (hu i j)
  | conjEntry i j =>
    rw [generator_conjEntry, (isGeneratorPair F).eq_invOf_mul_mul, Matrix.mul_apply]
    refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
    rw [Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun l _ ↦
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hu l k)

variable [Fact (F * F.map star ∈ Set.range (Matrix.scalar n))]

/-- Finite unitary comodule coefficients linearly span the core. -/
theorem span_unitaryCoefficientSet_eq_top :
    Submodule.span ℂ (unitaryCoefficientSet (FreeOrthogonalAlgebra F)) = ⊤ := by
  apply span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top _ (adjoin_range_fundamentalMatrix F)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let := fundamentalComodule F
  let b := Pi.basisFun ℂ n
  have hu : Comodule.coefficientMatrix (C := FreeOrthogonalAlgebra F) b ∈ unitary _ := by
    simpa only [b, Comodule.coefficientMatrix_matrixComodule] using
      (fundamentalMatrix_mem_unitary (F := F))
  simpa only [b, Comodule.coefficientMatrix_matrixComodule] using
    b.coefficientMatrix_mem_unitaryCoefficientSet hu i j

/-- The free orthogonal Hopf star algebra admits a normalized positive Haar functional. -/
theorem nonempty_algebraicHaar : Nonempty (AlgebraicHaar (FreeOrthogonalAlgebra F)) :=
  compactType_iff.mpr (span_unitaryCoefficientSet_eq_top F)

end TauCeti.FreeOrthogonalAlgebra
