/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial

/-!
# Matrix coefficients of weight vectors

If `m` is a vector of weight `c` in a comodule over a coalgebra, with coaction `m ↦ m ⊗ c` for a
group-like element `c`, then each matrix coefficient of `m` is the multiple `φ(m) c` of `c`.
Hence the matrix coefficients of a nonzero free comodule all of whose vectors have weight `c`
span the line `R c`. For a coordinate Hopf algebra, the coefficient space of a representation on
which the group acts through a character is the line spanned by that character.

## Main results

* `GroupLike.matrixCoefficient_of_mem_weightSpace`: matrix coefficients of a weight vector.
* `GroupLike.matrixCoefficientSubmodule_eq_span_singleton`: the matrix coefficients of a nonzero
  free comodule of weight `c` span the line `R c`.
-/

public section

open TauCeti.Comodule

namespace GroupLike

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]

/-- A matrix coefficient of a weight vector `m` of weight `c` is the multiple `φ(m) c` of `c`. -/
theorem matrixCoefficient_of_mem_weightSpace {c : GroupLike R C} {m : M}
    (hc : m ∈ GroupLike.weightSpace (M := M) c) (φ : Module.Dual R M) :
    matrixCoefficient (C := C) φ m = φ m • c.val := by
  rw [matrixCoefficient_def, GroupLike.mem_weightSpace.mp hc]
  simp

/-- **The matrix coefficients of a nonzero free comodule of weight `c` span the line `R c`.** -/
theorem matrixCoefficientSubmodule_eq_span_singleton [Module.Free R M] [Nontrivial M]
    {c : GroupLike R C} (hc : GroupLike.weightSpace (M := M) c = ⊤) :
    matrixCoefficientSubmodule (R := R) (C := C) (M := M) = R ∙ c.val := by
  have hmem (m : M) : m ∈ GroupLike.weightSpace (M := M) c := hc ▸ Submodule.mem_top
  refine le_antisymm
    (matrixCoefficientSubmodule_le_span_singleton_of_coact_eq c.val fun m ↦
      GroupLike.mem_weightSpace.mp (hmem m))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  -- The coefficient of a basis vector against its own coordinate is `c`.
  let b := Module.Free.chooseBasis R M
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex R M) := b.index_nonempty
  simpa [matrixCoefficient_of_mem_weightSpace (hmem (b i))] using
    matrixCoefficient_mem_submodule (R := R) (C := C) (b.coord i) (b i)

end GroupLike
