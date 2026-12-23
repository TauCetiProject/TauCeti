/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Concatenation.Basic
public import TauCeti.Algebra.NilHecke.Grading
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Degrees of nilHecke block maps and concatenation

Placing a nilHecke algebra on a block of consecutive strands sends dots to dots and crossings
to crossings, so it preserves the grading in which dots have degree `2` and crossings degree
`-2`. Consequently the concatenation map `NHₙ ⊗ NHₘ → NHₙ₊ₘ` is graded for the unsigned
total-degree grading of the tensor product. This makes every graded `NHₙ₊ₘ`-module, for instance
the coinvariant module `L(n + m)`, a graded module over `NHₙ ⊗ NHₘ` by restriction.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke grading.
-/

public section

namespace TauCeti.NilHeckeAlgebra

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- **Block placement preserves degrees.** -/
theorem blockMap_mem_gradedPiece {a n m : ℕ} (h : a + n ≤ m) {k : ℤ}
    {z : NilHeckeAlgebra R n} (hz : z ∈ gradedPiece R n k) :
    blockMap a n m h z ∈ gradedPiece R m k := by
  rw [gradedPiece_def] at hz
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (blockMap a n m h) (AddMonoidHom.id ℤ)
    (fun s ↦ ?_) hz
  rcases s with i | r
  · simpa using x_mem_gradedPiece (R := R) (⟨a + i, by omega⟩ : Fin m)
  · simpa using d_mem_gradedPiece (R := R) (⟨a + r, by omega⟩ : Fin (m - 1))

/-- **Concatenation is graded** for the unsigned total-degree grading of `NHₙ ⊗ NHₘ`. -/
theorem concat_mem_gradedPiece {n m : ℕ} {k : ℤ}
    {z : NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m}
    (hz : z ∈ ((InternalGrading.ofDecomposition (gradedPiece R n)).tensorProduct
      (InternalGrading.ofDecomposition (gradedPiece R m))).piece k) :
    concat n m z ∈ gradedPiece R (n + m) k := by
  refine InternalGrading.tensorProduct_piece_le
    (C := (gradedPiece R (n + m) k).comap (concat n m).toLinearMap) _ _
    (fun p x hx y hy ↦ ?_) hz
  rw [InternalGrading.ofDecomposition_piece] at hx hy
  simpa [Submodule.mem_comap] using SetLike.mul_mem_graded
    (blockMap_mem_gradedPiece (by omega) hx) (blockMap_mem_gradedPiece (by omega) hy)

end TauCeti.NilHeckeAlgebra
