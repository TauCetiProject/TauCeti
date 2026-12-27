/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading

/-!
# Stable ideals of a graded algebra are homogeneous ideals

Let `(A, 𝒜)` be an `ι`-graded `R`-algebra, with its comodule algebra structure
`TauCeti.GradedAlgebra.comoduleAlgebra 𝒜` over `R[ι]`. For commutative `A` and an abelian group `ι`,
this is the action of the diagonalizable group `D(ι)` on `Spec A`. A closed subscheme is stable
under the action exactly when its ideal is homogeneous.

## Main results

* `TauCeti.GradedAlgebra.isHomogeneous_iff_coact_mem`: an ideal is homogeneous exactly when the
  coaction maps it into the ideal that it generates.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedAlgebra

variable {R ι A : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι] [Semiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- **Stable ideals are homogeneous ideals.** An ideal of a graded algebra is homogeneous exactly
when the coaction maps it into the ideal that it generates in `A ⊗[R] R[ι]`. The second condition is
the one of `TauCeti.ComoduleAlgebra.idealSubcomodule` and `TauCeti.ComoduleAlgebra.quotient`. -/
theorem isHomogeneous_iff_coact_mem {I : Ideal A} :
    letI := comoduleAlgebra 𝒜
    I.IsHomogeneous 𝒜 ↔ ∀ a ∈ I, Comodule.coact (R := R) (C := AddMonoidAlgebra R ι) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] AddMonoidAlgebra R ι) := by
  have h (x : A ⊗[R] AddMonoidAlgebra R ι) :
      x ∈ I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] AddMonoidAlgebra R ι) ↔
        x ∈ LinearMap.range ((I.restrictScalars R).subtype.rTensor (AddMonoidAlgebra R ι)) :=
    SetLike.ext_iff.1 (Ideal.map_includeLeft_eq (R := R) (B := AddMonoidAlgebra R ι) I) x
  rw [toComodule_comoduleAlgebra]
  exact (Comodule.isHomogeneous_iff_coact_mem_range 𝒜 (N := I.restrictScalars R)).trans
    (forall₂_congr fun a _ ↦ (h _).symm)

end TauCeti.GradedAlgebra
