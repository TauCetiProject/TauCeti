/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Coarsening the grading of an algebra is corestriction

Let `(A, 𝒜)` be an `ι`-graded `R`-algebra and `f : ι →+ κ` a homomorphism. For commutative `A` and
abelian groups `ι` and `κ`, the restriction of the action of `D(ι)` on `Spec A` along `D(κ) → D(ι)`
is the action of the coarsened grading.

## Main results

* `TauCeti.GradedAlgebra.corestrict_comoduleAlgebra`: the corestriction along `R[ι] → R[κ]` is the
  comodule algebra of the coarsened grading.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

namespace TauCeti.GradedAlgebra

variable {R ι κ A : Type*} [CommSemiring R] [AddMonoid ι] [DecidableEq ι] [AddMonoid κ]
  [DecidableEq κ] [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- **Coarsening is corestriction.** Along the map `R[ι] → R[κ]` of a homomorphism `f : ι →+ κ`, the
comodule algebra of a graded algebra corestricts to that of the coarsened grading. -/
theorem corestrict_comoduleAlgebra (f : ι →+ κ) :
    letI := comoduleAlgebra 𝒜
    ComoduleAlgebra.Corestrict (A := A) (AddMonoidAlgebra.mapDomainBialgHom R f) =
      comoduleAlgebra (coarsenGrading 𝒜 f) := by
  let := comoduleAlgebra 𝒜
  refine ComoduleAlgebra.ext ?_
  rw [ComoduleAlgebra.toComodule_corestrict, toComodule_comoduleAlgebra, toComodule_comoduleAlgebra]
  exact Comodule.corestrict_addMonoidAlgebraComodule_mapDomainBialgHom 𝒜 f

end TauCeti.GradedAlgebra
