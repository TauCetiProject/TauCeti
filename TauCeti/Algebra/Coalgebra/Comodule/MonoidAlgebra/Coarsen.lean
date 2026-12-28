/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Additive
public import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Coarsening a grading is corestriction of the coaction

Let `f : ι →+ κ` be a homomorphism and `ℳ` an `ι`-grading of a module `V`. The comodule of `ℳ` over
`R[ι]` corestricts along `R[ι] → R[κ]` to the comodule of the coarsened grading, whose piece of
degree `k` is the sum of the pieces `ℳ i` with `f i = k`. In terms of diagonalizable groups, the
restriction of a representation along `D(κ) → D(ι)` coarsens its weight decomposition.

## Main results

* `TauCeti.Comodule.corestrict_addMonoidAlgebraComodule_mapDomainBialgHom`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11.
-/

public section

open DirectSum

namespace TauCeti.Comodule

variable {R ι κ V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddMonoid ι]
  [DecidableEq ι] [AddMonoid κ] [DecidableEq κ]

/-- **Coarsening is corestriction.** Along the map `R[ι] → R[κ]` of a homomorphism `f : ι →+ κ`, the
comodule of a graded module corestricts to the comodule of the coarsened grading. -/
theorem corestrict_addMonoidAlgebraComodule_mapDomainBialgHom (ℳ : ι → Submodule R V)
    [Decomposition ℳ] (f : ι →+ κ) :
    letI := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
    Corestrict (M := V) (AddMonoidAlgebra.mapDomainBialgHom R f).toCoalgHom =
      (Decomposition.isInternal (coarsenGrading ℳ f)).addMonoidAlgebraComodule := by
  let := (Decomposition.isInternal ℳ).addMonoidAlgebraComodule
  refine IsInternal.addMonoidAlgebraComodule_unique _ _ fun k v hv ↦ ?_
  refine coarsenGrading_induction hv (fun i hi v hv ↦ ?_) (by simp) fun v w hv hw ↦ ?_
  · rw [corestrict_coact_apply,
      (Decomposition.isInternal ℳ).coact_addMonoidAlgebraComodule_of_mem hv]
    simp [hi]
  · rw [map_add, hv, hw, TensorProduct.add_tmul]

end TauCeti.Comodule
