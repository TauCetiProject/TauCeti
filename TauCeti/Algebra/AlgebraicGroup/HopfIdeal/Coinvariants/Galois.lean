/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Basic

/-!
# The canonical map of a closed subgroup is a Galois map

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, and let `N` be the closed
subgroup cut out by a Hopf ideal `I`. Corestriction of the comultiplication makes `H` a comodule
algebra over `H ⧸ I`. This is the action of `N` on `G` by right translation. This file compares its
coaction, its coinvariants and its Galois map with the constructions for the Hopf ideal `I`.

## Main results

* `TauCeti.HopfIdeal.corestrict_coact_eq_coinvariantCoaction`: the corestricted coaction is the
  coinvariant coaction of `I`.
* `TauCeti.HopfIdeal.coinvariants_corestrict_regular`: its coinvariants are the coinvariants of `I`.
* `TauCeti.HopfIdeal.galoisMap_corestrict_eq_canonicalMap`: its Galois map is the canonical map of
  `I`.
* `TauCeti.HopfIdeal.surjective_galoisMap_corestrict`: its Galois map over `R` is surjective, that
  is, the action is free.

## References

* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] (I : HopfIdeal R H)

/-- The coaction of `H ⧸ I` on `H` by right translation is the coinvariant coaction of `I`. -/
theorem corestrict_coact_eq_coinvariantCoaction (h : H) :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    Comodule.coact (R := R) (C := H ⧸ I.toIdeal) h = I.coinvariantCoaction h := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  rw [coinvariantCoaction_apply]
  simp only [← ComoduleAlgebra.coactAlgHom_apply, ComoduleAlgebra.corestrict_coactAlgHom,
    ComoduleAlgebra.coactAlgHom_self, AlgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom,
    Bialgebra.comulAlgHom_apply]

/-- Right-translation invariants are the coinvariants of the regular comodule algebra
corestricted to the quotient Hopf algebra of the subgroup. -/
theorem coinvariants_corestrict_regular :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H = I.coinvariants := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  ext x
  rw [ComoduleAlgebra.mem_coinvariants, I.corestrict_coact_eq_coinvariantCoaction,
    coinvariantCoaction_apply, mem_coinvariants_iff]

/-- The coinvariants of the Hopf ideal `I` are coinvariant for the coaction of `H ⧸ I` on `H` by
right translation. -/
theorem algebraMap_mem_coinvariants_corestrict (b : I.coinvariants) :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    algebraMap I.coinvariants H b ∈ ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  rw [I.coinvariants_corestrict_regular, Subalgebra.algebraMap_def]
  exact b.property

/-- **The Galois map of a closed subgroup is the canonical map.** For the action of `N = V(I)` on
`G = Spec H` by right translation, the Galois map `H ⊗[B] H → H ⊗[R] (H ⧸ I)` over the invariant
functions `B` is the canonical map of `I`. -/
theorem galoisMap_corestrict_eq_canonicalMap :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    ComoduleAlgebra.galoisMap I.coinvariants I.algebraMap_mem_coinvariants_corestrict =
      I.canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  have hcoact (h : H) := (I.corestrict_coact_eq_coinvariantCoaction h).trans
    (I.coinvariantCoaction_apply h)
  exact Algebra.TensorProduct.ext' fun a b ↦ by
    rw [ComoduleAlgebra.galoisMap_tmul, canonicalMap_tmul, hcoact]

/-- **The action of a closed subgroup by right translation is free**: the Galois map over `R` is
surjective, because `G × N → G × G`, `(g, n) ↦ (g, g n)`, is a closed immersion. -/
theorem surjective_galoisMap_corestrict :
    letI := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    Function.Surjective (ComoduleAlgebra.galoisMap R fun r ↦
      (ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).algebraMap_mem r) := by
  let := ComoduleAlgebra.Corestrict (A := H) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
  refine ComoduleAlgebra.surjective_galoisMap_of_surjective_galoisMap
    I.algebraMap_mem_coinvariants_corestrict ?_
  rw [I.galoisMap_corestrict_eq_canonicalMap]
  exact I.canonicalMap_surjective

end TauCeti.HopfIdeal
