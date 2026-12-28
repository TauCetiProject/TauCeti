/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.LinearAlgebra.RootSystem.DualAction
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The dual of a Galois action with a finite splitting field

Let `μ : Gal(L/K) →* P.Aut` be an action of the Galois group of a field extension `L/K` on a root
pairing `P` which factors through `Gal(E/K)` for a finite normal intermediate field `E`, such as a
splitting field of a reductive group. By `RootPairing.dualGaloisAction_comp`, the dual action
`RootPairing.dualGaloisAction μ` then factors through `Gal(E/K)` too, so it has finite image
(`RootPairing.finite_range_dualGaloisAction_of_eq_comp`) and, as shown here, open kernel for the
Krull topology.

## Main results

* `RootPairing.isOpen_ker_dualGaloisAction_of_eq_comp_restrictNormalHom`: the dual of a Galois
  action factoring through `Gal(E/K)` for a finite normal `E` has open kernel.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  {K L : Type*} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L}
  [FiniteDimensional K E] [Normal K E] {ν : Gal(E/K) →* P.Aut} {μ : Gal(L/K) →* P.Aut}

/-- The dual of a Galois action which factors through `Gal(E/K)`, for a finite normal intermediate
field `E` such as a splitting field, has open kernel. -/
theorem isOpen_ker_dualGaloisAction_of_eq_comp_restrictNormalHom
    (h : μ = ν.comp (AlgEquiv.restrictNormalHom E)) :
    IsOpen ((dualGaloisAction μ).ker : Set Gal(L/K)) := by
  rw [ker_dualGaloisAction, h, ← MonoidHom.comap_ker]
  exact (InfiniteGalois.restrictNormalHom_continuous E).isOpen_preimage _ (isOpen_discrete _)

end RootPairing
