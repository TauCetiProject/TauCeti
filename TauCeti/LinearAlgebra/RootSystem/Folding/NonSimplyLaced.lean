/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Cycle
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Rigidity

/-!
# Nonsimply-laced component cycles have trivial return map

Let `σ` be an automorphism of a finite root system permuting the simple roots of a base `b`, and
let `C` be an irreducible component whose cycle `C, σC, …, σᶜ⁻¹C` has length `c`. If the
Cartan matrix of `C` is not simply laced, the return map `σᶜ` of `C` is the identity
(`RootPairing.Base.componentReturn_eq_one_of_not_isSimplyLaced`): it is a based automorphism of an
irreducible system with a multiple edge, and such automorphisms are trivial.

A cycle whose return map is the identity contributes a copy of `C` to the fold by `σ`:

* each root of `C` has an orbit of exactly `c` roots
  (`RootPairing.Equiv.card_orbitIndices_of_componentReturn_eq_one`);
* distinct roots of `C` have distinct orbit sums
  (`RootPairing.Equiv.orbitSum_injOn_of_componentReturn_eq_one`);
* in every realization of the fold, the Cartan entry between the orbit sums of two roots of `C` is
  their original Cartan entry
  (`RootPairing.OrbitSumRealization.pairingIn_orbitSum_of_componentReturn_eq_one`), even though the
  cycle sum multiplies the root form by `c` (`RootPairing.Equiv.rootForm_componentCycleSum`);
* when `σ` permutes the components in a single cycle, the fold is equivalent to the component
  pairing of `C` (`RootPairing.OrbitSumRealization.exists_equiv_of_componentReturn_eq_one`).

For instance, swapping two components of type `B₂` gives a fold of type `B₂` with eight roots,
with the original oriented Cartan entries `-2, -1` and doubled squared lengths.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, p. 1, for the distinct
  orbit sums.
-/

public section

namespace RootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem] {σ : P.Aut} {C : P.Component}

/-- **Nonsimply-laced return maps are trivial.** If `σ` permutes the simple roots of `b` and the
Cartan matrix of the component `C` is not simply laced, the return map of `C` is the identity. -/
theorem Base.componentReturn_eq_one_of_not_isSimplyLaced [CharZero K] [P.IsReduced]
    [P.IsCrystallographic] (b : P.Base) (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    (hsl : ¬ (b.componentBase C).cartanMatrix.IsSimplyLaced) : σ.componentReturn C = 1 :=
  (b.componentBase C).eq_one_of_forall_mem_support_of_not_isSimplyLaced
    (fun _ hi ↦ b.indexEquiv_componentReturn_mem_support hσ hi) hsl

end RootPairing
