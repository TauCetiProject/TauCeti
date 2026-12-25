/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Component
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Rigidity

/-!
# Folding cycles of components with trivial return map

Let `σ` be an automorphism of a finite root system permuting the simple roots of a base `b`, and
let `C` be an irreducible component whose cycle `C, σC, …, σᶜ⁻¹C` has length `c`. If the
Cartan matrix of `C` is not simply laced, the return map `σᶜ` of `C` is the identity
(`RootPairing.Base.componentReturn_eq_one_of_not_isSimplyLaced`): it is a based automorphism of an
irreducible system with a multiple edge, and such automorphisms are trivial.

A cycle whose return map is the identity contributes a copy of `C` to the fold by `σ`. Each root
of `C` has an orbit of exactly `c` roots. Distinct roots of `C` have distinct orbit sums, since
projecting the orbit sum back to `C` recovers the root. In every realization of the fold, the
Cartan entry between the orbit sums of two roots of `C` is their Cartan entry in the original
system, even though the cycle sum multiplies the root form by `c`
(`RootPairing.Equiv.rootForm_componentCycleSum`). When `σ` permutes the components in a single
cycle, the fold is equivalent to the component pairing of `C`
(`RootPairing.OrbitSumRealization.exists_equiv_of_componentReturn_eq_one`).

For instance, swapping two components of type `B₂` gives a fold of type `B₂` with eight roots,
with the original oriented Cartan entries `-2, -1` and doubled squared lengths.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, p. 1, for the distinct
  orbit sums.
-/

public section

namespace RootPairing

open Finset TauCeti

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem] {σ : P.Aut} {C : P.Component}

/-- **Nonsimply-laced return maps are trivial.** If `σ` permutes the simple roots of `b` and the
Cartan matrix of the component `C` is not simply laced, the return map of `C` is the identity. -/
theorem Base.componentReturn_eq_one_of_not_isSimplyLaced [CharZero K] [P.IsReduced]
    [P.IsCrystallographic] (b : P.Base) (hσ : ∀ i ∈ b.support, σ.indexEquiv i ∈ b.support)
    (hsl : ¬ (b.componentBase C).cartanMatrix.IsSimplyLaced) : σ.componentReturn C = 1 :=
  (b.componentBase C).eq_one_of_forall_mem_support_of_not_isSimplyLaced
    (fun _ hi ↦ b.indexEquiv_componentReturn_mem_support hσ hi) hsl

namespace Equiv

variable (h1 : σ.componentReturn C = 1)
include h1

/-- If the return map of `C` is the identity, the orbit of a root of `C` has as many members as
there are components in the cycle of `C`. -/
theorem card_orbitIndices_of_componentReturn_eq_one (i : C.supp) :
    #(P.orbitIndices σ i) = Function.minimalPeriod σ.componentEquiv C := by
  rw [σ.card_orbitIndices_eq_mul C i, h1, orbitIndices_one, card_singleton, mul_one]

/-- If the return map of `C` is the identity, projecting the orbit sum of a root of `C` to the
component space of `C` recovers the root. -/
theorem componentProj_orbitSum_of_componentReturn_eq_one (i : C.supp) :
    P.componentProj C (P.orbitSum σ i) = (P.componentPairing C).root i := by
  rw [← σ.componentCycleSum_orbitSum C i, h1, orbitSum_one]
  exact componentProj_componentCycleSum ((P.componentPairing C).root i).prop

/-- If the return map of `C` is the identity, distinct roots of `C` have distinct orbit sums. -/
theorem injOn_orbitSum_of_componentReturn_eq_one : Set.InjOn (P.orbitSum σ) C.supp := by
  intro i hi j hj hij
  refine congrArg Subtype.val ((P.componentPairing C).root.injective (a₁ := ⟨i, hi⟩)
    (a₂ := ⟨j, hj⟩) ?_)
  rw [← componentProj_orbitSum_of_componentReturn_eq_one h1,
    ← componentProj_orbitSum_of_componentReturn_eq_one h1]
  exact congrArg _ hij

end Equiv

namespace OrbitSumRealization

variable [CharZero K] [P.IsReduced] [P.IsCrystallographic] {b : P.Base}
  (F : P.OrbitSumRealization b σ)

/-- **Cartan entries in a cycle with trivial return map.** If the return map of `C` is the identity,
the Cartan entry in any realization of the fold between the orbit sums of two roots of `C` is their
Cartan entry in `P`. -/
theorem pairingIn_orbitSum_of_componentReturn_eq_one (h1 : σ.componentReturn C = 1)
    (i j : C.supp) :
    F.pairing.pairingIn ℤ ⟨_, P.orbitSum_mem_foldedIndices σ i⟩
        ⟨_, P.orbitSum_mem_foldedIndices σ j⟩ = P.pairingIn ℤ i j := by
  -- The fold of `C` by its return map is realized by the component pairing of `C` itself.
  let G : (P.componentPairing C).OrbitSumRealization (b.componentBase C) (σ.componentReturn C) :=
    h1 ▸ one _ _
  obtain ⟨e, -, -, he⟩ := G.exists_equiv_of_eq_one h1
  rw [← Equiv.componentCycleIndex_orbitSum, ← Equiv.componentCycleIndex_orbitSum,
    F.pairingIn_componentCycleIndex G, ← he, ← he, ← componentPairing_pairingIn]
  apply FaithfulSMul.algebraMap_injective ℤ K
  simp only [algebraMap_pairingIn, Hom.pairing]

end OrbitSumRealization

end RootPairing
