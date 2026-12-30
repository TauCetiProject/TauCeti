/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.HighestWeight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.Multiplicity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Character
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.CharacterFormula
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable

/-!
# Modules with the same character for two generic parameters

Consider a Cartan datum of any symmetrizable type with finitely many simple roots, and two generic
parameters `q ∈ K` and `q' ∈ K'`, where `K` and `K'` can be different fields. The character of the
module `V(λ)` is the same for `q` and `q'`, and the character determines a module in `O_int`. So if
a module in `O_int` for `q` and one for `q'` have the same finite weight multiplicities, then they
are direct sums of modules `V(λ)` for the same family of weights `λ`. In any two decompositions of
them into modules `V(λ)` with all `λ` dominant, each `V(ν)` occurs equally often. Dominance is
needed here, because `V(λ) = 0` if `λ` is not dominant.

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq`: if `M ≃ ⨁ₖ V(λₖ)` for `q`, and
  `N` in `O_int` for `q'` has the character of `M`, then `N ≃ ⨁ₖ V(λₖ)` for `q'`.
* `natCard_fiber_eq_natCard_fiber_of_forall_finrank_weightSpace_eq`: in direct sums of modules
  `V(λ)`, all `λ` dominant, for `q` and for `q'` with the same character, each `V(ν)` occurs equally
  often.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§10.4 and 10.7.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K K' : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [Field K']
  [DecidableEq ι] [Finite ι] {D : CartanDatum ι X Y} {q : K} {q' : K'}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K' N] [Module (QuantizedEnvelopingAlgebra D q') N]
  [IsScalarTower K' (QuantizedEnvelopingAlgebra D q') N]
  {κ κ' : Type*} {wt : κ → X} {wt' : κ' → X}

/-- **Modules with the same character for two generic parameters have the same decomposition.** Let
`M ≃ ⨁ₖ V(λₖ)` for the parameter `q ∈ K`, and let `N` be a module in `O_int` for `q' ∈ K'`. If
`dim M_μ = dim N_μ < ∞` for all `μ`, then `N ≃ ⨁ₖ V(λₖ)` for `q'`. -/
theorem nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q')
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k))
    (hN : InOint D q' N) [∀ mu, FiniteDimensional K (weightSpace D q M mu)]
    [∀ mu, FiniteDimensional K' (weightSpace D q' N mu)]
    (hch : ∀ mu, finrank K (weightSpace D q M mu) = finrank K' (weightSpace D q' N mu)) :
    Nonempty (N ≃ₗ[QuantizedEnvelopingAlgebra D q'] ⨁ k, IrreducibleIntegrable D q' (wt k)) := by
  have hV (k : κ) := (IrreducibleIntegrable.isCategoryO D hq (wt k)).finiteDimensional_weightSpace
  have hV' (k : κ) :=
    (IrreducibleIntegrable.isCategoryO D hq' (wt k)).finiteDimensional_weightSpace
  have hO : InOint D q' (⨁ k, IrreducibleIntegrable D q' (wt k)) :=
    .directSum fun k => inOint_irreducibleIntegrable hq'
  -- Every weight occurs in finitely many summands for `q`, so also for `q'`.
  have hfin (mu : X) :
      {k | weightSpace D q' (IrreducibleIntegrable D q' (wt k)) mu ≠ ⊥}.Finite := by
    refine (g.finite_setOf_weightSpace_ne_bot mu).subset fun k hk hbot => hk ?_
    rw [← Submodule.finrank_eq_zero, ← finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq',
      hbot, finrank_bot]
  have := hN.isSemisimpleModule hq'
  have := hO.isSemisimpleModule hq'
  refine (hN.nonempty_linearEquiv_iff_forall_finrank_weightSpace_eq hO hq'
    (hfN := fun mu => finiteDimensional_weightSpace_directSum mu (hfin mu))).mpr fun mu => ?_
  exact (hch mu).symm.trans <| (g.finrank_weightSpace_eq mu).trans <|
    (finrank_weightSpace_directSum mu).trans <| (finsum_congr fun k =>
      finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq' (wt k) mu).trans
        (finrank_weightSpace_directSum mu).symm

/-- **The character determines the multiplicities, for two generic parameters**: let
`M ≃ ⨁ₖ V(λₖ)` for `q ∈ K` and `N ≃ ⨁ₖ V(λ'ₖ)` for `q' ∈ K'`, with all `λₖ` and `λ'ₖ` dominant. If
`dim M_μ = dim N_μ < ∞` for all `μ`, then every `V(ν)` occurs equally often in both sums. For one
parameter this is `natCard_fiber_eq_of_forall_finrank_weightSpace_eq`, which does not need that
there are finitely many simple roots. -/
theorem natCard_fiber_eq_natCard_fiber_of_forall_finrank_weightSpace_eq
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q')
    (hwt : ∀ k, D.IsDominant (wt k)) (hwt' : ∀ k, D.IsDominant (wt' k))
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k))
    (g' : N ≃ₗ[QuantizedEnvelopingAlgebra D q'] ⨁ k, IrreducibleIntegrable D q' (wt' k))
    [∀ mu, FiniteDimensional K (weightSpace D q M mu)]
    [∀ mu, FiniteDimensional K' (weightSpace D q' N mu)]
    (hch : ∀ mu, finrank K (weightSpace D q M mu) = finrank K' (weightSpace D q' N mu)) (nu : X) :
    Nat.card {k // wt k = nu} = Nat.card {k // wt' k = nu} := by
  have hN : InOint D q' N :=
    (InOint.directSum fun k => inOint_irreducibleIntegrable hq').of_surjective
      g'.symm.toLinearMap g'.symm.surjective
  obtain ⟨h⟩ := nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq hq hq' g hN hch
  exact natCard_fiber_eq_of_forall_finrank_weightSpace_eq hq' hwt hwt' h g' (fun _ => rfl) nu

end TauCeti.QuantizedEnvelopingAlgebra
