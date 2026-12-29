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
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Multiplicity.Hom

/-!
# Modules with the same character for two generic parameters

Consider a Cartan datum of any symmetrizable type, with any set of simple roots, and two generic
parameters `q ∈ K` and `q' ∈ K'`, where `K` and `K'` can be different fields. The character of the
module `V(λ)` is the same for `q` and `q'`, and the character determines a semisimple module in
`O_int`. So if two semisimple modules in `O_int`, one for `q` and one for `q'`, have the same finite
weight multiplicities, then they are direct sums of modules `V(λ)` for the same family of weights
`λ`. In any two decompositions of them into modules `V(λ)` with all `λ` dominant, each `V(ν)` occurs
equally often. Dominance is needed here, because `V(λ) = 0` if `λ` is not dominant.

The number of times that `V(ν)` occurs in `M` is `dim Hom_U(V(ν), M)`. So the two modules have the
same weight multiplicities if and only if these dimensions are the same for all `ν`.

If there are finitely many simple roots, every module in `O_int` is semisimple
(`InOint.isSemisimpleModule`).

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq`: if `M ≃ ⨁ₖ V(λₖ)` for `q`, and
  a semisimple `N` in `O_int` for `q'` has the character of `M`, then `N ≃ ⨁ₖ V(λₖ)` for `q'`.
* `natCard_fiber_eq_natCard_fiber_of_forall_finrank_weightSpace_eq`: in direct sums of modules
  `V(λ)`, all `λ` dominant, for `q` and for `q'` with the same character, each `V(ν)` occurs equally
  often.
* `forall_finrank_weightSpace_eq_iff_forall_finrank_linearMap_eq`: `M` for `q` and `N` for `q'`,
  semisimple and in `O_int`, have the same character if and only if
  `dim Hom_U(V(ν), M) = dim Hom_U(V(ν), N)` for all `ν`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§10.4 and 10.7.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K K' : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [Field K']
  [DecidableEq ι] {D : CartanDatum ι X Y} {q : K} {q' : K'}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K' N] [Module (QuantizedEnvelopingAlgebra D q') N]
  [IsScalarTower K' (QuantizedEnvelopingAlgebra D q') N]
  {κ κ' : Type*} {wt : κ → X} {wt' : κ' → X}

private theorem isSemisimpleModule_directSum (hq : IsGenericQuantumParameter q) (wt : κ → X) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (⨁ k, IrreducibleIntegrable D q (wt k)) :=
  have (k : κ) :
      IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q (wt k)) :=
    (isIntegrable_irreducibleIntegrable hq).isSemisimpleModule_of_isPositiveLocallyFinite hq
      (IrreducibleIntegrable.isCategoryO D hq (wt k)).isPositiveLocallyFinite
  inferInstanceAs (IsSemisimpleModule _ (Π₀ k, IrreducibleIntegrable D q (wt k)))

/-- **Modules with the same character for two generic parameters have the same decomposition.** Let
`M ≃ ⨁ₖ V(λₖ)` for the parameter `q ∈ K`, and let `N` be a semisimple module in `O_int` for
`q' ∈ K'`. If `dim M_μ = dim N_μ < ∞` for all `μ`, then `N ≃ ⨁ₖ V(λₖ)` for `q'`. -/
theorem nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq
    [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q') N]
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
  have := isSemisimpleModule_directSum (D := D) hq' wt
  refine (hN.nonempty_linearEquiv_iff_forall_finrank_weightSpace_eq hO hq'
    (hfN := fun mu => finiteDimensional_weightSpace_directSum mu (hfin mu))).mpr fun mu => ?_
  exact (hch mu).symm.trans <| (g.finrank_weightSpace_eq mu).trans <|
    (finrank_weightSpace_directSum mu).trans <| (finsum_congr fun k =>
      finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq' (wt k) mu).trans
        (finrank_weightSpace_directSum mu).symm

/-- **The character determines the multiplicities, for two generic parameters**: let
`M ≃ ⨁ₖ V(λₖ)` for `q ∈ K` and `N ≃ ⨁ₖ V(λ'ₖ)` for `q' ∈ K'`, with all `λₖ` and `λ'ₖ` dominant. If
`dim M_μ = dim N_μ < ∞` for all `μ`, then every `V(ν)` occurs equally often in both sums. For one
parameter this is `natCard_fiber_eq_of_forall_finrank_weightSpace_eq`. -/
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
  have := isSemisimpleModule_directSum (D := D) hq' wt'
  have : IsSemisimpleModule (QuantizedEnvelopingAlgebra D q') N :=
    .congr (M := ⨁ k, IrreducibleIntegrable D q' (wt' k)) g'
  obtain ⟨h⟩ := nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq hq hq' g hN hch
  exact natCard_fiber_eq_of_forall_finrank_weightSpace_eq hq' hwt hwt' h g' (fun _ => rfl) nu

/-- **The weight multiplicities and the dimensions of the spaces `Hom_U(V(ν), M)` determine each
other, for two generic parameters**: let `M` be a module for `q ∈ K` and `N` a module for `q' ∈ K'`,
both semisimple, in `O_int` and with finite-dimensional weight spaces. Then `dim M_μ = dim N_μ` for
all `μ` if and only if `dim Hom_U(V(ν), M) = dim Hom_U(V(ν), N)` for all `ν`. These spaces are
finite-dimensional by `finiteDimensional_linearMap_irreducibleIntegrable`, and zero if `ν` is not
dominant. -/
theorem forall_finrank_weightSpace_eq_iff_forall_finrank_linearMap_eq
    [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M]
    [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q') N]
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q')
    (hM : InOint D q M) (hN : InOint D q' N) [∀ mu, FiniteDimensional K (weightSpace D q M mu)]
    [∀ mu, FiniteDimensional K' (weightSpace D q' N mu)] :
    (∀ mu, finrank K (weightSpace D q M mu) = finrank K' (weightSpace D q' N mu)) ↔
      ∀ nu, finrank K (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M) =
        finrank K' (IrreducibleIntegrable D q' nu →ₗ[QuantizedEnvelopingAlgebra D q'] N) := by
  obtain ⟨s, wt, hwt, ⟨g⟩⟩ := hM.exists_linearEquiv_directSum_of_isSemisimpleModule hq
  obtain ⟨s', wt', hwt', ⟨g'⟩⟩ := hN.exists_linearEquiv_directSum_of_isSemisimpleModule hq'
  refine ⟨fun hch nu => ?_, fun h mu => ?_⟩
  · by_cases hnu : D.IsDominant nu
    · rw [finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber hq g hnu,
        finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber hq' g' hnu]
      exact natCard_fiber_eq_natCard_fiber_of_forall_finrank_weightSpace_eq hq hq' hwt hwt' g g'
        hch nu
    · have := subsingleton_irreducibleIntegrable_of_not_isDominant hq hnu
      have := subsingleton_irreducibleIntegrable_of_not_isDominant hq' hnu
      rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]
  · -- Equal multiplicities give a bijection between the summands.
    have hfib := finite_fiber_of_linearEquiv_directSum hq.ne_zero hwt g
    have hfib' := finite_fiber_of_linearEquiv_directSum hq'.ne_zero hwt' g'
    have hcard (x : X) : Nat.card {k // wt k = x} = Nat.card {k // wt' k = x} := by
      by_cases hx : D.IsDominant x
      · rw [← finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber hq g hx, h,
          finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber hq' g' hx]
      · have : IsEmpty {k // wt k = x} := ⟨fun k => hx (k.property ▸ hwt k)⟩
        have : IsEmpty {k // wt' k = x} := ⟨fun k => hx (k.property ▸ hwt' k)⟩
        rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
    let E (x : X) : {k // wt k = x} ≃ {k // wt' k = x} := (Finite.card_eq.mp (hcard x)).some
    have hV (k : s) := (IrreducibleIntegrable.isCategoryO D hq (wt k)).finiteDimensional_weightSpace
    have hV' (k : s') :=
      (IrreducibleIntegrable.isCategoryO D hq' (wt' k)).finiteDimensional_weightSpace
    rw [g.finrank_weightSpace_eq (N := ⨁ k, IrreducibleIntegrable D q (wt k)),
      g'.finrank_weightSpace_eq (N := ⨁ k, IrreducibleIntegrable D q' (wt' k)),
      finrank_weightSpace_directSum, finrank_weightSpace_directSum,
      ← finsum_comp_equiv (Equiv.ofFiberEquiv E)]
    refine finsum_congr fun k => ?_
    rw [Equiv.ofFiberEquiv_map E k]
    exact finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq' (wt k) mu

end TauCeti.QuantizedEnvelopingAlgebra
