/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
import TauCeti.ModelTheory.Algebra.Ring.Definability
import TauCeti.ModelTheory.Definability.Basic

/-!
# Definability transfer from the language of ordered rings

Let `R` be a partially ordered additive group with a unital multiplication (`[AddGroup R]
[MulOneClass R] [PartialOrder R]`) and its usual structure in the language of ordered rings
`Language.ring.sum Language.order`. In any first-order structure on `R` in which `<`, `+`, and `*`
are definable with parameters from `A`, the remaining symbols `0`, `1`, `-`, and `≤` are also
definable with parameters from `A`, so every subset of `σ → R` definable in the language of ordered
rings with parameters from `A` is definable in the target structure with parameters from `A`
(`Set.Definable.of_definable_lt_add_mul`).

## Main results

* `Set.Definable.of_definable_lt_add_mul`: definability in `Language.ring.sum Language.order`
  transfers to any structure with definable `<`, `+`, and `*`.
-/

public section

open FirstOrder FirstOrder.Language

namespace Set

/-- If `<`, `+`, and `*` are definable with parameters in `A` in an `L`-structure on a partially
ordered additive group with a unital multiplication `R`, then every subset of `σ → R` definable with
parameters in `A` in the language of ordered rings `Language.ring.sum Language.order` is definable
in `L` with parameters in `A`. -/
theorem Definable.of_definable_lt_add_mul {R : Type*} [AddGroup R] [MulOneClass R]
    [FirstOrder.Ring.CompatibleRing R] [PartialOrder R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R]
    {L : FirstOrder.Language} [L.Structure R] {A : Set R} {σ : Type*} {s : Set (σ → R)}
    (hs : A.Definable (Language.ring.sum Language.order) s)
    (hlt : A.Definable L {x : Fin 2 → R | x 0 < x 1})
    (hadd : A.Definable L {x : Fin 3 → R | x 0 + x 1 = x 2})
    (hmul : A.Definable L {x : Fin 3 → R | x 0 * x 1 = x 2}) :
    A.Definable L s := by
  refine hs.of_definable_symbols (fun f => ?_) (fun r => ?_)
  · cases f with
    | inl f =>
      convert hadd.definableFun_ring_funMap hmul f using 1
      ext x
      exact congrFun (funMap_sumInl f) x
    | inr f => exact Empty.elim f
  · cases r with
    | inl r => exact Empty.elim r
    | inr r =>
      cases r
      convert hlt.union ((DefinableFun.proj L (i := (0 : Fin 2))).ofPred_eq
        (DefinableFun.proj L (i := (1 : Fin 2)))) using 1
      ext x
      have hsymb : (Sum.inr .le : (Language.ring.sum Language.order).Relations 2) =
          (leSymb : (Language.ring.sum Language.order).Relations 2) := rfl
      simp only [mem_ofPred_eq, mem_union, hsymb, relMap_leSymb]
      exact le_iff_lt_or_eq

end Set
