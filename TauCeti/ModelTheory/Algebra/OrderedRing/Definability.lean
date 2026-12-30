/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
import TauCeti.ModelTheory.Definability.Basic

/-!
# Definability transfer from the language of ordered rings

Let `R` be a partially ordered non-associative ring with its usual structure in the language of
ordered rings `Language.ring.sum Language.order`. In any first-order structure on `R` in which `<`,
`+`, and `*` are definable with parameters from `A`, the remaining symbols `0`, `1`, `-`, and `≤`
are also definable with parameters from `A`, so every subset of `σ → R` definable in the language of
ordered rings with parameters from `A` is definable in the target structure with parameters from `A`
(`Set.Definable.of_definable_lt_add_mul`).

## Main results

* `Set.Definable.of_definable_lt_add_mul`: definability in `Language.ring.sum Language.order`
  transfers to any structure with definable `<`, `+`, and `*`.
-/

public section

open FirstOrder FirstOrder.Language

namespace Set

private theorem definable_eq_zero_of_definable_add {R : Type*} [AddGroup R]
    {L : FirstOrder.Language} [L.Structure R] {A : Set R}
    (hadd : A.Definable L {x : Fin 3 → R | x 0 + x 1 = x 2}) :
    A.Definable L {z : Option (Fin 0) → R | z none = 0} := by
  convert hadd.preimage_comp (![none, none, none] : Fin 3 → Option (Fin 0)) using 1
  ext z; simp

private theorem definable_eq_one_of_definable_mul {R : Type*} [MulOneClass R]
    {L : FirstOrder.Language} [L.Structure R] {A : Set R}
    (hmul : A.Definable L {x : Fin 3 → R | x 0 * x 1 = x 2}) :
    A.Definable L {z : Option (Fin 0) → R | z none = 1} := by
  have h := (hmul.preimage_comp
    (![Sum.inl none, Sum.inr (), Sum.inr ()] : Fin 3 → Option (Fin 0) ⊕ Unit)).ofPred_forall
    (p := fun z y => z none * y = y)
  convert h using 1
  ext z
  exact ⟨fun hz y => by rw [hz, one_mul], fun hz => by simpa using hz 1⟩

private theorem definable_eq_neg_of_definable_add {R : Type*} [AddGroup R]
    {L : FirstOrder.Language} [L.Structure R] {A : Set R}
    (hadd : A.Definable L {x : Fin 3 → R | x 0 + x 1 = x 2}) :
    A.Definable L {z : Option (Fin 1) → R | z none = -z (some 0)} := by
  have h0 := hadd.preimage_comp
    (![Sum.inr (), Sum.inr (), Sum.inr ()] : Fin 3 → Option (Fin 1) ⊕ Unit)
  have h1 := hadd.preimage_comp
    (![Sum.inl (some 0), Sum.inl none, Sum.inr ()] : Fin 3 → Option (Fin 1) ⊕ Unit)
  convert (h0.inter h1).ofPred_exists (p := fun z y => y + y = y ∧ z (some 0) + z none = y)
    using 1
  ext z
  exact ⟨fun hz => ⟨0, add_zero 0, by rw [hz, add_neg_cancel]⟩,
    fun ⟨_, hy, h⟩ => eq_neg_of_add_eq_zero_right (by rw [h]; exact add_eq_right.1 hy)⟩

/-- If `<`, `+`, and `*` are definable with parameters in `A` in an `L`-structure on a partially
ordered non-associative ring `R`, then every subset of `σ → R` definable with parameters in `A` in
the language of ordered rings `Language.ring.sum Language.order` is definable in `L` with parameters
in `A`. -/
theorem Definable.of_definable_lt_add_mul {R : Type*} [NonAssocRing R]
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
      rw [DefinableFun]
      cases f with
      | add =>
        convert hadd.preimage_comp (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) using 1
        ext z; exact (congrArg (· = z none) (FirstOrder.Ring.CompatibleRing.funMap_add _)).to_iff
      | mul =>
        convert hmul.preimage_comp (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) using 1
        ext z; exact (congrArg (· = z none) (FirstOrder.Ring.CompatibleRing.funMap_mul _)).to_iff
      | neg =>
        convert definable_eq_neg_of_definable_add hadd using 1
        ext z; rw [Function.tupleGraph, mem_ofPred_eq, mem_ofPred_eq, eq_comm]
        exact (congrArg (z none = ·) (FirstOrder.Ring.CompatibleRing.funMap_neg _)).to_iff
      | zero =>
        convert definable_eq_zero_of_definable_add hadd using 1
        ext z; rw [Function.tupleGraph, mem_ofPred_eq, mem_ofPred_eq, eq_comm]
        exact (congrArg (z none = ·) (FirstOrder.Ring.CompatibleRing.funMap_zero _)).to_iff
      | one =>
        convert definable_eq_one_of_definable_mul hmul using 1
        ext z; rw [Function.tupleGraph, mem_ofPred_eq, mem_ofPred_eq, eq_comm]
        exact (congrArg (z none = ·) (FirstOrder.Ring.CompatibleRing.funMap_one _)).to_iff
    | inr f => exact Empty.elim f
  · cases r with
    | inl r => exact Empty.elim r
    | inr r =>
      cases r
      convert hlt.union ((DefinableFun.proj L (i := (0 : Fin 2))).ofPred_eq
        (DefinableFun.proj L (i := (1 : Fin 2)))) using 1
      ext x
      have hrel := OrderedStructure.relMap_leSymb (L := Language.ring.sum Language.order) (M := R) x
      exact hrel.trans le_iff_lt_or_eq

end Set
