/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
import TauCeti.ModelTheory.Definability.Algebra
import TauCeti.ModelTheory.Definability.Basic

/-!
# Definability transfer from the language of rings

Let `R` be an additive group with a unital multiplication (`[AddGroup R] [MulOneClass R]`) and its
usual structure in the language of rings `Language.ring`. In any first-order structure on `R` in
which `+` and `*` are definable with parameters from `A`, every function symbol of `Language.ring`
(`+`, `*`, `-`, `0`, `1`) is interpreted by a definable function
(`Set.Definable.definableFun_ring_funMap`), so every subset of `σ → R` definable in `Language.ring`
with parameters from `A` is definable in the target structure with parameters from `A`
(`Set.Definable.of_definable_add_mul`).

## Main results

* `Set.Definable.definableFun_ring_funMap`: every function symbol of `Language.ring` is definable
  from the graphs of `+` and `*`.
* `Set.Definable.of_definable_add_mul`: definability in `Language.ring` transfers to any structure
  with definable `+` and `*`.
-/

public section

open FirstOrder FirstOrder.Language

namespace Set

/-- If `+` and `*` are definable with parameters in `A` in an `L`-structure on an additive group
with a unital multiplication `R`, then every function symbol of `Language.ring` is interpreted by an
`L`-definable function with parameters in `A`. -/
theorem Definable.definableFun_ring_funMap {R : Type*} [AddGroup R] [MulOneClass R]
    [FirstOrder.Ring.CompatibleRing R] {L : FirstOrder.Language} [L.Structure R] {A : Set R}
    (hadd : A.Definable L {x : Fin 3 → R | x 0 + x 1 = x 2})
    (hmul : A.Definable L {x : Fin 3 → R | x 0 * x 1 = x 2})
    {k : ℕ} (f : Language.ring.Functions k) :
    A.DefinableFun L (Structure.funMap f) := by
  cases f with
  | add =>
    convert hadd.definableFun_add using 1
    ext x
    exact FirstOrder.Ring.CompatibleRing.funMap_add x
  | mul =>
    convert hmul.definableFun_mul using 1
    ext x
    exact FirstOrder.Ring.CompatibleRing.funMap_mul x
  | neg =>
    convert hadd.definableFun_neg using 1
    ext x
    exact FirstOrder.Ring.CompatibleRing.funMap_neg x
  | zero =>
    convert hadd.definableFun_zero (α := Fin 0) using 1
    ext x
    exact FirstOrder.Ring.CompatibleRing.funMap_zero x
  | one =>
    convert hmul.definableFun_one (α := Fin 0) using 1
    ext x
    exact FirstOrder.Ring.CompatibleRing.funMap_one x

/-- If `+` and `*` are definable with parameters in `A` in an `L`-structure on an additive group
with a unital multiplication `R`, then every subset of `σ → R` definable with parameters in `A` in
the language of rings `Language.ring` is definable in `L` with parameters in `A`. -/
theorem Definable.of_definable_add_mul {R : Type*} [AddGroup R] [MulOneClass R]
    [FirstOrder.Ring.CompatibleRing R] {L : FirstOrder.Language} [L.Structure R] {A : Set R}
    {σ : Type*} {s : Set (σ → R)}
    (hs : A.Definable Language.ring s)
    (hadd : A.Definable L {x : Fin 3 → R | x 0 + x 1 = x 2})
    (hmul : A.Definable L {x : Fin 3 → R | x 0 * x 1 = x 2}) :
    A.Definable L s :=
  hs.of_definable_symbols (fun f => hadd.definableFun_ring_funMap hmul f) (fun r => Empty.elim r)

end Set
