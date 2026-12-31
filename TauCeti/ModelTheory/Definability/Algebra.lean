/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
import TauCeti.ModelTheory.Definability.Basic

/-!
# Definability of algebraic operations

If the graph `{x : Fin 3 → M | x 0 * x 1 = x 2}` of multiplication is definable with parameters
from `A` in a first-order structure on `M`, then multiplication is a definable binary function
(`Set.Definable.definableFun_mul`), the identity `1` is a definable constant function
(`Set.Definable.definableFun_one`) when `M` is a `MulOneClass`, and inversion is a definable unary
function (`Set.Definable.definableFun_inv`) when `M` is a `Group`. The `@[to_additive]` versions
give the corresponding results for addition, `0`, and negation.

## Main results

* `Set.Definable.definableFun_mul`, `Set.Definable.definableFun_add`: a definable multiplication
  (or addition) graph gives a definable binary function.
* `Set.Definable.definableFun_one`, `Set.Definable.definableFun_zero`: the identity element is a
  definable constant function.
* `Set.Definable.definableFun_inv`, `Set.Definable.definableFun_neg`: inversion (or negation) is a
  definable unary function.
-/

public section

open FirstOrder FirstOrder.Language

namespace Set

variable {M : Type*} {L : FirstOrder.Language} [L.Structure M] {A : Set M}

/-- If the graph `{x : Fin 3 → M | x 0 * x 1 = x 2}` of multiplication is definable with parameters
in `A`, then binary multiplication `(x 0, x 1) ↦ x 0 * x 1` is a definable function with
parameters in `A`. -/
@[to_additive
  /-- If the graph `{x : Fin 3 → M | x 0 + x 1 = x 2}` of addition is definable with parameters in
  `A`, then binary addition `(x 0, x 1) ↦ x 0 + x 1` is a definable function with parameters in
  `A`. -/]
theorem Definable.definableFun_mul [Mul M]
    (hmul : A.Definable L {x : Fin 3 → M | x 0 * x 1 = x 2}) :
    A.DefinableFun L fun x : Fin 2 → M => x 0 * x 1 := by
  rw [DefinableFun]
  convert hmul.preimage_comp (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) using 1
  ext z
  simp [Function.tupleGraph, eq_comm]

/-- If the graph of multiplication is definable with parameters in `A` on a `MulOneClass`, then the
constant function `1` is definable with parameters in `A`. -/
@[to_additive
  /-- If the graph of addition is definable with parameters in `A` on an `AddZeroClass`, then the
  constant function `0` is definable with parameters in `A`. -/]
theorem Definable.definableFun_one [MulOneClass M] {α : Type*}
    (hmul : A.Definable L {x : Fin 3 → M | x 0 * x 1 = x 2}) :
    A.DefinableFun L fun _ : α → M => (1 : M) := by
  rw [DefinableFun]
  have h := (hmul.preimage_comp
    (![Sum.inl none, Sum.inr (), Sum.inr ()] : Fin 3 → Option α ⊕ Unit)).ofPred_forall
    (p := fun z y => z none * y = y)
  convert h using 1
  ext z
  simp only [Function.tupleGraph, mem_ofPred_eq]
  exact ⟨fun hz y => by rw [← hz, one_mul], fun hz => by simpa using (hz 1).symm⟩

/-- If the graph of multiplication is definable with parameters in `A` on a `Group`, then inversion
`x 0 ↦ (x 0)⁻¹` is a definable function with parameters in `A`. -/
@[to_additive
  /-- If the graph of addition is definable with parameters in `A` on an `AddGroup`, then negation
  `x 0 ↦ -x 0` is a definable function with parameters in `A`. -/]
theorem Definable.definableFun_inv [Group M]
    (hmul : A.Definable L {x : Fin 3 → M | x 0 * x 1 = x 2}) :
    A.DefinableFun L fun x : Fin 1 → M => (x 0)⁻¹ := by
  rw [DefinableFun]
  have hprod : A.DefinableFun L fun z : Option (Fin 1) → M => z (some 0) * z none :=
    hmul.definableFun_mul.comp (g := fun z : Option (Fin 1) → M => ![z (some 0), z none])
      (Fin.forall_fin_two.2 ⟨DefinableFun.proj L, DefinableFun.proj L⟩)
  convert hprod.ofPred_eq (hmul.definableFun_one (α := Option (Fin 1))) using 1
  ext z
  simp [Function.tupleGraph, inv_eq_iff_mul_eq_one]

end Set
