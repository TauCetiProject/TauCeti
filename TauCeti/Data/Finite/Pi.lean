/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
import Mathlib.Basic.Finite.Prod

/-!
# Finite products over an arbitrary index type

Mathlib's `Pi.finite` says that a product of finitely many finite types is finite. Over an arbitrary
index type the product `∀ i, X i` of finite types is still finite when all factors outside a finite
set have at most one element (`Finite.pi_of_subsingleton`).
-/

public section

namespace Finite

/-- A product of finite types over an arbitrary index type is finite when all factors outside a
finite set `s` have at most one element. -/
theorem pi_of_subsingleton {ι : Type*} {X : ι → Type*} [∀ i, Finite (X i)] (s : Finset ι)
    (h : ∀ i ∉ s, Subsingleton (X i)) : Finite (∀ i, X i) := by
  refine .of_injective (fun (x : ∀ i, X i) (i : s) ↦ x i) fun x y hxy ↦ funext fun i ↦ ?_
  by_cases hi : i ∈ s
  · exact congrFun hxy ⟨i, hi⟩
  · exact (h i hi).elim _ _

end Finite
