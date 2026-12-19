/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Colinear matrices over a comodule algebra

Let `δ : C →ₐ[k] C ⊗[k] H` be a coaction of `H` on a `k`-algebra `C`.
The coaction acts componentwise on the free module `n → C`.
A matrix `F` with entries in `C` defines the map
`v ↦ (∑ j, F i j * v j)_i`.
This map is `H`-colinear when `δ` of its output equals
the matrix `F` applied to the coaction of `v`.

A matrix defines an `H`-colinear map exactly when each of its entries
is coinvariant, that is, `δ (F i j) = F i j ⊗ₜ 1`.

## Main results

* `AlgHom.colinear_iff_entries_coinvariant`: a matrix
  defines an `H`-colinear map if and only if each entry is coinvariant.

## References

No external reference. The result follows from the definition of the coaction.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

variable {k C H : Type*} [CommSemiring k] [Semiring C] [Algebra k C]
  [Semiring H] [Algebra k H]

/-- A matrix `F` defines an `H`-colinear map `v ↦ (∑ j, F i j * v j)_i`
on `n → C` if and only if each entry is coinvariant: `δ (F i j) = F i j ⊗ₜ 1`.
The map is colinear when
`δ (∑ j, F i j * v j) = ∑ j, (F i j ⊗ₜ 1) * δ (v j)` for all `v` and `i`. -/
theorem _root_.AlgHom.colinear_iff_entries_coinvariant {m n : Type*} [Fintype n]
    (δ : C →ₐ[k] C ⊗[k] H) (F : Matrix m n C) :
    (∀ (v : n → C) (i : m),
      δ (∑ j, F i j * v j) = ∑ j, (F i j ⊗ₜ[k] (1 : H)) * δ (v j)) ↔
      ∀ i j, δ (F i j) = F i j ⊗ₜ[k] (1 : H) := by
  classical
  constructor
  · intro h i j
    have key := h (Pi.single j (1 : C) : n → C) i
    have lhs : ∑ l, F i l * (Pi.single j (1 : C) : n → C) l = F i j := by
      simp [Pi.single_apply, mul_ite]
    have hδ : ∀ l, δ ((Pi.single j (1 : C) : n → C) l) =
        if l = j then (1 : C ⊗[k] H) else 0 := by
      intro l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]
    have rhs : ∑ l, (F i l ⊗ₜ[k] (1 : H)) *
        δ ((Pi.single j (1 : C) : n → C) l) = F i j ⊗ₜ[k] (1 : H) := by
      simp [hδ, mul_ite]
    rw [lhs, rhs] at key
    exact key
  · intro h v i
    simp only [map_sum, map_mul, h]

end TauCeti.ComoduleAlgebra
