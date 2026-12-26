/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Krein

/-!
# Cometric association schemes

A scheme with an ordered family `E_0, …, E_d` of primitive idempotents is cometric, or
`Q`-polynomial, when the Krein parameters `q^k_1j` vanish for `k > j + 1` and are nonzero for
`k = j + 1`. This is the dual, for the entrywise product, of the condition on the intersection
numbers that characterizes metric schemes. It depends on the order of the idempotents.

## Main definitions

* `TauCeti.IsCometric rel E`: the scheme is cometric for the order of the family `E`.

## Main results

* `TauCeti.isCometric_iff`: the defining conditions on the Krein parameters.

## References

* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, §4.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.4.
-/

public section

namespace TauCeti

/-- A scheme is **cometric** for the given order of its primitive idempotents when `q^k_1j = 0` for
`k > j + 1` and `q^(j+1)_1j ≠ 0` for every `j < d`: entrywise multiplication by `E_1` raises the
index by at most one, and the coefficient at the next index is nonzero. For `d = 0` both conditions
are vacuous. -/
def IsCometric {X : Type*} [Fintype X] {d : ℕ} (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) : Prop :=
  (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0) ∧
    ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → kreinParam rel E 1 j k ≠ 0

/-- Unfolds `IsCometric` to its conditions on the Krein parameters. -/
theorem isCometric_iff {X : Type*} [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}
    {E : Fin (d + 1) → Matrix X X ℝ} :
    IsCometric rel E ↔
      (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0) ∧
        ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → kreinParam rel E 1 j k ≠ 0 :=
  Iff.rfl

end TauCeti
