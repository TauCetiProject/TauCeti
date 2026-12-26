/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# The minuscule nodes of a Dynkin type

A fundamental weight of a root system is **minuscule** if it pairs with every coroot to `-1`, `0` or
`1`. This file lists the nodes of each Dynkin type whose fundamental weight is minuscule. In the
Bourbaki numbering `1, …, n` they are

* every node in type `Aₙ`,
* `n` in type `Bₙ`, the node of the spin representation,
* `1` in type `Cₙ`, the node of the vector representation,
* `1`, `n - 1` and `n` in type `Dₙ`,
* `1` and `6` in type `E₆`, and `7` in type `E₇`,

and there are none in types `E₈`, `F₄` and `G₂`. The nodes are those of
`TauCeti.DynkinType.cartanMatrix`, numbered from `0`; the numbering of Mathlib's `CartanMatrix.D n`
is the reverse of Bourbaki's. That these are the nodes with a minuscule fundamental weight is
`TauCeti.DynkinType.isMinuscule_single_iff`, in `SimplyConnectedRootDatum/Minuscule.lean`.

## Main definitions

* `TauCeti.DynkinType.IsMinuscule`: the nodes whose fundamental weight is minuscule, by type.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plates I–IX, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

namespace TauCeti.DynkinType

/-- The **nodes of a Dynkin type whose fundamental weight is minuscule**, in the numbering of
`TauCeti.DynkinType.cartanMatrix`: see `TauCeti.DynkinType.isMinuscule_single_iff`. -/
def IsMinuscule : (t : DynkinType) → Fin t.rank → Prop
  | .A _, _ => True
  | .B n, k => (k : ℕ) + 1 = n
  | .C _, k => (k : ℕ) = 0
  | .D n, k => (k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n
  | .E6, k => (k : ℕ) = 0 ∨ (k : ℕ) = 5
  | .E7, k => (k : ℕ) = 6
  | .E8, _ | .F4, _ | .G2, _ => False

instance (t : DynkinType) (k : Fin t.rank) : Decidable (t.IsMinuscule k) :=
  match t with
  | .A _ => inferInstanceAs (Decidable True)
  | .B n => inferInstanceAs (Decidable ((k : ℕ) + 1 = n))
  | .C _ => inferInstanceAs (Decidable ((k : ℕ) = 0))
  | .D n => inferInstanceAs (Decidable ((k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n))
  | .E6 => inferInstanceAs (Decidable ((k : ℕ) = 0 ∨ (k : ℕ) = 5))
  | .E7 => inferInstanceAs (Decidable ((k : ℕ) = 6))
  | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp] theorem isMinuscule_A {n : ℕ} (k : Fin n) : (A n).IsMinuscule k := trivial

@[simp] theorem isMinuscule_B_iff {n : ℕ} {k : Fin n} :
    (B n).IsMinuscule k ↔ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isMinuscule_C_iff {n : ℕ} {k : Fin n} :
    (C n).IsMinuscule k ↔ (k : ℕ) = 0 := Iff.rfl

@[simp] theorem isMinuscule_D_iff {n : ℕ} {k : Fin n} :
    (D n).IsMinuscule k ↔ (k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isMinuscule_E6_iff {k : Fin 6} : E6.IsMinuscule k ↔ (k : ℕ) = 0 ∨ (k : ℕ) = 5 :=
  Iff.rfl

@[simp] theorem isMinuscule_E7_iff {k : Fin 7} : E7.IsMinuscule k ↔ (k : ℕ) = 6 := Iff.rfl

@[simp] theorem not_isMinuscule_E8 (k : Fin 8) : ¬ E8.IsMinuscule k := id

@[simp] theorem not_isMinuscule_F4 (k : Fin 4) : ¬ F4.IsMinuscule k := id

@[simp] theorem not_isMinuscule_G2 (k : Fin 2) : ¬ G2.IsMinuscule k := id

end TauCeti.DynkinType
