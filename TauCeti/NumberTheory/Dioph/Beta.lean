/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.NumberTheory.Dioph

/-!
# The Diophantine sequence number theorem

Gödel's β-function `Nat.beta u i = u.unpair.1 % ((i + 1) * u.unpair.2 + 1)` reads a natural
number `u` as a sequence of natural numbers. By Gödel's β-function lemma
(`Nat.beta_unbeta_coe`), every finite list occurs as an initial segment of such a sequence, the
code being found by the Chinese remainder theorem. This file shows that `Nat.beta` is a
Diophantine function, so that it codes finite sequences inside Diophantine definitions:

  `{(u, i, a) | Nat.beta u i = a}` is Diophantine, and for every `a : Fin n → ℕ` some code `u`
  satisfies `Nat.beta u i = a i` for all `i`.

The relation `Nat.beta u i = a` is single-valued in `a`, being the graph of a function. This is
the sequence number theorem of Davis's proof of the theorem of Matiyasevich, Robinson, Davis and
Putnam, in zero-based natural-number form; it lets a bounded universal quantifier over
Diophantine conditions be replaced by a single code for the list of their witnesses. The
pairing used is Mathlib's `Nat.pair`, whose graph is a disjunction of two polynomial equations
with an order condition, rather than Davis's triangular pairing on positive integers.

## Main results

* `Dioph.pair_dioph`: `Nat.pair` is Diophantine.
* `Dioph.unpair_left_dioph`, `Dioph.unpair_right_dioph`: the two components of `Nat.unpair` are
  Diophantine.
* `Dioph.beta_dioph`: Gödel's β-function is Diophantine.
* `Nat.exists_beta_eq`: every finite family of natural numbers is decoded by `Nat.beta` from
  some code.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §1,
  Theorems 1.1–1.3.
* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I*, Monatsh. Math. Phys. 38 (1931), proof of Satz VII (the β-function).
-/

public section

namespace Dioph

open Vector3

open scoped Vector3

variable {α : Type} {f g : (α → ℕ) → ℕ}

/-- The pairing function `Nat.pair` is Diophantine: its graph is
`(x < y ∧ z = y * y + x) ∨ (y ≤ x ∧ z = x * x + x + y)`. -/
theorem pair_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) :=
  have : Dioph {v : Vector3 ℕ 3 |
      v &1 < v &2 ∧ v &0 = v &2 * v &2 + v &1 ∨ v &2 ≤ v &1 ∧ v &0 = v &1 * v &1 + v &1 + v &2} :=
    (D&1 D< D&2 D∧ D&0 D= D&2 D* D&2 D+ D&1) D∨ (D&2 D≤ D&1 D∧ D&0 D= D&1 D* D&1 D+ D&1 D+ D&2)
  diophFn_comp2 df dg <| (diophFn_vec _).2 <| ext this <|
    (vectorAll_iff_forall _).1 fun z x y => by
      -- Membership of the explicit vector `[z, x, y]` unfolds to a statement about its entries.
      change x < y ∧ z = y * y + x ∨ y ≤ x ∧ z = x * x + x + y ↔ Nat.pair x y = z
      unfold Nat.pair
      split_ifs <;> grind

/-- The first component of `Nat.unpair` is Diophantine: `n.unpair.1 = a` exactly when
`Nat.pair a b = n` for some `b`. -/
theorem unpair_left_dioph (df : DiophFn f) : DiophFn fun v => (f v).unpair.1 :=
  have : Dioph {v : Vector3 ℕ 2 | ∃ b, Nat.pair (v &0) b = v &1} :=
    (D∃) 2 <| pair_dioph (D&1) (D&0) D= D&2
  diophFn_comp (f := fun v : Vector3 ℕ 1 => (v &0).unpair.1) ((diophFn_vec _).2 <| ext this <|
    (vectorAll_iff_forall _).1 fun a n => by
      -- Membership of the explicit vector `[a, n]` unfolds to a statement about its entries.
      change (∃ b, Nat.pair a b = n) ↔ n.unpair.1 = a
      exact ⟨fun ⟨b, hb⟩ => by simp [← hb], fun h => ⟨n.unpair.2, by simp [← h]⟩⟩) [f] df

/-- The second component of `Nat.unpair` is Diophantine: `n.unpair.2 = b` exactly when
`Nat.pair a b = n` for some `a`. -/
theorem unpair_right_dioph (df : DiophFn f) : DiophFn fun v => (f v).unpair.2 :=
  have : Dioph {v : Vector3 ℕ 2 | ∃ a, Nat.pair a (v &0) = v &1} :=
    (D∃) 2 <| pair_dioph (D&0) (D&1) D= D&2
  diophFn_comp (f := fun v : Vector3 ℕ 1 => (v &0).unpair.2) ((diophFn_vec _).2 <| ext this <|
    (vectorAll_iff_forall _).1 fun b n => by
      -- Membership of the explicit vector `[b, n]` unfolds to a statement about its entries.
      change (∃ a, Nat.pair a b = n) ↔ n.unpair.2 = b
      exact ⟨fun ⟨a, ha⟩ => by simp [← ha], fun h => ⟨n.unpair.1, by simp [← h]⟩⟩) [f] df

/-- **The Diophantine sequence number theorem.** Gödel's β-function is Diophantine; together
with `Nat.exists_beta_eq` it codes finite sequences in Diophantine definitions. -/
theorem beta_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) := by
  -- `Nat.beta u i` is defined as `u.unpair.1 % ((i + 1) * u.unpair.2 + 1)`.
  unfold Nat.beta
  exact unpair_left_dioph df D% ((dg D+ D.1) D* unpair_right_dioph df D+ D.1)

end Dioph

namespace Nat

/-- **Gödel's β-function lemma** for a finite family: every `a : Fin n → ℕ` is decoded by
`Nat.beta` from some code `u`. -/
theorem exists_beta_eq {n : ℕ} (a : Fin n → ℕ) : ∃ u, ∀ i : Fin n, beta u i = a i :=
  ⟨unbeta (List.ofFn a), fun i => by
    simpa using beta_unbeta_coe (List.ofFn a) (i.cast (List.length_ofFn).symm)⟩

end Nat
