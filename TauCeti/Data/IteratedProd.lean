/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod

/-!
# Iterated products of a type

For a type `M` and `n : ℕ`, `TauCeti.IteratedProd M n` is the product of `n + 1` copies of `M`,
nested to the left: `IteratedProd M 0 = M` and `IteratedProd M (n + 1) = IteratedProd M n × M`.

If `M` is finite, so is `IteratedProd M n`, with `Fintype.card M ^ (n + 1)` elements
(`TauCeti.IteratedProd.card`); decidable equality is inherited likewise.

## References

* Oscar Levin, *Discrete Mathematics: An Open Introduction*, §1.1 (product rule for finite sets).
-/

public section

namespace TauCeti

universe u

/-- The product of `n + 1` copies of a type `M`, nested to the left:
`M × ⋯ × M = (⋯ (M × M) × ⋯) × M`. -/
@[expose]
def IteratedProd (M : Type u) : ℕ → Type u
  | 0 => M
  | n + 1 => IteratedProd M n × M

namespace IteratedProd

variable {M : Type u}

/-- The iterated products of a finite type are finite. -/
instance instFintype [Fintype M] : (n : ℕ) → Fintype (IteratedProd M n)
  | 0 => inferInstanceAs (Fintype M)
  | n + 1 => letI := instFintype n
      inferInstanceAs (Fintype (IteratedProd M n × M))

/-- The iterated products of a type with decidable equality have decidable equality. -/
instance instDecidableEq [DecidableEq M] : (n : ℕ) → DecidableEq (IteratedProd M n)
  | 0 => inferInstanceAs (DecidableEq M)
  | n + 1 => letI := instDecidableEq n
      inferInstanceAs (DecidableEq (IteratedProd M n × M))

/-- The product `IteratedProd M n` of `n + 1` copies of a finite type `M` has
`Fintype.card M ^ (n + 1)` elements. -/
@[simp] theorem card [Fintype M] (n : ℕ) :
    Fintype.card (IteratedProd M n) = Fintype.card M ^ (n + 1) := by
  -- At zero, instFintype reduces to the instance on M. At a successor it reduces to
  -- the product instance on IteratedProd M n × M, so Fintype.card_prod applies directly.
  induction n with
  | zero => exact (pow_one _).symm
  | succ n ih => exact (Fintype.card_prod _ _).trans (by rw [ih, ← pow_succ])

end IteratedProd

end TauCeti
