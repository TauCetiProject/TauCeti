/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd

/-!
# Monomials in a commuting family

For a family `f : ι → G` of pairwise commuting elements of a monoid, indexed by a finite type, and
a multi-index `α : ι → ℕ`, `TauCeti.multiIndexPow f hf α` is the monomial `∏ᵢ fᵢ ^ αᵢ`, a
`Finset.noncommProd` over all indices. Monomials multiply by adding multi-indices
(`TauCeti.multiIndexPow_add`), the monomial of `Pi.single i k` is `fᵢ ^ k`
(`TauCeti.multiIndexPow_single`), and an element commuting with every `fᵢ` commutes with every
monomial (`TauCeti.multiIndexPow_commute`).

Iterated partial derivatives `∂^α` and iterated difference quotients `D₊^α` are such monomials in
the coordinate operators.
-/

@[expose] public section

open Finset

namespace TauCeti

variable {ι G : Type*} [Fintype ι] [Monoid G]

/-- The monomial `∏ᵢ fᵢ ^ αᵢ` in a family `f : ι → G` of pairwise commuting elements of a monoid,
for a multi-index `α : ι → ℕ`. -/
def multiIndexPow (f : ι → G) (hf : ∀ i j, Commute (f i) (f j)) (α : ι → ℕ) : G :=
  univ.noncommProd (fun i ↦ f i ^ α i) (by intro i _ j _ _; exact (hf i j).pow_pow (α i) (α j))

variable (f : ι → G) (hf : ∀ i j, Commute (f i) (f j))

/-- The monomial of the zero multi-index is `1`. -/
@[simp]
theorem multiIndexPow_zero : multiIndexPow f hf 0 = 1 :=
  (noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ pow_zero _).trans (one_pow _)

/-- Monomials in a commuting family multiply by adding their multi-indices. -/
theorem multiIndexPow_add (α β : ι → ℕ) :
    multiIndexPow f hf (α + β) = multiIndexPow f hf α * multiIndexPow f hf β := by
  rw [multiIndexPow, multiIndexPow, multiIndexPow,
    ← noncommProd_mul_distrib _ _ _ _ fun i _ j _ _ ↦ (hf i j).pow_pow _ _]
  exact noncommProd_congr rfl (fun i _ ↦ by simp [pow_add]) _

/-- The monomial of the multi-index `k eᵢ` is the power `fᵢ ^ k`. -/
@[simp]
theorem multiIndexPow_single [DecidableEq ι] (i : ι) (k : ℕ) :
    multiIndexPow f hf (Pi.single i k) = f i ^ k := by
  refine (mul_noncommProd_erase univ (mem_univ i) (fun j ↦ f j ^ Pi.single i k j)
    fun j _ l _ _ ↦ (hf j l).pow_pow _ _).symm.trans ?_
  refine (congrArg (_ * ·) (noncommProd_eq_pow_card _ _ _ 1
    fun j hj ↦ by simp [ne_of_mem_erase hj])).trans ?_
  simp

/-- Adding the unit multi-index `eᵢ` multiplies a monomial by `fᵢ` on the right. -/
theorem multiIndexPow_add_single [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    multiIndexPow f hf (α + Pi.single i 1) = multiIndexPow f hf α * f i := by
  rw [multiIndexPow_add, multiIndexPow_single, pow_one]

/-- Adding the unit multi-index `eᵢ` multiplies a monomial by `fᵢ` on the left. -/
theorem multiIndexPow_add_single' [DecidableEq ι] (α : ι → ℕ) (i : ι) :
    multiIndexPow f hf (α + Pi.single i 1) = f i * multiIndexPow f hf α := by
  rw [add_comm, multiIndexPow_add, multiIndexPow_single, pow_one]

/-- An element commuting with every member of the family commutes with every monomial. -/
theorem multiIndexPow_commute {g : G} (hg : ∀ i, Commute g (f i)) (α : ι → ℕ) :
    Commute g (multiIndexPow f hf α) :=
  noncommProd_commute _ _ _ _ fun i _ ↦ (hg i).pow_right _

end TauCeti
