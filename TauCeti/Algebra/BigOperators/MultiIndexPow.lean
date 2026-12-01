/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Monomials in a commuting family

For a family `f : ι → G` of pairwise commuting elements of a monoid, indexed by a finite type, and
a multi-index `α : ι → ℕ`, `TauCeti.multiIndexPow f hf α` is the monomial `∏ᵢ fᵢ ^ αᵢ`: Mathlib's
`MonoidHom.noncommPiCoprod` of the power maps `powersHom G (f i)`, evaluated at `α`. It is the
`Finset.noncommProd` of the powers `fᵢ ^ αᵢ` over all indices (`TauCeti.multiIndexPow_def`).
Monomials multiply by adding multi-indices (`TauCeti.multiIndexPow_add`), the monomial of
`Pi.single i k` is `fᵢ ^ k` (`TauCeti.multiIndexPow_single`), and an element commuting with every
`fᵢ` commutes with every monomial (`TauCeti.multiIndexPow_commute`).

Iterated partial derivatives `∂^α` and iterated difference quotients `D₊^α` are such monomials in
the coordinate operators.
-/

public section

open Finset Multiplicative

namespace TauCeti

variable {ι G : Type*} [Fintype ι] [Monoid G]

/-- The monomial `∏ᵢ fᵢ ^ αᵢ` in a family `f : ι → G` of pairwise commuting elements of a monoid,
for a multi-index `α : ι → ℕ`. -/
def multiIndexPow (f : ι → G) (hf : ∀ i j, Commute (f i) (f j)) (α : ι → ℕ) : G :=
  MonoidHom.noncommPiCoprod (fun i ↦ powersHom G (f i))
    (fun i j _ x y ↦ (hf i j).pow_pow x.toAdd y.toAdd) fun i ↦ ofAdd (α i)

variable (f : ι → G) (hf : ∀ i j, Commute (f i) (f j))

/-- The monomial `multiIndexPow f hf α` is the noncommutative product of the powers `fᵢ ^ αᵢ`. -/
theorem multiIndexPow_def (α : ι → ℕ) :
    multiIndexPow f hf α =
      univ.noncommProd (fun i ↦ f i ^ α i) fun i _ j _ _ ↦ (hf i j).pow_pow (α i) (α j) :=
  MonoidHom.noncommPiCoprod_apply _ _

/-- The monomial of the zero multi-index is `1`. -/
@[simp]
theorem multiIndexPow_zero : multiIndexPow f hf 0 = 1 :=
  (congrArg _ (funext fun _ ↦ ofAdd_zero)).trans (map_one _)

/-- Monomials in a commuting family multiply by adding their multi-indices. -/
theorem multiIndexPow_add (α β : ι → ℕ) :
    multiIndexPow f hf (α + β) = multiIndexPow f hf α * multiIndexPow f hf β :=
  (congrArg _ (funext fun i ↦ ofAdd_add (α i) (β i))).trans (map_mul _ _ _)

/-- The monomial of the multi-index `k eᵢ` is the power `fᵢ ^ k`. -/
@[simp]
theorem multiIndexPow_single [DecidableEq ι] (i : ι) (k : ℕ) :
    multiIndexPow f hf (Pi.single i k) = f i ^ k := by
  have h : (fun j ↦ ofAdd ((Pi.single i k : ι → ℕ) j)) =
      Pi.mulSingle (M := fun _ ↦ Multiplicative ℕ) i (ofAdd k) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact (congrArg _ h).trans ((MonoidHom.noncommPiCoprod_mulSingle _ i _).trans (by simp))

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
  MonoidHom.commute_noncommPiCoprod (ϕ := fun i ↦ powersHom G (f i))
    (fun i _ ↦ (hg i).pow_right _) _

end TauCeti
