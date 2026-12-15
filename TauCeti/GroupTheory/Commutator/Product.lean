/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.Commutator.Basic

/-!
# The ordered commutator product of a tuple

For a group `G` and `g : ℕ`, the ordered commutator product sends a tuple
`(a₁, b₁, …, a_g, b_g)`, recorded as a family of pairs indexed by `Fin g`, to
`⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆`. A tuple with product `1` is a homomorphism to `G` from the fundamental
group of a closed oriented surface of genus `g`.

## Main definitions

* `TauCeti.commutatorProduct`: the ordered commutator product `⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆`.

## Main results

* `TauCeti.map_commutatorProduct`: group homomorphisms carry the commutator product of a tuple to
  that of its image.
* `TauCeti.commutatorProduct_conjAct_smul`: simultaneous conjugation commutes with the commutator
  product.
* `TauCeti.commutatorProduct_center_mul`: multiplying the entries by central elements does not
  change the commutator product.
* `TauCeti.commutatorProduct_zero`, `TauCeti.commutatorProduct_one`: the commutator product of
  the empty tuple and of the trivial tuple is `1`.
* `TauCeti.commutatorProduct_cons`, `TauCeti.commutatorProduct_snoc`: prepending or appending a
  pair multiplies the commutator product by its commutator on the left or on the right.
-/

public section

open scoped commutatorElement

namespace TauCeti

variable {G H : Type*} [Group G] [Group H] {g : ℕ}

/-- The ordered commutator product `(a₁, b₁, …, a_g, b_g) ↦ ⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆` of a tuple of
`G`, recorded as a family of pairs indexed by `Fin g`. -/
def commutatorProduct (g : ℕ) (x : Fin g → G × G) : G :=
  (List.ofFn fun j => ⁅(x j).1, (x j).2⁆).prod

/-- Evaluation of the ordered commutator product `commutatorProduct g`. -/
theorem commutatorProduct_apply (x : Fin g → G × G) :
    commutatorProduct g x = (List.ofFn fun j => ⁅(x j).1, (x j).2⁆).prod :=
  (rfl)

/-- The ordered commutator product of the empty tuple is `1`. -/
@[simp]
theorem commutatorProduct_zero (x : Fin 0 → G × G) : commutatorProduct 0 x = 1 :=
  (rfl)

/-- The ordered commutator product of the trivial tuple, all of whose entries are `1`, is `1`. -/
@[simp]
theorem commutatorProduct_one (g : ℕ) : commutatorProduct g (1 : Fin g → G × G) = 1 := by
  simp [commutatorProduct_apply, List.ofFn_const]

/-- Prepending a pair `(a, b)` to a tuple multiplies its ordered commutator product on the left
by `⁅a, b⁆`. -/
@[simp]
theorem commutatorProduct_cons (a : G × G) (x : Fin g → G × G) :
    commutatorProduct (g + 1) (Fin.cons a x) = ⁅a.1, a.2⁆ * commutatorProduct g x := by
  rw [commutatorProduct_apply, commutatorProduct_apply, List.ofFn_succ, List.prod_cons]
  simp

/-- A group homomorphism carries the commutator product of a tuple to the commutator product of
its entrywise image. -/
theorem map_commutatorProduct {F : Type*} [FunLike F G H] [MonoidHomClass F G H] (f : F)
    (x : Fin g → G × G) :
    f (commutatorProduct g x) = commutatorProduct g fun j => (f (x j).1, f (x j).2) := by
  rw [commutatorProduct_apply, commutatorProduct_apply, map_list_prod, List.map_ofFn]
  simp [Function.comp_def, map_commutatorElement]

/-- Simultaneous conjugation commutes with the ordered commutator product. -/
@[simp]
theorem commutatorProduct_conjAct_smul (u : ConjAct G) (x : Fin g → G × G) :
    commutatorProduct g (u • x) = u • commutatorProduct g x := by
  rw [ConjAct.smul_def, ← MulAut.conj_apply, map_commutatorProduct]
  -- `ConjAct G` acts on a tuple by conjugating every entry.
  congr 1

/-- Multiplying the entries of a tuple coordinatewise by central elements does not change its
ordered commutator product. -/
@[simp]
theorem commutatorProduct_center_mul (ε : Fin g → Subgroup.center G × Subgroup.center G)
    (x : Fin g → G × G) :
    commutatorProduct g (fun j => ((ε j).1.val * (x j).1, (ε j).2.val * (x j).2)) =
      commutatorProduct g x := by
  simp [commutatorProduct_apply, commutatorElement_mul_mul_of_mem_center_left]

/-- Appending a pair `(a, b)` to a tuple multiplies its ordered commutator product on the right
by `⁅a, b⁆`. -/
@[simp]
theorem commutatorProduct_snoc (x : Fin g → G × G) (a : G × G) :
    commutatorProduct (g + 1) (Fin.snoc x a) = commutatorProduct g x * ⁅a.1, a.2⁆ := by
  rw [commutatorProduct_apply, commutatorProduct_apply, List.ofFn_succ', List.prod_concat]
  simp

end TauCeti
