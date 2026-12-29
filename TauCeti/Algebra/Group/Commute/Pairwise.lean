/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Logic.Pairwise
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-!
# Pairwise commuting families

Elements chosen from pairwise commuting subobjects, such as subgroups or subalgebras, commute
pairwise.

If two families `a` and `b` in a semigroup each commute pairwise, and `a i` commutes with `b j`
whenever `i ≠ j`, then the termwise products `a i * b i` commute pairwise. No commutation of `a i`
with `b i` is needed.

In a group, if `b` commutes with all its conjugates `g ^ n * b * (g ^ n)⁻¹` by powers of `g`, then
these conjugates commute pairwise.

## Main results

* `Pairwise.pairwise_commute_mul`: the termwise products of two pairwise commuting families whose
  terms with different indices commute also commute pairwise.
* `Pairwise.pairwise_commute_of_mem`: elements chosen from pairwise commuting subobjects commute
  pairwise.
* `TauCeti.commute_zpow_mul_mul_inv_zpow_mul_mul_inv`: if `b` commutes with its conjugates by powers
  of `g`, then these conjugates commute with each other.
-/

public section

open Function

/-- If the `a i` commute pairwise, the `b i` commute pairwise, and `a i` commutes with `b j`
whenever `i ≠ j`, then the products `a i * b i` commute pairwise. -/
theorem Pairwise.pairwise_commute_mul {ι N : Type*} [Semigroup N] {a b : ι → N}
    (ha : Pairwise (Commute on a)) (hb : Pairwise (Commute on b))
    (hab : Pairwise fun i j ↦ Commute (a i) (b j)) :
    Pairwise (Commute on fun i ↦ a i * b i) := fun _ _ h ↦
  ((ha h).mul_left (hab h.symm).symm).mul_right ((hab h).mul_left (hb h))

/-- Elements `a i ∈ B i` chosen from pairwise commuting subobjects `B i`, such as subsemigroups or
subalgebras, commute pairwise. -/
theorem Pairwise.pairwise_commute_of_mem {ι A σ : Type*} [Mul A] [SetLike σ A] {B : ι → σ}
    (hB : Pairwise fun i j ↦ ∀ a ∈ B i, ∀ b ∈ B j, Commute a b) {a : ι → A} (ha : ∀ i, a i ∈ B i)
    (s : Set ι) : s.Pairwise (Commute on a) :=
  fun i _ j _ hij ↦ hB hij _ (ha i) _ (ha j)

namespace TauCeti

/-- If `b` commutes with all its conjugates by powers of `g`, then any two of these conjugates
commute. -/
theorem commute_zpow_mul_mul_inv_zpow_mul_mul_inv {G : Type*} [Group G] {g b : G}
    (h : ∀ n : ℤ, Commute b (g ^ n * b * (g ^ n)⁻¹)) (m n : ℤ) :
    Commute (g ^ m * b * (g ^ m)⁻¹) (g ^ n * b * (g ^ n)⁻¹) := by
  convert (Commute.conj_iff (g ^ m)).2 (h (n - m)) using 1
  rw [zpow_sub]
  group

end TauCeti
