/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Reversing and inverting a tuple

For a type `G` with an involutive inversion, `Fin.revInv G n` is the involution
`(g₁, …, gₙ) ↦ (gₙ⁻¹, …, g₁⁻¹)` of `Fin n → G`, which reverses a tuple and inverts its entries.
In a group it is the map on bars `[g₁|…|gₙ]` that exchanges the two conventions for the
inhomogeneous differential of group homology.

## Main definitions

* `Fin.revInv G n`: the involution `(g₁, …, gₙ) ↦ (gₙ⁻¹, …, g₁⁻¹)` of `Fin n → G`.

## Main results

* `Fin.tail_revInv`, `Fin.init_revInv`: dropping the first (last) entry of a reversed and inverted
  tuple is reversing and inverting the tuple without its last (first) entry.
* `Fin.comp_revInv`: reversing and inverting commutes with applying a group homomorphism.
* `Fin.contractNth_castSucc_revInv`: in a division monoid, multiplying two adjacent entries of a
  reversed and inverted tuple is reversing and inverting the tuple with the mirror pair of entries
  multiplied.
-/

public section

namespace Fin

section InvolutiveInv

variable {G : Type*} [InvolutiveInv G]

variable (G) in
/-- The involution `(g₁, …, gₙ) ↦ (gₙ⁻¹, …, g₁⁻¹)` of `Gⁿ`, which reverses a tuple and inverts
its entries. -/
def revInv (n : ℕ) : (Fin n → G) ≃ (Fin n → G) :=
  Fin.revPerm.arrowCongr (Equiv.inv G)

@[simp]
lemma revInv_apply {n : ℕ} (g : Fin n → G) (i : Fin n) : revInv G n g i = (g i.rev)⁻¹ := (rfl)

@[simp]
lemma revInv_symm (n : ℕ) : (revInv G n).symm = revInv G n := by
  ext g i
  simp [revInv, Fin.revPerm_symm]

@[simp]
lemma revInv_revInv {n : ℕ} (g : Fin n → G) : revInv G n (revInv G n g) = g := by
  ext i
  simp

lemma revInv_zero {n : ℕ} (g : Fin (n + 1) → G) : revInv G (n + 1) g 0 = (g (Fin.last n))⁻¹ := by
  simp

lemma revInv_eq_comp {n : ℕ} (g : Fin n → G) : revInv G n g = Inv.inv ∘ (g ∘ Fin.rev) := (rfl)

lemma tail_revInv {n : ℕ} (g : Fin (n + 1) → G) :
    Fin.tail (revInv G (n + 1) g) = revInv G n (Fin.init g) := by
  ext i
  simp [Fin.tail, Fin.init, Fin.rev_succ]

lemma init_revInv {n : ℕ} (g : Fin (n + 1) → G) :
    Fin.init (revInv G (n + 1) g) = revInv G n (Fin.tail g) := by
  ext i
  simp [Fin.tail, Fin.init, Fin.rev_castSucc]

end InvolutiveInv

lemma comp_revInv {G H : Type*} [Group G] [DivisionMonoid H] (f : G →* H) {n : ℕ}
    (g : Fin n → G) : f ∘ revInv G n g = revInv H n (f ∘ g) := by
  ext i
  simp

/-- Contracting the adjacent entries `j, j + 1` of a reversed and inverted tuple is reversing and
inverting the contraction of the mirror pair of entries. -/
lemma contractNth_castSucc_revInv {G : Type*} [DivisionMonoid G] {n : ℕ} (j : Fin n)
    (g : Fin (n + 1) → G) :
    Fin.contractNth j.castSucc (· * ·) (revInv G (n + 1) g) =
      revInv G n (Fin.contractNth j.rev.castSucc (· * ·) g) := by
  rw [revInv_eq_comp, revInv_eq_comp, Fin.contractNth_castSucc_comp_rev, Fin.rev_rev,
    Fin.comp_contractNth (fun x y => y * x) (· * ·) (fun x y => mul_inv_rev y x)]

end Fin
