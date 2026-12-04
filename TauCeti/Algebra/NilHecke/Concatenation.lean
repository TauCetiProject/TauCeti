/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Consecutive blocks in the nilHecke algebra

Placing the generators on a consecutive block of strands defines an algebra map between
presented nilHecke algebras. Maps for disjoint blocks have commuting images, giving the
concatenation map from the ordinary tensor product of two nilHecke algebras. These maps
provide the algebra actions used for parabolic restriction and induction. Their construction
uses only the presentation, independently of the polynomial representation and basis theorem.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for consecutive-block nilHecke actions and restriction.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.NilHeckeAlgebra

variable {R : Type*} [CommRing R]

/-- Place a nilHecke algebra on the `n` consecutive strands starting at `a` in `m` strands.
All strand indices start at zero. -/
def blockMap (a n m : ℕ) (h : a + n ≤ m) :
    NilHeckeAlgebra R n →ₐ[R] NilHeckeAlgebra R m :=
  lift (fun i ↦ x ⟨a + i, by omega⟩) (fun r ↦ d ⟨a + r, by omega⟩)
    { dots := fun _ _ ↦ commute_x _ _
      square := fun _ ↦ d_mul_self _
      distant := fun hr ↦ commute_d (.inl (by dsimp; omega))
      braid := fun hr ↦ d_braid (.inl (by dsimp; omega))
      commute_d_x := fun _ _ h₀ h₁ ↦ commute_d_x _ _ (by dsimp; omega) (by dsimp; omega)
      x_mul_d := fun r ↦ by
        simpa only [Nat.add_assoc] using x_mul_d (R := R)
          (⟨a + r, by omega⟩ : Fin (m - 1))
      d_mul_x := fun r ↦ by
        simpa only [Nat.add_assoc] using d_mul_x (R := R)
          (⟨a + r, by omega⟩ : Fin (m - 1)) }

/-- A block map shifts dot indices by the initial position of the block. -/
@[simp]
theorem blockMap_x (a n m : ℕ) (h : a + n ≤ m) (i : Fin n) :
    blockMap (R := R) a n m h (x i) = x ⟨a + i, by omega⟩ :=
  lift_x _ i

/-- A block map shifts crossing indices by the initial position of the block. -/
@[simp]
theorem blockMap_d (a n m : ℕ) (h : a + n ≤ m) (r : Fin (n - 1)) :
    blockMap (R := R) a n m h (d r) = d ⟨a + r, by omega⟩ :=
  lift_d _ r

/-- Placing all the strands in their original positions is the identity. -/
@[simp]
theorem blockMap_zero_self (n : ℕ) :
    blockMap (R := R) 0 n n (by omega) = AlgHom.id R _ := by
  apply hom_ext <;> intros <;> simp

/-- Placing a block inside another block adds their initial positions. -/
@[simp]
theorem blockMap_comp (a b n m l : ℕ) (h : a + n ≤ m) (h' : b + m ≤ l) :
    (blockMap (R := R) b m l h').comp (blockMap a n m h) =
      blockMap (b + a) n l (by omega) := by
  apply hom_ext <;> intros <;> simp [Nat.add_assoc]

/-- A block with no strands acts through the coefficient ring, independently of its position. -/
@[simp]
theorem blockMap_zero_strands (a m : ℕ) (h : a + 0 ≤ m) :
    blockMap (R := R) a 0 m h = (Algebra.ofId R _).comp (zeroStrandAlgHom R) := by
  exact hom_ext (fun i ↦ Fin.elim0 i) (fun r ↦ Fin.elim0 r)

/-- Consecutive blocks that do not overlap have commuting images. The blocks may have a gap
between them, and either block may be empty. -/
theorem commute_blockMap {a b n m l : ℕ} (h : a + n ≤ l) (h' : b + m ≤ l)
    (hab : a + n ≤ b) (z : NilHeckeAlgebra R n) (w : NilHeckeAlgebra R m) :
    Commute (blockMap a n l h z) (blockMap b m l h' w) := by
  have hz : blockMap a n l h z ∈ Algebra.adjoin R
      (blockMap a n l h '' (Set.range (x (R := R)) ∪ Set.range d)) := by
    rw [_root_.Algebra.adjoin_image_eq_range _ adjoin_range_x_union_range_d]
    exact ⟨z, rfl⟩
  have hw : blockMap b m l h' w ∈ Algebra.adjoin R
      (blockMap b m l h' '' (Set.range (x (R := R)) ∪ Set.range d)) := by
    rw [_root_.Algebra.adjoin_image_eq_range _ adjoin_range_x_union_range_d]
    exact ⟨w, rfl⟩
  apply Commute.symm
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hz ?_
  rintro _ ⟨z, hz, rfl⟩
  apply Commute.symm
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hw ?_
  rintro _ ⟨w, hw, rfl⟩
  rcases hz with ⟨i, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases hw with ⟨j, rfl⟩ | ⟨s, rfl⟩ <;> simp only [blockMap_x, blockMap_d]
  · exact commute_x _ _
  · exact (commute_d_x _ _ (by dsimp; omega) (by dsimp; omega)).symm
  · exact commute_d_x _ _ (by dsimp; omega) (by dsimp; omega)
  · exact commute_d (.inl (by dsimp; omega))

/-- Concatenate two nilHecke algebras by placing their generators on the left and right
blocks. This is a map from the ordinary, unsigned tensor product of algebras. -/
def concat (n m : ℕ) :
    NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m →ₐ[R] NilHeckeAlgebra R (n + m) :=
  Algebra.TensorProduct.lift (blockMap 0 n (n + m) (by omega))
    (blockMap n m (n + m) (by omega)) (commute_blockMap _ _ (by omega))

/-- Restricting concatenation to the left tensor factor gives its zero-offset block map. -/
@[simp]
theorem concat_comp_includeLeft (n m : ℕ) :
    (concat (R := R) n m).comp Algebra.TensorProduct.includeLeft =
      blockMap 0 n (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- Restricting concatenation to the right tensor factor gives its shifted block map. -/
@[simp]
theorem concat_comp_includeRight (n m : ℕ) :
    (concat (R := R) n m).comp Algebra.TensorProduct.includeRight =
      blockMap n m (n + m) (by omega) :=
  Algebra.TensorProduct.lift_comp_includeRight' _ _ _

/-- Concatenating a pure tensor multiplies its two consecutive-block images. -/
@[simp]
theorem concat_tmul (n m : ℕ) (z : NilHeckeAlgebra R n) (w : NilHeckeAlgebra R m) :
    concat n m (z ⊗ₜ[R] w) =
      blockMap 0 n (n + m) (by omega) z * blockMap n m (n + m) (by omega) w :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- Placing a concatenation inside a larger algebra places the two factors on their
corresponding consecutive blocks. -/
theorem blockMap_concat_tmul (a n m l : ℕ) (h : a + (n + m) ≤ l)
    (z : NilHeckeAlgebra R n) (w : NilHeckeAlgebra R m) :
    blockMap a (n + m) l h (concat n m (z ⊗ₜ[R] w)) =
      blockMap a n l (by omega) z * blockMap (a + n) m l (by omega) w := by
  rw [concat_tmul, map_mul]
  congr 1
  · simpa only [AlgHom.comp_apply, Nat.add_zero] using
      AlgHom.congr_fun (blockMap_comp 0 a n (n + m) l (by omega) h) z
  · exact AlgHom.congr_fun (blockMap_comp n a m (n + m) l (by omega) h) w

/-- Concatenating three elements is independent of the parenthesization. The zero-offset
block map identifies the two equal total strand counts. -/
theorem concat_assoc_tmul (n m k : ℕ) (z : NilHeckeAlgebra R n)
    (w : NilHeckeAlgebra R m) (t : NilHeckeAlgebra R k) :
    blockMap 0 (n + m + k) (n + (m + k)) (by omega)
        (concat (n + m) k (concat n m (z ⊗ₜ[R] w) ⊗ₜ[R] t)) =
      concat n (m + k) (z ⊗ₜ[R] concat m k (w ⊗ₜ[R] t)) := by
  rw [blockMap_concat_tmul, blockMap_concat_tmul, concat_tmul, blockMap_concat_tmul]
  simp [mul_assoc]

/-- Associativity of concatenation as an identity of algebra maps, with the ordinary
tensor-product associator on the source. -/
theorem concat_assoc (n m k : ℕ) :
    (blockMap (R := R) 0 (n + m + k) (n + (m + k)) (by omega)).comp
        ((concat (n + m) k).comp
          (Algebra.TensorProduct.map (concat n m) (AlgHom.id R _))) =
      (concat n (m + k)).comp
        ((Algebra.TensorProduct.map (AlgHom.id R _) (concat m k)).comp
          (Algebra.TensorProduct.assoc R R R (NilHeckeAlgebra R n)
            (NilHeckeAlgebra R m) (NilHeckeAlgebra R k)).toAlgHom) := by
  apply Algebra.TensorProduct.ext'
  intro zw t
  induction zw using TensorProduct.inductionOn with
  | tmul z w =>
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul] using concat_assoc_tmul n m k z w t
  | add z w hz hw => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) hz hw

/-- Concatenation with an empty block on the left is scalar multiplication, after identifying
the equal total strand counts. -/
theorem concat_zero_left (n : ℕ) (z : NilHeckeAlgebra R 0) (w : NilHeckeAlgebra R n) :
    blockMap 0 (0 + n) n (by omega) (concat 0 n (z ⊗ₜ[R] w)) =
      algebraMap R _ (zeroStrandAlgHom R z) * w := by
  rw [blockMap_concat_tmul]
  simp

/-- Concatenation with an empty block on the right is scalar multiplication. -/
@[simp]
theorem concat_zero_right (n : ℕ) (z : NilHeckeAlgebra R n) (w : NilHeckeAlgebra R 0) :
    concat n 0 (z ⊗ₜ[R] w) = z * algebraMap R _ (zeroStrandAlgHom R w) := by
  rw [concat_tmul]
  simp only [Nat.add_zero]
  simp

end TauCeti.NilHeckeAlgebra
