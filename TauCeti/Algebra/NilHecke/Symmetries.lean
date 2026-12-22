/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Concatenation.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Diagram reflections of the nilHecke algebra

Reflection across a horizontal line fixes dots and crossings and reverses multiplication.
It gives an involutive algebra equivalence with the opposite algebra, allowing left and right
nilHecke module statements to be transported to each other.

Reversing the order of the strands gives a second involution, sending `x i` to `x i.rev`
and `d r` to `-d r.rev`. Negating crossings compensates for the sign change in the
dot-crossing relations under index reversal.
The two reflections commute. Both constructions use the presentation over an arbitrary
commutative coefficient ring, including zero strands and rings with zero divisors.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1, for the two commuting diagram reflections, and §2.2, for the nilHecke presentation.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* The opposite-algebra and generator-extensionality construction follows the existing
  `TauCeti.InfiniteTypeAHeckeAlgebra.reverseOpEquiv` and
  `TauCeti.TypeAHeckeAlgebra.strandRevEquiv` constructions.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MulOpposite

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Reversing multiplication preserves the nilHecke relations and exchanges the two
dot-crossing identities. -/
theorem Relations.op {A : Type*} [Semiring A] {X : Fin n → A} {D : Fin (n - 1) → A}
    (h : Relations X D) : Relations (fun i ↦ op (X i)) (fun r ↦ op (D r)) where
  dots i j := (h.dots i j).op
  square r := unop_injective <| by simpa using h.square r
  distant hr := (h.distant hr).op
  braid hr := unop_injective <| by simpa [mul_assoc] using h.braid hr
  commute_d_x r i h₀ h₁ := (h.commute_d_x r i h₀ h₁).op
  x_mul_d r := unop_injective <| by simpa using h.d_mul_x r
  d_mul_x r := unop_injective <| by simpa using h.x_mul_d r

private def reverseOpHom : NilHeckeAlgebra R n →ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  lift (fun i ↦ op (x i)) (fun r ↦ op (d r)) relations.op

private theorem reverseOpHom_comp_self :
    (AlgHom.opComm (reverseOpHom (R := R) (n := n))).comp reverseOpHom = AlgHom.id R _ :=
  hom_ext (fun i ↦ by simp [AlgHom.opComm_apply_apply, reverseOpHom])
    (fun r ↦ by simp [AlgHom.opComm_apply_apply, reverseOpHom])

variable (R n) in
/-- Horizontal diagram reflection: the anti-involution fixing all dots and crossings,
bundled as an algebra equivalence with the opposite algebra. -/
def reverseOpEquiv : NilHeckeAlgebra R n ≃ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reverseOpHom (AlgHom.opComm reverseOpHom)
    (AlgHom.ext fun a ↦ unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using
        AlgHom.congr_fun (reverseOpHom_comp_self (R := R) (n := n)) (unop a))
    reverseOpHom_comp_self

/-- Horizontal reflection fixes each dot. -/
@[simp]
theorem reverseOpEquiv_x (i : Fin n) : reverseOpEquiv R n (x i) = op (x i) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom]

/-- Horizontal reflection fixes each crossing. -/
@[simp]
theorem reverseOpEquiv_d (r : Fin (n - 1)) : reverseOpEquiv R n (d r) = op (d r) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_apply, reverseOpHom]

/-- Swapping the opposite algebra across horizontal reflection gives its inverse. -/
@[simp]
theorem reverseOpEquiv_opComm :
    AlgEquiv.opComm (reverseOpEquiv R n) = (reverseOpEquiv R n).symm := (rfl)

/-- The inverse equivalence is horizontal reflection read in the opposite algebra. -/
@[simp]
theorem reverseOpEquiv_symm_apply (a : (NilHeckeAlgebra R n)ᵐᵒᵖ) :
    (reverseOpEquiv R n).symm a = unop (reverseOpEquiv R n (unop a)) := by
  rw [← reverseOpEquiv_opComm, AlgEquiv.opComm_apply_apply]

/-- Reflecting twice restores the original element. -/
@[simp]
theorem reverseOpEquiv_unop_reverseOpEquiv (a : NilHeckeAlgebra R n) :
    reverseOpEquiv R n (unop (reverseOpEquiv R n a)) = op a := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using
    (reverseOpEquiv R n).apply_symm_apply (op a)

/-- Horizontal reflection commutes with placing an operator on a consecutive block. -/
@[simp]
theorem reverseOpEquiv_blockMap {m : ℕ} (a : ℕ) (h : a + n ≤ m)
    (b : NilHeckeAlgebra R n) :
    reverseOpEquiv R m (blockMap a n m h b) =
      (blockMap a n m h).op (reverseOpEquiv R n b) := by
  have he : (reverseOpEquiv R m).toAlgHom.comp (blockMap a n m h) =
      (blockMap a n m h).op.comp (reverseOpEquiv R n).toAlgHom := by
    apply hom_ext <;> intro i <;> simp [blockMap_x, blockMap_d]
  exact AlgHom.congr_fun he b

/-- Horizontal reflection reflects both factors of a concatenated pure tensor. -/
theorem reverseOpEquiv_concat_tmul {m : ℕ} (a : NilHeckeAlgebra R n)
    (b : NilHeckeAlgebra R m) :
    reverseOpEquiv R (n + m) (concat n m (a ⊗ₜ[R] b)) =
      op (concat n m (unop (reverseOpEquiv R n a) ⊗ₜ[R]
        unop (reverseOpEquiv R m b))) := by
  apply unop_injective
  simp only [concat_tmul, map_mul, unop_mul, reverseOpEquiv_blockMap,
    AlgHom.op_apply_apply, unop_op]
  exact (commute_blockMap (by omega) (by omega) (by omega) _ _).symm.eq

/-- Reversing the strands and negating crossings preserves the nilHecke relations. -/
theorem Relations.strandRev {A : Type*} [Ring A] {X : Fin n → A} {D : Fin (n - 1) → A}
    (h : Relations X D) : Relations (fun i ↦ X i.rev) (fun r ↦ -D r.rev) := by
  -- Translate the public endpoint laws to the constructor indices used by Relations.
  have hstrand (r : Fin (n - 1)) :
      (⟨r.rev, by simpa only [BraidGroup.val_strand] using (BraidGroup.strand r.rev).isLt⟩ :
        Fin n) = (⟨r + 1, by simpa only [BraidGroup.val_strandSucc] using
          (BraidGroup.strandSucc r).isLt⟩ : Fin n).rev := by
    simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] using
      BraidGroup.strand_rev r
  have hstrandSucc (r : Fin (n - 1)) :
      (⟨(r.rev : ℕ) + 1, by simpa only [BraidGroup.val_strandSucc] using
        (BraidGroup.strandSucc r.rev).isLt⟩ : Fin n) =
      (⟨r, by simpa only [BraidGroup.val_strand] using
        (BraidGroup.strand r).isLt⟩ : Fin n).rev := by
    simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] using
      BraidGroup.strandSucc_rev r
  exact {
    dots i j := h.dots i.rev j.rev
    square r := by simpa using h.square r.rev
    distant {r s} hr := by
      have hs : (s.rev : ℕ) + 2 ≤ r.rev := by simp only [Fin.val_rev]; omega
      simpa [commute_iff_eq] using (h.distant hs).symm.eq
    braid {r s} hr := by
      have hs : (s.rev : ℕ) + 1 = r.rev := by simp only [Fin.val_rev]; omega
      simpa using congrArg Neg.neg (h.braid hs).symm
    commute_d_x r i h₀ h₁ := by
      apply Commute.neg_left
      apply h.commute_d_x
      · have hi : i ≠ BraidGroup.strandSucc r := by
          simpa only [ne_eq, Fin.ext_iff, BraidGroup.val_strandSucc] using h₁
        simpa only [← BraidGroup.strand_rev, ne_eq, Fin.ext_iff, BraidGroup.val_strand]
          using Fin.rev_inj.not.mpr hi
      · have hi : i ≠ BraidGroup.strand r := by
          simpa only [ne_eq, Fin.ext_iff, BraidGroup.val_strand] using h₀
        simpa only [← BraidGroup.strandSucc_rev, ne_eq, Fin.ext_iff, BraidGroup.val_strandSucc]
          using Fin.rev_inj.not.mpr hi
    x_mul_d r := by
      rw [← hstrandSucc, ← hstrand]
      simp only [mul_neg, neg_mul]
      rw [h.d_mul_x r.rev]
      abel
    d_mul_x r := by
      rw [← hstrandSucc, ← hstrand]
      simp only [mul_neg, neg_mul]
      rw [h.x_mul_d r.rev]
      abel
  }

private def strandRevHom : NilHeckeAlgebra R n →ₐ[R] NilHeckeAlgebra R n :=
  lift (fun i ↦ x i.rev) (fun r ↦ -d r.rev) relations.strandRev

private theorem strandRevHom_comp_self :
    (strandRevHom (R := R) (n := n)).comp strandRevHom = AlgHom.id R _ :=
  hom_ext (fun i ↦ by simp [strandRevHom])
    (fun r ↦ by simp [strandRevHom])

variable (R n) in
/-- Reversal of strand order, with a minus sign on crossings to preserve the dot relations. -/
def strandRevEquiv : NilHeckeAlgebra R n ≃ₐ[R] NilHeckeAlgebra R n :=
  AlgEquiv.ofAlgHom strandRevHom strandRevHom strandRevHom_comp_self strandRevHom_comp_self

/-- Strand reversal reverses dot positions. -/
@[simp]
theorem strandRevEquiv_x (i : Fin n) : strandRevEquiv R n (x i) = x i.rev := by
  simp [strandRevEquiv, AlgEquiv.ofAlgHom_apply, strandRevHom]

/-- Strand reversal reverses crossing positions and negates crossings. -/
@[simp]
theorem strandRevEquiv_d (r : Fin (n - 1)) : strandRevEquiv R n (d r) = -d r.rev := by
  simp [strandRevEquiv, AlgEquiv.ofAlgHom_apply, strandRevHom]

/-- Strand reversal is its own inverse. -/
@[simp]
theorem strandRevEquiv_symm : (strandRevEquiv R n).symm = strandRevEquiv R n :=
  AlgEquiv.ofAlgHom_symm ..

/-- Applying strand reversal twice restores the original element. -/
@[simp]
theorem strandRevEquiv_strandRevEquiv (a : NilHeckeAlgebra R n) :
    strandRevEquiv R n (strandRevEquiv R n a) = a := by
  simpa only [strandRevEquiv_symm] using (strandRevEquiv R n).symm_apply_apply a

/-- Horizontal reflection commutes with reversal of strand order. -/
@[simp]
theorem reverseOpEquiv_strandRevEquiv (a : NilHeckeAlgebra R n) :
    reverseOpEquiv R n (strandRevEquiv R n a) =
      op (strandRevEquiv R n (unop (reverseOpEquiv R n a))) := by
  have he : (reverseOpEquiv R n).toAlgHom.comp (strandRevEquiv R n).toAlgHom =
      (strandRevEquiv R n).toAlgHom.op.comp (reverseOpEquiv R n).toAlgHom :=
    hom_ext (fun i ↦ by simp) (fun r ↦ by simp)
  simpa only [AlgHom.comp_apply, AlgHom.op_apply_apply, AlgEquiv.toAlgHom_apply] using
    AlgHom.congr_fun he a

end TauCeti.NilHeckeAlgebra
