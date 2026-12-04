/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Abel

/-!
# Diagram reflections of the nilHecke algebra

Reflection across a horizontal line fixes dots and crossings and reverses multiplication.
It gives an involutive algebra equivalence with the opposite algebra, allowing left and right
nilHecke module statements to be transported to each other.

Reversing the order of the strands gives a second involution, sending `x i` to `x i.rev`
and `d r` to `-d r.rev`. The minus sign is required by the dot-crossing relations.
The two reflections commute. Both constructions use the presentation over an arbitrary
commutative coefficient ring, including zero strands and rings with zero divisors.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke presentation and diagram reflections.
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

private def reflectionHom : NilHeckeAlgebra R n →ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  lift (fun i ↦ op (x i)) (fun r ↦ op (d r)) relations.op

private theorem reflectionHom_x (i : Fin n) :
    reflectionHom (x (R := R) i) = op (x i) := lift_x _ i

private theorem reflectionHom_d (r : Fin (n - 1)) :
    reflectionHom (d (R := R) r) = op (d r) := lift_d _ r

private theorem reflectionHom_comp_self :
    (AlgHom.opComm (reflectionHom (R := R) (n := n))).comp reflectionHom = AlgHom.id R _ :=
  hom_ext (fun i ↦ by simp [AlgHom.opComm, reflectionHom_x])
    (fun r ↦ by simp [AlgHom.opComm, reflectionHom_d])

variable (R n) in
/-- Horizontal diagram reflection: the anti-involution fixing all dots and crossings,
bundled as an algebra equivalence with the opposite algebra. -/
def reflection : NilHeckeAlgebra R n ≃ₐ[R] (NilHeckeAlgebra R n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reflectionHom (AlgHom.opComm reflectionHom)
    (AlgHom.ext fun a ↦ unop_injective <| by
      simpa [AlgHom.opComm] using
        AlgHom.congr_fun (reflectionHom_comp_self (R := R) (n := n)) (unop a))
    reflectionHom_comp_self

/-- Horizontal reflection fixes each dot. -/
@[simp]
theorem reflection_x (i : Fin n) : reflection R n (x i) = op (x i) :=
  reflectionHom_x i

/-- Horizontal reflection fixes each crossing. -/
@[simp]
theorem reflection_d (r : Fin (n - 1)) : reflection R n (d r) = op (d r) :=
  reflectionHom_d r

/-- Reflecting twice restores the original element. -/
@[simp]
theorem reflection_unop_reflection (a : NilHeckeAlgebra R n) :
    reflection R n (unop (reflection R n a)) = op a := by
  apply unop_injective
  simpa [reflection, AlgHom.opComm] using
    AlgHom.congr_fun (reflectionHom_comp_self (R := R) (n := n)) a

/-- The inverse equivalence is horizontal reflection read in the opposite algebra. -/
@[simp]
theorem reflection_symm_apply (a : (NilHeckeAlgebra R n)ᵐᵒᵖ) :
    (reflection R n).symm a = unop (reflection R n (unop a)) := by
  apply (reflection R n).injective
  simp

private theorem rev_dot_left (r : Fin (n - 1)) :
    (⟨r, by omega⟩ : Fin n).rev = ⟨r.rev + 1, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.val_rev]
  have := r.isLt
  omega

private theorem rev_dot_right (r : Fin (n - 1)) :
    (⟨r + 1, by omega⟩ : Fin n).rev = ⟨r.rev, by omega⟩ := by
  apply Fin.ext
  simp only [Fin.val_rev]
  have := r.isLt
  omega

/-- Reversing the strands and negating crossings preserves the nilHecke relations. -/
theorem Relations.strandRev {A : Type*} [Ring A] {X : Fin n → A} {D : Fin (n - 1) → A}
    (h : Relations X D) : Relations (fun i ↦ X i.rev) (fun r ↦ -D r.rev) where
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
    · simp only [Fin.val_rev]; have := i.isLt; have := r.isLt; omega
    · simp only [Fin.val_rev]; have := i.isLt; have := r.isLt; omega
  x_mul_d r := by
    simp only [rev_dot_left, rev_dot_right, mul_neg, neg_mul]
    rw [h.d_mul_x r.rev]
    abel
  d_mul_x r := by
    simp only [rev_dot_left, rev_dot_right, mul_neg, neg_mul]
    rw [h.x_mul_d r.rev]
    abel

private def strandRevHom : NilHeckeAlgebra R n →ₐ[R] NilHeckeAlgebra R n :=
  lift (fun i ↦ x i.rev) (fun r ↦ -d r.rev) relations.strandRev

private theorem strandRevHom_x (i : Fin n) :
    strandRevHom (x (R := R) i) = x i.rev := lift_x _ i

private theorem strandRevHom_d (r : Fin (n - 1)) :
    strandRevHom (d (R := R) r) = -d r.rev := lift_d _ r

private theorem strandRevHom_comp_self :
    (strandRevHom (R := R) (n := n)).comp strandRevHom = AlgHom.id R _ :=
  hom_ext (fun i ↦ by simp [strandRevHom_x])
    (fun r ↦ by simp [strandRevHom_d])

variable (R n) in
/-- Reversal of strand order, with a minus sign on crossings to preserve the dot relations. -/
def strandRev : NilHeckeAlgebra R n ≃ₐ[R] NilHeckeAlgebra R n :=
  AlgEquiv.ofAlgHom strandRevHom strandRevHom strandRevHom_comp_self strandRevHom_comp_self

/-- Strand reversal reverses dot positions. -/
@[simp]
theorem strandRev_x (i : Fin n) : strandRev R n (x i) = x i.rev := strandRevHom_x i

/-- Strand reversal reverses crossing positions and negates crossings. -/
@[simp]
theorem strandRev_d (r : Fin (n - 1)) : strandRev R n (d r) = -d r.rev := strandRevHom_d r

/-- Strand reversal is its own inverse. -/
@[simp]
theorem strandRev_symm : (strandRev R n).symm = strandRev R n :=
  AlgEquiv.ofAlgHom_symm ..

/-- Applying strand reversal twice restores the original element. -/
@[simp]
theorem strandRev_strandRev (a : NilHeckeAlgebra R n) : strandRev R n (strandRev R n a) = a := by
  simpa only [strandRev_symm] using (strandRev R n).symm_apply_apply a

/-- Horizontal reflection commutes with reversal of strand order. -/
theorem reflection_strandRev (a : NilHeckeAlgebra R n) :
    reflection R n (strandRev R n a) = op (strandRev R n (unop (reflection R n a))) := by
  have he : (reflection R n).toAlgHom.comp (strandRev R n).toAlgHom =
      (strandRev R n).toAlgHom.op.comp (reflection R n).toAlgHom :=
    hom_ext (fun i ↦ by simp) (fun r ↦ by simp)
  exact AlgHom.congr_fun he a

end TauCeti.NilHeckeAlgebra
