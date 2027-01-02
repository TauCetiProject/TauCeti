/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in a monoidal preadditive category

In a monoidal preadditive category both adjoint mates are additive because they are built from
whiskering and composition. The right mate also sends powers of an endomorphism to powers of its
mate, so the mate of a nilpotent endomorphism is nilpotent.

In a monoidal `k`-linear category the Frobenius reciprocity bijections `tensorLeftHomEquiv` and
`tensorRightHomEquiv` are `k`-linear, so they compare dimensions of morphism spaces, for instance
of the multiplicity spaces of a fusion category.

## Main declarations

* `TauCeti.leftAdjointMate_add` and `TauCeti.leftAdjointMate_smul` give additivity and scalar
  linearity of the left adjoint mate.
* `TauCeti.rightAdjointMate_add`, `TauCeti.rightAdjointMate_sum`, and
  `TauCeti.rightAdjointMate_smul`: the right adjoint mate is
  additive, and `R`-linear in an `R`-linear monoidal category;
* `CategoryTheory.ExactPairing.rightMate_zero`, `CategoryTheory.ExactPairing.rightMate_add`,
  `CategoryTheory.ExactPairing.rightMate_sub`, and `CategoryTheory.ExactPairing.rightMate_smul`: the
  same for the right adjoint mate with respect to explicitly given exact pairings;
* `TauCeti.rightAdjointMateLinearEquiv`: the right adjoint mate as a `k`-linear equivalence
  `(X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ)`, with inverse the left adjoint mate;
* `TauCeti.rightAdjointMate_pow` and `IsNilpotent.rightAdjointMate`: the mate of a power is the
  power of the mate, so the mate of a nilpotent endomorphism is nilpotent;
* `TauCeti.tensorLeftHomLinearEquiv` and `TauCeti.tensorRightHomLinearEquiv`: Frobenius
  reciprocity as `k`-linear equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Endomorphism

variable {X : C} [HasRightDual X]

/-- The right adjoint mate of a power of an endomorphism is the same power of its mate in
`End Xᘁ`. -/
theorem rightAdjointMate_pow (f : X ⟶ X) (m : ℕ) :
    End.of (rightAdjointMate (End.of f ^ m).asHom) = End.of (rightAdjointMate f) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ', ← ih]; simp [comp_rightAdjointMate]

variable [Preadditive C]

/-- The right adjoint mate of a nilpotent endomorphism is nilpotent. -/
theorem _root_.IsNilpotent.rightAdjointMate {f : X ⟶ X} (hf : IsNilpotent (End.of f)) :
    IsNilpotent (End.of (CategoryTheory.rightAdjointMate f)) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  rw [← rightAdjointMate_pow, hn, End.zero_asHom]
  simp [CategoryTheory.rightAdjointMate]

end Endomorphism

variable [Preadditive C] [MonoidalPreadditive C]

section LeftAdjointMate

variable {X Y : C} [HasLeftDual X] [HasLeftDual Y]

/-- The left adjoint mate is additive. -/
@[simp]
theorem leftAdjointMate_add (f g : X ⟶ Y) : (ᘁ(f + g)) = (ᘁf) + (ᘁg) := by
  simp [leftAdjointMate]

/-- The left adjoint mate commutes with scalar multiplication. -/
@[simp]
theorem leftAdjointMate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (f : X ⟶ Y) : (ᘁ(r • f)) = r • (ᘁf) := by
  simp [leftAdjointMate]

end LeftAdjointMate

section Mate

variable {X Y : C} [HasRightDual X] [HasRightDual Y]

/-- The right adjoint mate is additive. -/
@[simp]
theorem rightAdjointMate_add (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate]

/-- Taking right adjoint mates commutes with finite sums. -/
@[simp]
theorem rightAdjointMate_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  simp [rightAdjointMate, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The right adjoint mate is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem rightAdjointMate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (f : X ⟶ Y) : (r • f)ᘁ = r • fᘁ := by
  simp [rightAdjointMate]

end Mate

section MateLinearEquiv

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] (X Y : C)
  [HasRightDual X] [HasRightDual Y]

/-- Taking right adjoint mates, as a linear isomorphism `(X ⟶ Y) ≃ (Yᘁ ⟶ Xᘁ)`. Its inverse is taking
left adjoint mates, where `X` and `Y` are the left duals of `Xᘁ` and `Yᘁ`. -/
def rightAdjointMateLinearEquiv : (X ⟶ Y) ≃ₗ[k] ((Yᘁ : C) ⟶ Xᘁ) where
  toFun f := fᘁ
  map_add' := rightAdjointMate_add
  map_smul' := rightAdjointMate_smul
  -- `X` is by definition the left dual of `Xᘁ` (`CategoryTheory.leftDual_rightDual`).
  invFun g := leftAdjointMate g
  left_inv := leftAdjointMate_rightAdjointMate
  right_inv := rightAdjointMate_leftAdjointMate

variable {X Y}

/-- The linear isomorphism `TauCeti.rightAdjointMateLinearEquiv` takes `f` to its right adjoint
mate. -/
@[simp]
theorem rightAdjointMateLinearEquiv_apply (f : X ⟶ Y) :
    rightAdjointMateLinearEquiv k X Y f = fᘁ := by
  rfl

/-- The inverse of `TauCeti.rightAdjointMateLinearEquiv` takes `g` to its left adjoint mate. -/
@[simp]
theorem rightAdjointMateLinearEquiv_symm_apply (g : (Yᘁ : C) ⟶ Xᘁ) :
    (rightAdjointMateLinearEquiv k X Y).symm g = leftAdjointMate g := by
  rfl

end MateLinearEquiv

section RightMate

open ExactPairing

variable {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')

-- `⟨X'⟩` and `⟨Y'⟩` make the given pairings the ambient ones, for which
-- `rightAdjointMate_eq_rightMate` identifies `rightAdjointMate` with `rightMate`.

omit [MonoidalPreadditive C] in
/-- The right adjoint mate of the zero morphism with respect to given exact pairings is zero. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_zero : rightMate pX pY 0 = 0 := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_zero C _ _ _ X Y ⟨X'⟩ ⟨Y'⟩

/-- The right adjoint mate with respect to given exact pairings is additive. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_add (f g : X ⟶ Y) :
    rightMate pX pY (f + g) = rightMate pX pY f + rightMate pX pY g := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_add C _ _ _ _ X Y ⟨X'⟩ ⟨Y'⟩ f g

/-- The right adjoint mate with respect to given exact pairings commutes with subtraction. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_sub (f g : X ⟶ Y) :
    rightMate pX pY (f - g) = rightMate pX pY f - rightMate pX pY g :=
  eq_sub_of_add_eq (by rw [← rightMate_add, sub_add_cancel])

/-- The right adjoint mate with respect to given exact pairings is `R`-linear in an `R`-linear
monoidal category. -/
@[simp]
theorem _root_.CategoryTheory.ExactPairing.rightMate_smul {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] (r : R) (f : X ⟶ Y) :
    rightMate pX pY (r • f) = r • rightMate pX pY f := by
  simpa only [rightAdjointMate_eq_rightMate] using
    @rightAdjointMate_smul C _ _ _ _ X Y ⟨X'⟩ ⟨Y'⟩ R _ _ _ r f

end RightMate

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Frobenius reciprocity `(Y' ⊗ X ⟶ Z) ≃ (X ⟶ Y ⊗ Z)` for an exact pairing of `Y` and `Y'`
(`CategoryTheory.tensorLeftHomEquiv`) is `k`-linear. -/
noncomputable def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' f g := by simp [tensorLeftHomEquiv]
    map_smul' r f := by simp [tensorLeftHomEquiv] }

/-- `TauCeti.tensorLeftHomLinearEquiv` acts as `CategoryTheory.tensorLeftHomEquiv`. -/
@[simp]
theorem tensorLeftHomLinearEquiv_apply (X Y Y' Z : C) [ExactPairing Y Y'] (f : Y' ⊗ X ⟶ Z) :
    tensorLeftHomLinearEquiv k X Y Y' Z f = tensorLeftHomEquiv X Y Y' Z f :=
  (rfl)

/-- The inverse of `TauCeti.tensorLeftHomLinearEquiv` acts as that of
`CategoryTheory.tensorLeftHomEquiv`. -/
@[simp]
theorem tensorLeftHomLinearEquiv_symm_apply (X Y Y' Z : C) [ExactPairing Y Y']
    (f : X ⟶ Y ⊗ Z) :
    (tensorLeftHomLinearEquiv k X Y Y' Z).symm f = (tensorLeftHomEquiv X Y Y' Z).symm f :=
  (rfl)

/-- Frobenius reciprocity `(X ⊗ Y ⟶ Z) ≃ (X ⟶ Z ⊗ Y')` for an exact pairing of `Y` and `Y'`
(`CategoryTheory.tensorRightHomEquiv`) is `k`-linear. -/
noncomputable def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' f g := by simp [tensorRightHomEquiv]
    map_smul' r f := by simp [tensorRightHomEquiv] }

/-- `TauCeti.tensorRightHomLinearEquiv` acts as `CategoryTheory.tensorRightHomEquiv`. -/
@[simp]
theorem tensorRightHomLinearEquiv_apply (X Y Y' Z : C) [ExactPairing Y Y'] (f : X ⊗ Y ⟶ Z) :
    tensorRightHomLinearEquiv k X Y Y' Z f = tensorRightHomEquiv X Y Y' Z f :=
  (rfl)

/-- The inverse of `TauCeti.tensorRightHomLinearEquiv` acts as that of
`CategoryTheory.tensorRightHomEquiv`. -/
@[simp]
theorem tensorRightHomLinearEquiv_symm_apply (X Y Y' Z : C) [ExactPairing Y Y']
    (f : X ⟶ Z ⊗ Y') :
    (tensorRightHomLinearEquiv k X Y Y' Z).symm f = (tensorRightHomEquiv X Y Y' Z).symm f :=
  (rfl)

end Linear

end TauCeti
