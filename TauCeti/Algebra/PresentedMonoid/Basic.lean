/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# Words in a presented monoid

The class in `PresentedMonoid rels` of the word `FreeMonoid.ofList l` is the product of the
generators listed by `l` (`PresentedMonoid.mk_ofList`). A function on words that is constant on
the classes of the congruence `conGen rels` descends to `PresentedMonoid rels`
(`PresentedMonoid.liftOn`), and its value on the class of a word is its value on the word
(`PresentedMonoid.liftOn_mk`). A property of elements can be proved by induction on the generators
(`PresentedMonoid.induction_on_of`), and every element other than `1` ends in a generator
(`PresentedMonoid.eq_one_or_exists_eq_mul_of`).
-/

public section

namespace PresentedMonoid

variable {α : Type*} {rels : FreeMonoid α → FreeMonoid α → Prop}

/-- The class of the word of a list is the product of the generators it lists. -/
theorem mk_ofList (l : List α) : mk rels (FreeMonoid.ofList l) = (l.map (of rels)).prod := by
  rw [show mk rels = FreeMonoid.lift (of rels) from
    FreeMonoid.hom_eq fun _ ↦ by rw [FreeMonoid.lift_eval_of, of], FreeMonoid.lift_ofList]

/-- Descend a function on words that is constant on the classes of `conGen rels` to the presented
monoid. This is `Con.liftOn` for `conGen rels`, since `PresentedMonoid rels` is defined to be the
quotient of `FreeMonoid α` by `conGen rels`. -/
protected def liftOn {β : Sort*} (x : PresentedMonoid rels) (f : FreeMonoid α → β)
    (h : ∀ w v, conGen rels w v → f w = f v) : β :=
  Con.liftOn (c := conGen rels) x f h

/-- A function descended with `PresentedMonoid.liftOn` takes its value on the class of a word to
its value on the word. -/
@[simp]
theorem liftOn_mk {β : Sort*} (w : FreeMonoid α) (f : FreeMonoid α → β)
    (h : ∀ w v, conGen rels w v → f w = f v) : (mk rels w).liftOn f h = f w :=
  Con.liftOn_coe (conGen rels) f h w

/-- Induction on the generators of a presented monoid: a property that holds for every generator
`of rels a` and for `1`, and that is preserved by multiplication, holds for every element. -/
@[elab_as_elim]
theorem induction_on_of {motive : PresentedMonoid rels → Prop} (x : PresentedMonoid rels)
    (of : ∀ a, motive (PresentedMonoid.of rels a)) (one : motive 1)
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x :=
  Submonoid.dense_induction (motive := motive) _ (closure_range_of rels)
    (by rintro _ ⟨a, rfl⟩; exact of a) one mul x

/-- Every element of a presented monoid other than `1` ends in a generator: it is `y * of rels a`
for some element `y` and some generator `a`. -/
theorem eq_one_or_exists_eq_mul_of (x : PresentedMonoid rels) :
    x = 1 ∨ ∃ (y : PresentedMonoid rels) (a : α), x = y * of rels a := by
  induction x using induction_on_of with
  | of a => exact .inr ⟨1, a, (one_mul _).symm⟩
  | one => exact .inl rfl
  | mul x y hx hy =>
    obtain rfl | ⟨z, a, rfl⟩ := hy
    · rwa [mul_one]
    · exact .inr ⟨x * z, a, (mul_assoc _ _ _).symm⟩

end PresentedMonoid
