/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Congruence.Quotient
public import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# Witt groups of types with a sum and metabolic elements

Let `α` be a type with an equivalence relation, called isometry, and with an operation `add` which
makes the isometry classes a commutative monoid. Suppose that some elements of `α` are called
metabolic, that these are stable under isometry and sums, and that `add x (neg x)` is metabolic for
every `x`. The **Witt group** is the quotient of the monoid of isometry classes by the submonoid of
metabolic ones. It is a group, in which `neg x` represents the negative of the class of `x`.

The example to have in mind is a type of nonsingular forms, with isometry, orthogonal sums and the
forms which have a Lagrangian. Here `α` is not a monoid, since the laws only hold up to isometry.

The Witt group is universal among additive invariants which vanish on metabolic elements
(`TauCeti.WittData.lift`). Their invariance under isometry need not be assumed
(`TauCeti.WittData.eq_of_rel`).

## Main definitions

* `TauCeti.WittData α`: the relation, the operations and the metabolic elements.
* `TauCeti.WittData.metabolic`: the submonoid of classes of metabolic elements.
* `TauCeti.WittData.WittGroup`: the Witt group, with the class `TauCeti.WittData.classOf` of an
  element.
* `TauCeti.WittData.lift`: its universal property.

## Main results

* `TauCeti.WittData.classOf_eq_classOf_iff`, `TauCeti.WittData.classOf_eq_zero_iff`: criteria for
  equality and vanishing of classes.
-/

public section

namespace TauCeti

/-- The data defining a **Witt group**: an equivalence relation on a type `α`, called isometry, with
an operation `add` which is commutative, associative and unital up to isometry, and a predicate
`IsMetabolic` which is stable under isometry and sums and holds for `zero` and every
`add x (neg x)`. -/
@[ext]
structure WittData (α : Type*) where
  /-- The equivalence relation of isometry. -/
  setoid : Setoid α
  /-- The zero element. -/
  zero : α
  /-- The sum of two elements. -/
  add : α → α → α
  /-- The negative of an element. -/
  neg : α → α
  /-- The metabolic elements. -/
  IsMetabolic : α → Prop
  /-- Sums respect isometry. -/
  add_congr {x x' y y' : α} : setoid x x' → setoid y y' → setoid (add x y) (add x' y')
  /-- Sums are commutative up to isometry. -/
  add_comm (x y : α) : setoid (add x y) (add y x)
  /-- Sums are associative up to isometry. -/
  add_assoc (x y z : α) : setoid (add (add x y) z) (add x (add y z))
  /-- The zero element is a left unit up to isometry. -/
  zero_add (x : α) : setoid (add zero x) x
  /-- Elements isometric to a metabolic one are metabolic. -/
  isMetabolic_congr {x y : α} : IsMetabolic x → setoid x y → IsMetabolic y
  /-- The zero element is metabolic. -/
  isMetabolic_zero : IsMetabolic zero
  /-- Sums of metabolic elements are metabolic. -/
  isMetabolic_add {x y : α} : IsMetabolic x → IsMetabolic y → IsMetabolic (add x y)
  /-- The sum of an element and its negative is metabolic. -/
  isMetabolic_add_neg (x : α) : IsMetabolic (add x (neg x))

namespace WittData

variable {α : Type*} (D : WittData α)

/-! ### Isometry classes -/

/-- The type of **isometry classes** of elements. -/
abbrev IsometryClass : Type _ :=
  Quotient D.setoid

/-- Isometry classes form a commutative monoid under the sum of representatives. -/
@[no_expose] instance addCommMonoidIsometryClass : AddCommMonoid D.IsometryClass :=
  Quotient.addCommMonoidOfRel D.zero D.add D.add_congr D.add_comm D.add_assoc D.zero_add

/-- The isometry class of the zero element is zero. -/
@[simp]
theorem isometryClass_mk_zero : Quotient.mk D.setoid D.zero = 0 :=
  (rfl)

/-- The isometry class of a sum is the sum of the isometry classes. -/
@[simp]
theorem isometryClass_mk_add (x y : α) :
    Quotient.mk D.setoid (D.add x y) = Quotient.mk D.setoid x + Quotient.mk D.setoid y :=
  (rfl)

/-- The submonoid of isometry classes of **metabolic** elements. -/
def metabolic : AddSubmonoid D.IsometryClass where
  carrier := {c | ∃ x, D.IsMetabolic x ∧ Quotient.mk D.setoid x = c}
  zero_mem' := ⟨D.zero, D.isMetabolic_zero, D.isometryClass_mk_zero⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨D.add x y, D.isMetabolic_add hx hy, D.isometryClass_mk_add x y⟩

variable {D}

/-- An isometry class lies in `metabolic` if and only if it is the class of a metabolic element. -/
theorem mem_metabolic_iff {c : D.IsometryClass} :
    c ∈ D.metabolic ↔ ∃ x, D.IsMetabolic x ∧ Quotient.mk D.setoid x = c :=
  Iff.rfl

/-- The class of an element lies in `metabolic` if and only if the element is metabolic. -/
@[simp]
theorem mk_mem_metabolic_iff {x : α} :
    Quotient.mk D.setoid x ∈ D.metabolic ↔ D.IsMetabolic x :=
  ⟨fun ⟨_, hy, h⟩ ↦ D.isMetabolic_congr hy (Quotient.exact h), fun h ↦ ⟨x, h, rfl⟩⟩

/-! ### The Witt group -/

variable (D) in
/-- The **Witt group**: the quotient of the commutative monoid of isometry classes by the submonoid
of metabolic ones. -/
def WittGroup : Type _ :=
  D.metabolic.quotientAddCon.Quotient

/-- The group structure is induced by the sum of representatives. Negatives are computed by
`TauCeti.WittData.classOf_neg`. -/
@[no_expose] noncomputable instance : AddCommGroup D.WittGroup :=
  AddSubmonoid.quotientAddConAddCommGroup <| Quotient.ind fun x ↦
    ⟨Quotient.mk D.setoid (D.neg x), by
      rw [← isometryClass_mk_add, mk_mem_metabolic_iff]
      exact D.isMetabolic_add_neg x⟩

/-- The quotient map from isometry classes to the Witt group. By definition, the group and its
addition are those of the quotient by the congruence defined by `metabolic`. -/
private def ofIsometryClass : D.IsometryClass →+ D.WittGroup :=
  D.metabolic.quotientAddCon.mk'

variable (D) in
/-- The class of an element in the Witt group. -/
def classOf (x : α) : D.WittGroup :=
  ofIsometryClass (Quotient.mk D.setoid x)

/-- The quotient map takes the isometry class of `x` to the class of `x`, by definition. -/
private lemma ofIsometryClass_apply (x : α) :
    ofIsometryClass (Quotient.mk D.setoid x) = D.classOf x :=
  rfl

/-- Every element of the Witt group is the class of an element of `α`. -/
theorem classOf_surjective : Function.Surjective D.classOf :=
  -- By definition, `classOf` is the composite of the two quotient maps.
  AddCon.mk'_surjective.comp Quotient.mk_surjective

variable {x y : α}

/-- Two elements have the same class in the Witt group if and only if they become isometric after
adding metabolic elements. -/
theorem classOf_eq_classOf_iff : D.classOf x = D.classOf y ↔
    ∃ a b, D.IsMetabolic a ∧ D.IsMetabolic b ∧ D.setoid (D.add x a) (D.add y b) := by
  -- By definition, `classOf x` is the class of `⟦x⟧` in the quotient by `quotientAddCon`.
  refine (AddCon.eq _).trans (AddSubmonoid.quotientAddCon_rel_iff.trans ?_)
  simp only [Quotient.mk_surjective.exists, mk_mem_metabolic_iff, ← isometryClass_mk_add,
    Quotient.eq, exists_and_left]

/-- Isometric elements have the same class in the Witt group. -/
theorem classOf_eq_classOf_of_rel (h : D.setoid x y) : D.classOf x = D.classOf y :=
  congrArg ofIsometryClass (Quotient.sound h)

/-- The class of a sum is the sum of the classes. -/
@[simp]
theorem classOf_add (x y : α) : D.classOf (D.add x y) = D.classOf x + D.classOf y := by
  simp only [← ofIsometryClass_apply, isometryClass_mk_add, map_add]

/-- The class of the zero element is zero. -/
@[simp]
theorem classOf_zero : D.classOf D.zero = 0 := by
  rw [← ofIsometryClass_apply, isometryClass_mk_zero, map_zero]

/-- The class of an element vanishes if and only if the element becomes metabolic after adding a
metabolic element. -/
theorem classOf_eq_zero_iff :
    D.classOf x = 0 ↔ ∃ a, D.IsMetabolic a ∧ D.IsMetabolic (D.add x a) := by
  rw [← classOf_zero, classOf_eq_classOf_iff]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, ha, D.isMetabolic_congr hb (D.setoid.trans (D.setoid.symm (D.zero_add b))
      (D.setoid.symm h))⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, _, ha, h, D.setoid.symm (D.zero_add _)⟩

/-- The class of a metabolic element is zero. -/
theorem classOf_eq_zero_of_isMetabolic (h : D.IsMetabolic x) : D.classOf x = 0 :=
  classOf_eq_zero_iff.2 ⟨D.zero, D.isMetabolic_zero, D.isMetabolic_add h D.isMetabolic_zero⟩

/-- The class of the negative of an element is the negative of its class. -/
@[simp]
theorem classOf_neg (x : α) : D.classOf (D.neg x) = -D.classOf x :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← classOf_add, classOf_eq_zero_of_isMetabolic (D.isMetabolic_add_neg x)]

section Lift

variable {A : Type*} [AddCommMonoid A]

/-- An additive invariant which vanishes on metabolic elements is invariant under isometry: if `x`
and `y` are isometric, both `add x (neg y)` and `add y (neg y)` are metabolic. -/
theorem eq_of_rel (f : α → A) (hf : ∀ x y, f (D.add x y) = f x + f y)
    (hf₀ : ∀ x, D.IsMetabolic x → f x = 0) (h : D.setoid x y) : f x = f y := by
  have hx : f x + f (D.neg y) = 0 := by
    rw [← hf]
    exact hf₀ _ <| D.isMetabolic_congr (D.isMetabolic_add_neg y) <|
      D.add_congr (D.setoid.symm h) (D.setoid.refl _)
  have hy : f (D.neg y) + f y = 0 := by
    rw [_root_.add_comm, ← hf, hf₀ _ (D.isMetabolic_add_neg y)]
  exact left_neg_eq_right_neg hx hy

/-- **The universal property of the Witt group.** An invariant with values in a commutative monoid
which is additive and vanishes on metabolic elements factors through the Witt group. -/
def lift (f : α → A) (hf : ∀ x y, f (D.add x y) = f x + f y)
    (hf₀ : ∀ x, D.IsMetabolic x → f x = 0) : D.WittGroup →+ A :=
  D.metabolic.quotientAddCon.lift
    (Quotient.liftAddMonoidHom D.isometryClass_mk_zero D.isometryClass_mk_add f
      (fun _ _ ↦ eq_of_rel f hf hf₀) (hf₀ _ D.isMetabolic_zero) hf) <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun c hc ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_metabolic_iff.1 hc
      rw [AddMonoidHom.mem_mker, Quotient.liftAddMonoidHom_mk, hf₀ x hx]

/-- The homomorphism induced by an additive invariant `f` takes the class of `x` to `f x`. -/
@[simp]
theorem lift_classOf (f : α → A) (hf : ∀ x y, f (D.add x y) = f x + f y)
    (hf₀ : ∀ x, D.IsMetabolic x → f x = 0) (x : α) : lift f hf hf₀ (D.classOf x) = f x :=
  -- By definition, `classOf x` is the class of `⟦x⟧` in the quotient by `quotientAddCon`.
  (AddCon.lift_mk' _ _).trans (Quotient.liftAddMonoidHom_mk _ _ f _ _ hf x)

/-- Homomorphisms out of the Witt group agree if they agree on classes of elements. -/
@[ext]
theorem hom_ext {f g : D.WittGroup →+ A} (h : ∀ x, f (D.classOf x) = g (D.classOf x)) : f = g :=
  AddMonoidHom.ext (classOf_surjective.forall.2 h)

end Lift

end WittData

end TauCeti
