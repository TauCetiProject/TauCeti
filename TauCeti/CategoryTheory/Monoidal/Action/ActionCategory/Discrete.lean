/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic

/-!
# Action categories of discrete monoidal categories

Let the discrete monoidal category `Discrete M` of a monoid `M` act on the left on a discrete
category `Discrete α`. A morphism of the action category `⟨Discrete M, Discrete α⟩` is determined
by the object of `Discrete M` translating its source
(`TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff_of_discrete`). If `M` acts on `α` by the
action that `⊙ₗ` induces on objects, `⟨m⟩ ⊙ₗ ⟨a⟩ = ⟨m • a⟩`, then `⟨Discrete M, Discrete α⟩` is
isomorphic to Mathlib's action category `ActionCategory M α`, in which a morphism `a ⟶ b` is an
element `m` with `m • a = b` (`TauCeti.MonoidalActionCategory.actionCategoryEquivalence`, an
equivalence whose unit and counit are identities). A translation arrow `⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩`
corresponds to the element `m`, and on both sides the composite of `m` followed by `n` is `n * m`.

For the trivial monoidal category `Discrete PUnit` acting on any category `X`, the inclusion
`X ⥤ ⟨Discrete PUnit, X⟩` is an equivalence.

If `M` is right cancellative, then the action category of `Discrete M` acting on itself by
tensoring is thin. For the monoid `ℕ` under addition, written as `Discrete (Multiplicative ℕ)`,
it is the poset `ℕ` (`TauCeti.MonoidalActionCategory.multiplicativeNatEquivalence`): there is a
morphism `m ⟶ n` exactly when `m ≤ n`, so it is not the discrete category `ℕ`. Its classifying
space is contractible since `Discrete (Multiplicative ℕ)` is a groupoid, so that `0` is initial
(`TauCeti.MonoidalActionCategory.isInitialUnit`).

## Main definitions

* `TauCeti.MonoidalActionCategory.toActionCategory`: the functor
  `⟨Discrete M, Discrete α⟩ ⥤ ActionCategory M α`.
* `TauCeti.MonoidalActionCategory.ofActionCategory`: its inverse.
* `TauCeti.MonoidalActionCategory.actionCategoryEquivalence`: the isomorphism of categories they
  form, as an equivalence with identity unit and counit.
* `TauCeti.MonoidalActionCategory.multiplicativeNatEquivalence`: the isomorphism of the action
  category of `ℕ` acting on itself by addition with the poset `ℕ`.

## Main results

* `TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff_of_discrete`: a morphism of
  `⟨Discrete M, Discrete α⟩` is determined by the translating object.
* `TauCeti.MonoidalActionCategory.nonempty_hom_multiplicativeNat_iff`: in the action category of
  `ℕ` acting on itself by addition, there is a morphism `m ⟶ n` exactly when `m ≤ n`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.7, p. IV.41.
-/

public section

universe u v

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.MonoidalActionCategory

variable {M : Type u} [Monoid M]

section Discrete

variable {α : Type v} [MonoidalLeftAction (Discrete M) (Discrete α)]

/-- In the action category of `Discrete M` acting on a discrete category, two translation arrows
represent the same morphism exactly when they translate by the same object. -/
lemma homMk_eq_homMk_iff_of_discrete {x y : MonoidalActionCategory (Discrete M) (Discrete α)}
    {s t : Discrete M} (φ : s ⊙ₗ x.of ⟶ y.of) (ψ : t ⊙ₗ x.of ⟶ y.of) :
    homMk s φ = homMk t ψ ↔ s = t :=
  (homMk_eq_homMk_iff φ ψ).trans
    ⟨fun ⟨e, _⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom),
      fun hst ↦ ⟨eqToIso hst, Subsingleton.elim _ _⟩⟩

section ActionCategory

variable [MulAction M α]
  (h : ∀ (m : M) (a : α), ((⟨m⟩ : Discrete M) ⊙ₗ (⟨a⟩ : Discrete α)).as = m • a)

/-- The functor from `⟨Discrete M, Discrete α⟩` to Mathlib's action category, sending the
morphism represented by a translation arrow `⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩` to `m`. -/
def toActionCategory : MonoidalActionCategory (Discrete M) (Discrete α) ⥤ ActionCategory M α where
  obj x := (x.of.as : ActionCategory M α)
  map {x y} := homLift (fun s φ ↦ Functor.Elements.homMk s.as
      ((h s.as x.of.as).symm.trans (Discrete.eq_of_hom φ)))
    fun _ _ e _ ↦ Functor.Elements.Hom.ext (Discrete.eq_of_hom e.hom)
  map_id _ := Functor.Elements.Hom.ext (by simp [id_eq_homMk])
  map_comp f g := by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    exact Functor.Elements.Hom.ext (by simp)

/-- The comparison functor sends an object `⟨a⟩` to the element `a`. -/
@[simp]
lemma toActionCategory_obj (x : MonoidalActionCategory (Discrete M) (Discrete α)) :
    (toActionCategory h).obj x = (x.of.as : ActionCategory M α) :=
  (rfl)

/-- The comparison functor sends the morphism represented by a translation arrow
`⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩` to `m`. -/
@[simp]
lemma toActionCategory_map_homMk {x y : MonoidalActionCategory (Discrete M) (Discrete α)}
    (s : Discrete M) (φ : s ⊙ₗ x.of ⟶ y.of) :
    ((toActionCategory h).map (homMk s φ)).hom = s.as :=
  (rfl)

/-- The functor from Mathlib's action category to `⟨Discrete M, Discrete α⟩`, sending a
morphism `m : a ⟶ b` with `m • a = b` to the morphism represented by the translation arrow
`⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩`. -/
def ofActionCategory : ActionCategory M α ⥤ MonoidalActionCategory (Discrete M) (Discrete α) where
  obj x := ⟨⟨x.val⟩⟩
  map f := homMk ⟨f.hom⟩ (eqToHom (Discrete.ext ((h _ _).trans f.map_val)))
  map_id _ := (homMk_eq_homMk_iff_of_discrete _ _).2 rfl
  map_comp _ _ := (homMk_eq_homMk_iff_of_discrete _ _).2 rfl

/-- The functor from Mathlib's action category sends an element `a` to the object `⟨a⟩`. -/
@[simp]
lemma ofActionCategory_obj (x : ActionCategory M α) : (ofActionCategory h).obj x = ⟨⟨x.val⟩⟩ :=
  (rfl)

/-- The functor from Mathlib's action category sends a morphism `m : a ⟶ b` to the morphism
represented by the translation arrow `⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩`. -/
@[simp]
lemma ofActionCategory_map {x y : ActionCategory M α} (f : x ⟶ y) :
    (ofActionCategory h).map f = homMk ⟨f.hom⟩ (eqToHom (by
      rw [ofActionCategory_obj, ofActionCategory_obj]
      exact Discrete.ext ((h _ _).trans f.map_val))) :=
  (rfl)

/-- The action category of `Discrete M` acting on `Discrete α` is isomorphic to Mathlib's action
category `ActionCategory M α`: the functors `toActionCategory` and `ofActionCategory` are mutually
inverse, so this equivalence has identities as unit and counit. -/
def actionCategoryEquivalence :
    MonoidalActionCategory (Discrete M) (Discrete α) ≌ ActionCategory M α where
  functor := toActionCategory h
  inverse := ofActionCategory h
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    induction f using hom_induction with
    | homMk s φ => exact (homMk_eq_homMk_iff_of_discrete _ _).2 (Discrete.ext (by simp))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    Functor.Elements.Hom.ext (show (1 : M) * f.hom = f.hom * 1 by rw [one_mul, mul_one])
  functor_unitIso_comp _ := Functor.Elements.Hom.ext (show (1 : M) * 1 = 1 from mul_one 1)

/-- The functor of `actionCategoryEquivalence` is `toActionCategory`. -/
@[simp]
lemma actionCategoryEquivalence_functor :
    (actionCategoryEquivalence h).functor = toActionCategory h :=
  (rfl)

/-- The inverse of `actionCategoryEquivalence` is `ofActionCategory`. -/
@[simp]
lemma actionCategoryEquivalence_inverse :
    (actionCategoryEquivalence h).inverse = ofActionCategory h :=
  (rfl)

/-- The equivalence `actionCategoryEquivalence` sends the morphism represented by a translation
arrow `⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩` to `m`. -/
@[simp]
lemma actionCategoryEquivalence_functor_map_homMk
    {x y : MonoidalActionCategory (Discrete M) (Discrete α)} (s : Discrete M)
    (φ : s ⊙ₗ x.of ⟶ y.of) :
    ((actionCategoryEquivalence h).functor.map (homMk s φ)).hom = s.as :=
  (rfl)

/-- The inverse of `actionCategoryEquivalence` sends a morphism `m : a ⟶ b` to the morphism
represented by the translation arrow `⟨m⟩ ⊙ₗ ⟨a⟩ ⟶ ⟨b⟩`. -/
@[simp]
lemma actionCategoryEquivalence_inverse_map {x y : ActionCategory M α} (f : x ⟶ y) :
    (actionCategoryEquivalence h).inverse.map f = homMk ⟨f.hom⟩ (eqToHom (by
      rw [actionCategoryEquivalence_inverse, ofActionCategory_obj, ofActionCategory_obj]
      exact Discrete.ext ((h _ _).trans f.map_val))) :=
  (rfl)

end ActionCategory

end Discrete

/-- The trivial monoidal category acting on `X`: the inclusion `X ⥤ ⟨Discrete PUnit, X⟩` is an
equivalence of categories. -/
instance {X : Type*} [Category* X] [MonoidalLeftAction (Discrete PUnit) X] :
    (inclusion (Discrete PUnit) X).IsEquivalence :=
  isEquivalence_inclusion fun _ ↦ ⟨eqToIso (Subsingleton.elim _ _)⟩

section SelfAction

/-- If the monoid `M` is right cancellative, then the action category of `Discrete M` acting on
itself by tensoring is thin: a translation arrow `⟨m⟩ ⊗ ⟨a⟩ ⟶ ⟨b⟩` forces `m * a = b`, which
determines `m`. -/
instance [IsRightCancelMul M] :
    Quiver.IsThin (MonoidalActionCategory (Discrete M) (Discrete M)) :=
  fun _ _ ↦ ⟨fun f g ↦ by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    refine (homMk_eq_homMk_iff_of_discrete _ _).2 (Discrete.ext ?_)
    have hs := Discrete.eq_of_hom φ
    have ht := Discrete.eq_of_hom ψ
    simp only [selfLeftAction_actionObj, Discrete.monoidal_tensorObj_as] at hs ht
    exact mul_right_cancel (hs.trans ht.symm)⟩

/-- In the action category of the monoid `ℕ` under addition acting on itself, a morphism `x ⟶ y`
shows `x ≤ y`. -/
private lemma toAdd_le_toAdd_of_hom {x y : MonoidalActionCategory (Discrete (Multiplicative ℕ))
    (Discrete (Multiplicative ℕ))} (f : x ⟶ y) : x.of.as.toAdd ≤ y.of.as.toAdd := by
  induction f using hom_induction with
  | homMk s φ =>
    have := congrArg Multiplicative.toAdd (Discrete.eq_of_hom φ)
    simp only [selfLeftAction_actionObj, Discrete.monoidal_tensorObj_as, toAdd_mul] at this
    omega

/-- The action category of the monoid `ℕ` under addition acting on itself is isomorphic to the
poset `ℕ`: the equivalence sends the object `n` to `n`, and its unit and counit are identities.
A morphism `m ⟶ n` with `m ≤ n` is represented by translation by `n - m`. -/
def multiplicativeNatEquivalence :
    MonoidalActionCategory (Discrete (Multiplicative ℕ)) (Discrete (Multiplicative ℕ)) ≌ ℕ where
  functor :=
    { obj x := x.of.as.toAdd
      map f := homOfLE (toAdd_le_toAdd_of_hom f) }
  inverse :=
    { obj n := ⟨⟨.ofAdd n⟩⟩
      map {m n} f := homMk ⟨.ofAdd (n - m)⟩
        (eqToHom (Discrete.ext (congrArg Multiplicative.ofAdd (Nat.sub_add_cancel (leOfHom f)))))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The equivalence `multiplicativeNatEquivalence` sends the object `n` to `n`. -/
@[simp]
lemma multiplicativeNatEquivalence_functor_obj
    (x : MonoidalActionCategory (Discrete (Multiplicative ℕ)) (Discrete (Multiplicative ℕ))) :
    multiplicativeNatEquivalence.functor.obj x = x.of.as.toAdd :=
  (rfl)

/-- The inverse of `multiplicativeNatEquivalence` sends `n` to the object `n`. -/
@[simp]
lemma multiplicativeNatEquivalence_inverse_obj (n : ℕ) :
    multiplicativeNatEquivalence.inverse.obj n = ⟨⟨.ofAdd n⟩⟩ :=
  (rfl)

/-- The inverse of `multiplicativeNatEquivalence` sends the morphism `m ⟶ n` of the poset `ℕ` to
the morphism represented by translation by `n - m`. -/
@[simp]
lemma multiplicativeNatEquivalence_inverse_map {m n : ℕ} (f : m ⟶ n) :
    multiplicativeNatEquivalence.inverse.map f = homMk ⟨.ofAdd (n - m)⟩ (eqToHom (by
      rw [multiplicativeNatEquivalence_inverse_obj, multiplicativeNatEquivalence_inverse_obj]
      exact Discrete.ext (congrArg Multiplicative.ofAdd (Nat.sub_add_cancel (leOfHom f))))) :=
  (rfl)

/-- In the action category of the monoid `ℕ` under addition acting on itself, there is a
morphism `m ⟶ n` exactly when `m ≤ n`; so it is not the discrete category `ℕ`. -/
theorem nonempty_hom_multiplicativeNat_iff (m n : ℕ) :
    Nonempty ((⟨⟨.ofAdd m⟩⟩ : MonoidalActionCategory (Discrete (Multiplicative ℕ))
      (Discrete (Multiplicative ℕ))) ⟶ ⟨⟨.ofAdd n⟩⟩) ↔ m ≤ n :=
  ⟨fun ⟨f⟩ ↦ toAdd_le_toAdd_of_hom f,
    fun hmn ↦ ⟨multiplicativeNatEquivalence.inverse.map (homOfLE hmn)⟩⟩

end SelfAction

end TauCeti.MonoidalActionCategory
