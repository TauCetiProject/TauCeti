/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Iterated integral cup products with coefficients in `ULift ℤ`

Euler classes of real and complex vector bundles (`TauCeti.complexEulerClass`) live in the
singular cohomology of the base with chain coefficients and cochain values the copy `ULift ℤ` of
the integers, and the Whitney product formula multiplies them by the cup product along the
isomorphism `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`, `a ⊗ b ↦ a b` (`ModuleCat.uliftTensorSelfIso`).

This file defines the iterated cup product `c₀ ⌣ (c₁ ⌣ (⋯ ⌣ c_r))` of `r + 1` classes of degree
two in this convention, nested to the right, as a multilinear map
`(H²(X; ℤ))^(r + 1) → H^(2r + 2)(X; ℤ)` (`TopCat.degreeTwoCupMultilinear`), and proves that it is
natural in `X` (`TopCat.singularCohomologyMap_degreeTwoCupMultilinear`). The target degree
`2r + 2` is the degree of the Euler class of a complex vector bundle of rank `r + 1`, so the
iterated product of the first Chern classes of `r + 1` line bundles is directly comparable with
the Euler class of their direct sum.

## Main definitions

* `TopCat.degreeTwoCupMultilinear X r`: the iterated cup product of `r + 1` classes of degree two.

## Main results

* `TopCat.degreeTwoCupMultilinear_zero_apply`: the product of one class is that class.
* `TopCat.degreeTwoCupMultilinear_succ_apply`: the product of `r + 2` classes is the cup product of
  the first one with the product of the others.
* `TopCat.singularCohomologyMap_degreeTwoCupMultilinear`: naturality of the iterated cup product.
* `TopCat.degreeTwoCupMultilinear_append`: the product of the classes of two families is the cup
  product of the products of the families.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TopCat

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable (X : TopCat.{0})

/-- The **iterated cup product** `c₀ ⌣ (c₁ ⌣ (⋯ ⌣ c_r))` of `r + 1` classes of degree two in the
singular cohomology of `X` with chain coefficients and cochain values `ULift ℤ`, nested to the
right, for the cup product along `ModuleCat.uliftTensorSelfIso`: a multilinear map
`(H²(X; ℤ))^(r + 1) → H^(2r + 2)(X; ℤ)`. This is the convention of the Euler classes
`TauCeti.complexEulerClass`. -/
def degreeTwoCupMultilinear : (r : ℕ) → MultilinearMap (RingHom.id ℤ)
    (fun _ : Fin (r + 1) ↦ X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (2 * r + 2))
  | 0 => MultilinearMap.ofSubsingleton (ι := Fin 1) (RingHom.id ℤ) _ _ 0 LinearMap.id
  | r + 1 => MultilinearMap.mk'
      (fun c ↦ X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * r + 2) (2 * (r + 1) + 2) (by omega) (c 0)
        (degreeTwoCupMultilinear r (Fin.tail c)))
      (fun c i a b ↦ by cases i using Fin.cases <;> simp [Ne.symm])
      (fun c i k a ↦ by cases i using Fin.cases <;> simp [Ne.symm])

/-- The iterated cup product of a single class is that class. -/
@[simp]
theorem degreeTwoCupMultilinear_zero_apply
    (c : Fin 1 → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    X.degreeTwoCupMultilinear 0 c = c 0 :=
  (rfl)

/-- The iterated cup product of `r + 2` classes is the cup product of the first one with the
iterated cup product of the others. -/
theorem degreeTwoCupMultilinear_succ_apply (r : ℕ)
    (c : Fin (r + 2) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    X.degreeTwoCupMultilinear (r + 1) c =
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        2 (2 * r + 2) (2 * (r + 1) + 2) (by omega) (c 0)
        (X.degreeTwoCupMultilinear r (Fin.tail c)) :=
  (rfl)

/-- **Naturality of the iterated cup product**: pulling back an iterated cup product along a
continuous map `f` is the iterated cup product of the pulled-back classes. -/
theorem singularCohomologyMap_degreeTwoCupMultilinear {Y : TopCat.{0}} (f : Y ⟶ X) (r : ℕ)
    (c : Fin (r + 1) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    TopCat.singularCohomologyMap f (2 * r + 2) (X.degreeTwoCupMultilinear r c) =
      Y.degreeTwoCupMultilinear r (fun j ↦ TopCat.singularCohomologyMap f 2 (c j)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [degreeTwoCupMultilinear_succ_apply, degreeTwoCupMultilinear_succ_apply,
      ← singularCup_naturality, ih]
    rfl

/-- The coefficient isomorphism `ULift ℤ ≅ ULift ℤ ⊗ ULift ℤ` is coassociative. -/
private theorem uliftTensorSelfIso_inv_coassoc :
    (ModuleCat.uliftTensorSelfIso.{0} ℤ).inv ≫ (ModuleCat.uliftTensorSelfIso ℤ).inv ▷ _ ≫
        (α_ _ _ _).hom =
      (ModuleCat.uliftTensorSelfIso ℤ).inv ≫ _ ◁ (ModuleCat.uliftTensorSelfIso ℤ).inv := by
  ext n
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.uliftTensorSelfIso_inv_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.uliftTensorSelfIso_inv_apply,
    ModuleCat.uliftTensorSelfIso_inv_apply]
  exact ModuleCat.MonoidalCategory.associator_hom_apply _ _ _

/-- The multiplication `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ` of the cochain values is associative. -/
private theorem uliftTensorSelfIso_hom_assoc :
    (ModuleCat.uliftTensorSelfIso.{0} ℤ).hom ▷ _ ≫ (ModuleCat.uliftTensorSelfIso ℤ).hom =
      (α_ _ _ _).hom ≫ _ ◁ (ModuleCat.uliftTensorSelfIso ℤ).hom ≫
        (ModuleCat.uliftTensorSelfIso ℤ).hom := by
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.uliftTensorSelfIso_hom_tmul,
    ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.uliftTensorSelfIso_hom_tmul,
    ModuleCat.uliftTensorSelfIso_hom_tmul, mul_assoc]

/-- **An iterated cup product is the cup product of its two parts.** The iterated cup product of
the `p + q + 2` classes `c₀, …, c_p, d₀, …, d_q` is the cup product of the iterated cup products of
`c₀, …, c_p` and of `d₀, …, d_q`. -/
theorem degreeTwoCupMultilinear_append (p q : ℕ)
    (c : Fin (p + 1) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (d : Fin (q + 1) → X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    X.degreeTwoCupMultilinear (p + 1 + q) (Fin.append c d : Fin (p + 1 + (q + 1)) → _) =
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        (2 * p + 2) (2 * q + 2) (2 * (p + 1 + q) + 2) (by ring) (X.degreeTwoCupMultilinear p c)
        (X.degreeTwoCupMultilinear q d) := by
  -- Allow the number of classes to be written in another way, for the induction on `p`.
  suffices H : ∀ r (h : r = p + 1 + q) (e : Fin (r + 1) → X.singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2),
      (∀ i : Fin (p + 1), e ⟨i, by omega⟩ = c i) →
      (∀ j : Fin (q + 1), e ⟨p + 1 + j, by omega⟩ = d j) →
      X.degreeTwoCupMultilinear r e =
        X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          (2 * p + 2) (2 * q + 2) (2 * r + 2) (by omega) (X.degreeTwoCupMultilinear p c)
          (X.degreeTwoCupMultilinear q d) from
    H _ rfl _ (fun i ↦ Fin.append_left c d i) fun j ↦ Fin.append_right c d j
  induction p with
  | zero =>
    intro r h e hc hd
    obtain rfl : r = q + 1 := by omega
    rw [degreeTwoCupMultilinear_succ_apply, degreeTwoCupMultilinear_zero_apply, ← hc 0]
    congr 2
    funext j
    rw [← hd j]
    exact congrArg e (Fin.ext (by simp [add_comm]))
  | succ p ih =>
    intro r h e hc hd
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨p + 1 + q, by omega⟩
    rw [degreeTwoCupMultilinear_succ_apply, degreeTwoCupMultilinear_succ_apply,
      show e 0 = c 0 from hc 0,
      ih (Fin.tail c) r (by omega) (Fin.tail e) (fun i ↦ hc i.succ) (fun j ↦ ?_),
      X.singularCup_assoc ℤ uliftTensorSelfIso_inv_coassoc uliftTensorSelfIso_hom_assoc
        (m' := 2 * r + 2) _ _ (by omega) (by omega)]
    rw [← hd j]
    exact congrArg e (Fin.ext (by simp; omega))

end TopCat
