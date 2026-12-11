/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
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
-/

public section

noncomputable section

open CategoryTheory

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
  | r + 1 =>
    { toFun := fun c ↦
        X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 (2 * r + 2) (2 * (r + 1) + 2) (by omega) (c 0)
          (degreeTwoCupMultilinear r (Fin.tail c))
      map_update_add' := @fun _ c i a b ↦ by
        obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (r + 2))› (instDecidableEqFin _)
        cases i using Fin.cases with
        | zero =>
          simp only [Function.update_self, Fin.tail_update_zero, LinearMap.map_add₂]
        | succ j =>
          simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ,
            MultilinearMap.map_update_add, map_add]
      map_update_smul' := @fun _ c i k a ↦ by
        obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (r + 2))› (instDecidableEqFin _)
        cases i using Fin.cases with
        | zero =>
          simp only [Function.update_self, Fin.tail_update_zero, LinearMap.map_smul₂,
            RingHom.id_apply]
        | succ j =>
          simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ,
            MultilinearMap.map_update_smul, RingHom.id_apply]
          exact LinearMap.map_smul _ k _ }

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

end TopCat
