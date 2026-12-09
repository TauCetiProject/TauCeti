/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import TauCeti.Algebra.Category.CoefficientSemifieldCat.Basic

/-!
# Products in the category of coefficient semifields

The binary product `P × Q`, the indexed product `∀ i, A i` and the one-element group `PUnit`,
with their componentwise operations, are the categorical products and the terminal object of
`TauCeti.CoefficientSemifieldCat`.

## Main definitions and results

* `TauCeti.CoefficientSemifieldCat.prodFan` and `TauCeti.CoefficientSemifieldCat.prodFanIsLimit`:
  `P × Q` with its two projections is a binary product.
* `TauCeti.CoefficientSemifieldCat.piFan` and `TauCeti.CoefficientSemifieldCat.piFanIsLimit`:
  `∀ i, A i` with its evaluations is a product.
* `TauCeti.CoefficientSemifieldCat.isTerminalPUnit`: the one-element coefficient semifield is
  terminal.
* The `HasProducts` instance: every family indexed by a type in the same universe has a product.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace TauCeti.CoefficientSemifieldCat

/-! ### Binary products -/

section Prod

variable (P Q : CoefficientSemifieldCat.{u})

/-- The binary fan formed by `P × Q` and its two projections. -/
abbrev prodFan : BinaryFan P Q :=
  BinaryFan.mk (P := of (P × Q)) (ofHom (CoefficientSemifieldHom.fst P Q))
    (ofHom (CoefficientSemifieldHom.snd P Q))

/-- `P × Q` with its two projections is a product of `P` and `Q`. -/
def prodFanIsLimit : IsLimit (prodFan P Q) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ ofHom (f.hom.prod g.hom))
    (fun f g ↦ hom_ext (CoefficientSemifieldHom.fst_comp_prod f.hom g.hom))
    (fun f g ↦ hom_ext (CoefficientSemifieldHom.snd_comp_prod f.hom g.hom))
    fun f g m h₁ h₂ ↦ hom_ext <| by
      rw [← CoefficientSemifieldHom.prod_unique m.hom, hom_ofHom]
      exact congrArg₂ CoefficientSemifieldHom.prod (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)

/-- The lift into `P × Q` is the homomorphism with the two given components. -/
@[simp]
theorem prodFanIsLimit_lift_hom (s : BinaryFan P Q) :
    ((prodFanIsLimit P Q).lift s).hom =
      (s.fst.hom.prod s.snd.hom : CoefficientSemifieldHom s.pt (P × Q)) :=
  rfl

end Prod

/-! ### Indexed products -/

section Pi

variable {ι : Type u} (A : ι → CoefficientSemifieldCat.{u})

/-- The fan formed by `∀ i, A i` and its evaluation maps. -/
abbrev piFan : Fan A :=
  Fan.mk (of (∀ i, A i)) fun i ↦ ofHom (CoefficientSemifieldHom.eval (fun i ↦ A i) i)

/-- `∀ i, A i` with its evaluation maps is a product of the family `A`. -/
def piFanIsLimit : IsLimit (piFan A) :=
  Fan.IsLimit.mk _ (fun s ↦ ofHom (CoefficientSemifieldHom.pi fun i ↦ (s.proj i).hom))
    (fun s i ↦ hom_ext (CoefficientSemifieldHom.eval_comp_pi _ i)) fun s m h ↦ hom_ext <| by
      rw [← CoefficientSemifieldHom.pi_unique m.hom, hom_ofHom]
      exact congrArg CoefficientSemifieldHom.pi (funext fun i ↦ congrArg Hom.hom (h i))

/-- The lift into `∀ i, A i` is the homomorphism with the given components. -/
@[simp]
theorem piFanIsLimit_lift_hom (s : Fan A) :
    ((piFanIsLimit A).lift s).hom =
      (CoefficientSemifieldHom.pi fun i ↦ (s.proj i).hom :
        CoefficientSemifieldHom s.pt (∀ i, A i)) :=
  rfl

end Pi

instance : HasProducts.{u} CoefficientSemifieldCat.{u} :=
  hasProducts_of_limit_fans piFan piFanIsLimit

/-! ### The terminal object -/

/-- The one-element coefficient semifield is terminal. -/
def isTerminalPUnit : IsTerminal (of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ofHom default) fun _ _ ↦ hom_ext (Subsingleton.elim _ _)

end TauCeti.CoefficientSemifieldCat
