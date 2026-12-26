/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Integral morphisms with lifts of field-valued points

An integral morphism between integral schemes with normal target is an isomorphism if the
canonical morphism from the function field of the target lifts. For a possibly disconnected
normal target, lifts of all field-valued points also imply integrality of the target.
-/

public section

open CategoryTheory IsLocalRing Topology TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An integral morphism of integral schemes with normal target is an isomorphism if the canonical
morphism from the function field of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_section_genericPoint [IsIntegral X] [IsIntegral Y]
    [IsNormalScheme Y] [IsIntegralHom f] (x : Spec Y.functionField ⟶ X)
    (hx : x ≫ f = Y.fromSpecStalk (genericPoint Y)) : IsIso f := by
  have : IsDominant (x ≫ f) := by
    rw [hx]
    infer_instance
  have : IsDominant f := IsDominant.of_comp x f
  have hfx : f (x (closedPoint Y.functionField)) = genericPoint Y :=
    (Scheme.Hom.comp_apply x f (closedPoint Y.functionField)).symm.trans
      ((congrArg (fun m : Spec Y.functionField ⟶ Y ↦ m (closedPoint Y.functionField)) hx).trans
        Scheme.fromSpecStalk_closedPoint)
  have hη : x (closedPoint Y.functionField) = genericPoint X := by
    apply TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
    apply Order.coheight_eq_zero.mp
    rw [← f.coheight_apply_eq_coheight, hfx, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hp : genericPoint (Spec Y.functionField) = closedPoint Y.functionField :=
    Subsingleton.elim (α := PrimeSpectrum Y.functionField) _ _
  have : IsDominant x := isDominant_iff_genericPoint_eq.mpr (congrArg (fun p ↦ x p) hp |>.trans hη)
  have := f.isIso_fromNormalization_of_isDominant_section x hx
  rw [← f.toNormalization_fromNormalization]
  infer_instance

/-- An integral morphism from an integral scheme to a normal scheme is an
isomorphism if every field-valued point of the target lifts to the source. -/
theorem isIso_of_isIntegralHom_of_fieldValuedPoint_lifts [IsIntegral X] [IsNormalScheme Y]
    [IsIntegralHom f]
    (h : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ f = y) : IsIso f := by
  have : Surjective f := f.surjective_of_geometricPoint_lifts fun K _ _ p ↦ h K p
  have : IrreducibleSpace Y := f.surjective.irreducibleSpace f.continuous
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  obtain ⟨x, hx⟩ := h Y.functionField (Y.fromSpecStalk (genericPoint Y))
  exact f.isIso_of_isIntegralHom_of_section_genericPoint x hx

end AlgebraicGeometry.Scheme.Hom
