/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# The generic point and its stalk morphism

* `AlgebraicGeometry.Scheme.fromSpecFunctionField` is the canonical map
  from the spectrum of the generic stalk to an irreducible scheme.

* `TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem`: the generic point of an irreducible scheme
  lies in every nonempty open subset;
* `TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top`: the preimage under
  `Spec 𝒪_{X,x} ⟶ X` of an open containing `x` is everything.
* `Scheme.fromSpecFunctionField_app` computes the germ map on nonempty opens, and
  `Scheme.fromSpecFunctionField_preimage` identifies their preimage with the whole spectrum.
* `AlgebraicGeometry.Scheme.specFunctionFieldToSpecStalk` is the morphism `Spec K(X) ⟶ Spec 𝒪_{X,x}`
  from the generic point to the local scheme at `x`, and
  `AlgebraicGeometry.Scheme.specFunctionFieldToSpecStalk_fromSpecStalk` says that the generic point
  factors through it.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The generic point of an irreducible scheme lies in every nonempty open subset. -/
theorem genericPoint_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

/-- The preimage under `Spec 𝒪_{X,x} ⟶ X` of an open containing `x` is all of `Spec 𝒪_{X,x}`: every
point of `Spec 𝒪_{X,x}` specializes to the closed point, which lies over `x`. -/
theorem fromSpecStalk_preimage_eq_top {X : Scheme.{u}} {x : X} {U : X.Opens} (hx : x ∈ U) :
    X.fromSpecStalk x ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun y _ ↦ (IsLocalRing.specializes_closedPoint y).mem_open
    (X.fromSpecStalk x ⁻¹ᵁ U).isOpen
    ((Scheme.Hom.mem_preimage _).mpr (by rwa [Scheme.fromSpecStalk_closedPoint]))

end TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Scheme (genericPoint_mem fromSpecStalk_preimage_eq_top)

universe u

/-- The canonical morphism `Spec K(X) ⟶ X` from the spectrum of the function field of an
irreducible scheme, that is, the morphism from the spectrum of the stalk at the generic point. -/
noncomputable def fromSpecFunctionField (X : Scheme.{u}) [IrreducibleSpace X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The canonical generic point map is the stalk morphism at the generic point. -/
theorem fromSpecFunctionField_def (X : Scheme.{u}) [IrreducibleSpace X] :
    fromSpecFunctionField X = X.fromSpecStalk (genericPoint X) := (rfl)

variable (X : Scheme.{u}) [IrreducibleSpace X]

/-- On a nonempty open subset, the morphism `Spec K(X) ⟶ X` acts on sections by the germ map to
the function field. -/
theorem fromSpecFunctionField_app (U : X.Opens) [Nonempty U] :
    (fromSpecFunctionField X).app U =
      X.germToFunctionField U ≫ (Scheme.ΓSpecIso X.functionField).inv ≫
        (Spec X.functionField).presheaf.map (homOfLE le_top).op := by
  rw [fromSpecFunctionField_def]
  exact Scheme.fromSpecStalk_app (genericPoint_mem U)

/-- The morphism `Spec K(X) ⟶ X` pulls every nonempty open subset back to the whole of
`Spec K(X)`, its source having a single point, which maps to the generic point. -/
@[simp]
theorem fromSpecFunctionField_preimage (U : X.Opens) [Nonempty U] :
    (fromSpecFunctionField X) ⁻¹ᵁ U = ⊤ := by
  rw [fromSpecFunctionField_def]
  exact fromSpecStalk_preimage_eq_top (genericPoint_mem U)

/-- The morphism `Spec K(X) ⟶ Spec 𝒪_{X,x}` from the generic point of an irreducible scheme `X` to
the local scheme at a point `x`. -/
noncomputable abbrev specFunctionFieldToSpecStalk (x : X) :
    Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))

/-- The generic point of `X` factors through the local scheme at `x`. -/
@[reassoc]
theorem specFunctionFieldToSpecStalk_fromSpecStalk (x : X) :
    X.specFunctionFieldToSpecStalk x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  SpecMap_stalkSpecializes_fromSpecStalk _

end AlgebraicGeometry.Scheme
