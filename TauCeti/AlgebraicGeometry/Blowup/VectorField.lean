/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Differentials
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Lift

/-!
# Lifting vector fields to a blowup whose cotangent map is surjective

Let `X` be a scheme over `Spec R`, `I` an ideal sheaf of `X` and `ν : Bl_I X ⟶ X` the blowup.
Suppose that the cotangent map `ν^* Ω_{X/R} ⟶ Ω_{Bl_I X/R}` is an epimorphism, as it is when
`ν` is formally unramified. Its kernel is supported on the exceptional divisor, whose complement
is scheme-theoretically dense, so every morphism from `ν^* Ω_{X/R}` to `𝒪_{Bl_I X}` vanishes
on it. Hence every vector field `D` on `X` lifts to a vector field `D'` on `Bl_I X`
(`blowupVectorField`), with `D' (ν^♯ a) = ν^♯ (D a)` (`blowupVectorField_app_apply`), and `D'` is
the only vector field on `Bl_I X` with this property (`blowupVectorField_unique`).

No hypothesis is made on the characteristic. For the blowup of a nodal curve at its nodes, which
is the normalization, this is the extension of a vector field to the normalization.

## References

* The Stacks Project, Tag 0E68 (a derivation of the structure sheaf of a nodal curve extends
  to the normalization).
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  (I : X.IdealSheafData) [I.blowup.Over (Spec (.of R))] [I.blowupToBase.IsOver (Spec (.of R))]
  [Epi (cotangentMap R I.blowupToBase)]

/-- The lift of a vector field `D` on `X` to a blowup `ν : Bl_I X ⟶ X` over `Spec R` whose
cotangent map is an epimorphism: the vector field on `Bl_I X` whose morphism
`Ω_{Bl_I X/R} ⟶ 𝒪_{Bl_I X}` composed with the cotangent map of `ν` is the pullback of `D`. -/
noncomputable def blowupVectorField (D : X.VectorField R) : I.blowup.VectorField R :=
  D.lift I.blowupToBase (I.kernel_ι_cotangentMap_blowupToBase_comp_eq_zero R
    (Scheme.isInvertible_le_isFiniteLocallyFree _ _ (SheafOfModules.isInvertible_unit _)) _)

/-- The lift of a vector field to a blowup is its lift along the blowup morphism. -/
theorem blowupVectorField_def (D : X.VectorField R) :
    I.blowupVectorField R D = D.lift I.blowupToBase
      (I.kernel_ι_cotangentMap_blowupToBase_comp_eq_zero R
        (Scheme.isInvertible_le_isFiniteLocallyFree _ _ (SheafOfModules.isInvertible_unit _))
        _) :=
  (rfl)

/-- The lift `D'` of a vector field `D` to a blowup `ν : Bl_I X ⟶ X` whose cotangent map is an
epimorphism is compatible with `D`: for a function `a` on an open `U` of `X`,
`D' (ν^♯ a) = ν^♯ (D a)` on `ν⁻¹ U`. -/
@[simp]
theorem blowupVectorField_app_apply (D : X.VectorField R) (U : X.Opens) (a : Γ(X, U)) :
    (I.blowupVectorField R D).app (I.blowupToBase ⁻¹ᵁ U) (I.blowupToBase.app U a) =
      I.blowupToBase.app U (D.app U a) :=
  D.lift_app_apply _ _ U a

/-- The lift of a vector field `D` to a blowup `ν : Bl_I X ⟶ X` whose cotangent map is an
epimorphism is the only vector field `D'` on `Bl_I X` compatible with `D`, that is, with
`D' (ν^♯ a) = ν^♯ (D a)` on `ν⁻¹ U` for every function `a` on an open `U` of `X`. -/
theorem blowupVectorField_unique (D : X.VectorField R) {D' : I.blowup.VectorField R}
    (hD' : ∀ (U : X.Opens) (a : Γ(X, U)),
      D'.app (I.blowupToBase ⁻¹ᵁ U) (I.blowupToBase.app U a) =
        I.blowupToBase.app U (D.app U a)) : D' = I.blowupVectorField R D :=
  D.lift_unique _ _ hD'

end AlgebraicGeometry.Scheme.IdealSheafData
