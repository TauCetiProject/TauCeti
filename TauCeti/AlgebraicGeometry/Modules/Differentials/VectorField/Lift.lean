/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Basic

/-!
# Lifting vector fields along a morphism

Let `f : Y ⟶ X` be a morphism of schemes over `Spec k` and `D` a vector field on `X`, with
corresponding morphism `θ : Ω_{X/k} ⟶ 𝒪_X`. The pullback of `θ` is a morphism
`f^* Ω_{X/k} ⟶ 𝒪_Y` (`VectorField.pullbackHom`), sending the pullback of `d a` to `f^♯ (D a)`.

If the cotangent map `f^* Ω_{X/k} ⟶ Ω_{Y/k}` is an epimorphism and the pullback of `θ` vanishes
on its kernel, the pullback of `θ` factors through `Ω_{Y/k}`. The factorization is a vector
field `D'` on `Y` (`VectorField.lift`) which lifts `D`: `D' (f^♯ a) = f^♯ (D a)` for every local
function `a` on `X` (`VectorField.lift_app_apply`). It is the only vector field on `Y` with this
property (`VectorField.lift_unique`).

This is how a vector field on a nodal curve extends to the normalization: there the cotangent
map is an epimorphism because the normalization is unramified, and its kernel is supported over
the nodes, whose complement has scheme-theoretically dense inverse image, so every morphism from
`f^* Ω_{X/k}` to `𝒪_Y` vanishes on it.

## Main definitions

* `AlgebraicGeometry.Scheme.VectorField.pullbackHom`: the morphism `f^* Ω_{X/k} ⟶ 𝒪_Y` of a
  vector field on `X`.
* `AlgebraicGeometry.Scheme.VectorField.lift`: the vector field on `Y` lifting a vector field
  on `X`, when the cotangent map of `f` is an epimorphism on whose kernel the pullback vanishes.

## References

* The Stacks Project, Tag 0E68 (a derivation of the structure sheaf of a nodal curve extends
  to the normalization).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.VectorField

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The pullback of a vector field `D` on `X` along `f : Y ⟶ X`, as a morphism
`f^* Ω_{X/k} ⟶ 𝒪_Y`: the morphism adjoint to `Ω_{X/k} ⟶ 𝒪_X ⟶ f_* 𝒪_Y`, where the first map
corresponds to `D` and the second is `f` on functions. -/
noncomputable def pullbackHom (f : Y ⟶ X) (D : X.VectorField k) :
    (Scheme.Modules.pullback f).obj (X.relativeDifferentials k) ⟶ Scheme.Modules.unit Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    ((X.relativeDifferentialsHomEquiv k (Scheme.Modules.unit X)).symm D ≫
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)

/-- The pullback of a vector field `D` along `f : Y ⟶ X` is the pullback of the corresponding
morphism `Ω_{X/k} ⟶ 𝒪_X`, followed by the identification `f^* 𝒪_X ≅ 𝒪_Y`. -/
theorem pullbackHom_eq (f : Y ⟶ X) (D : X.VectorField k) :
    D.pullbackHom f = (Scheme.Modules.pullback f).map
      ((X.relativeDifferentialsHomEquiv k (Scheme.Modules.unit X)).symm D) ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom :=
  (Adjunction.homEquiv_naturality_left_symm _ _ _).trans (congrArg (_ ≫ ·)
    ((Equiv.symm_apply_eq _).mpr
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f).symm))

/-- The pullback of a vector field `D` along `f` sends the pullback of the differential `d a`
of a function `a` on an open `U` of `X` to the function `f^♯ (D a)` on `f⁻¹ U`. -/
@[simp]
theorem pullbackHom_app_pullbackSections_d (f : Y ⟶ X) (D : X.VectorField k) (U : X.Opens)
    (a : Γ(X, U)) :
    (D.pullbackHom f).app (f ⁻¹ᵁ U) (f.pullbackSections (X.relativeDifferentials k) U
      ((X.universalDerivation k).d (X := op U) a)) = f.app U (D.app U a) := by
  rw [pullbackHom_eq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    VectorField.app_apply, ← X.relativeDifferentialsHomEquiv_symm_app_d k D a]
  -- `rw` does not find the next pattern: `(X.universalDerivation k).d` mentions `.val` of an
  -- object of `X.Modules`, which is a sheaf of modules only up to unfolding `Scheme.Modules`; and
  -- `Hom.app` is by definition the component of the underlying morphism of presheaves of modules
  exact (congrArg _ (f.pullbackSections_naturality _ U _ _)).trans
    (f.pullbackObjUnitIso_hom_app_pullbackSections U _)

variable [Y.Over (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]

/-- For a vector field `E` on `Y` and a function `a` on an open `U` of `X`, the function
`E (f^♯ a)` on `f⁻¹ U` is the image of the pullback of the differential `d a` under the cotangent
map of `f` followed by the morphism `Ω_{Y/k} ⟶ 𝒪_Y` of `E`. -/
private theorem app_app_eq_cotangentMap_comp_app (E : Y.VectorField k) (U : X.Opens)
    (a : Γ(X, U)) :
    E.app (f ⁻¹ᵁ U) (f.app U a) =
      (cotangentMap k f ≫ (Y.relativeDifferentialsHomEquiv k (Scheme.Modules.unit Y)).symm E).app
        (f ⁻¹ᵁ U) (f.pullbackSections (X.relativeDifferentials k) U
          ((X.universalDerivation k).d (X := op U) a)) := by
  rw [VectorField.app_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    cotangentMap_app_pullbackSections_d]
  -- `Hom.app` is by definition the component of the underlying morphism of presheaves of modules
  exact (Y.relativeDifferentialsHomEquiv_symm_app_d k E _).symm

variable [Epi (cotangentMap k f)]

/-- The lift of a vector field `D` on `X` along a morphism `f : Y ⟶ X` over `Spec k` whose
cotangent map `f^* Ω_{X/k} ⟶ Ω_{Y/k}` is an epimorphism, when the pullback of `D` vanishes on
the kernel of the cotangent map: the vector field on `Y` whose morphism `Ω_{Y/k} ⟶ 𝒪_Y`
composed with the cotangent map is the pullback of `D`. -/
noncomputable def lift (D : X.VectorField k)
    (h : kernel.ι (cotangentMap k f) ≫ D.pullbackHom f = 0) : Y.VectorField k :=
  Y.relativeDifferentialsHomEquiv k (Scheme.Modules.unit Y)
    (Abelian.epiDesc (cotangentMap k f) (D.pullbackHom f) h)

/-- The morphism `Ω_{Y/k} ⟶ 𝒪_Y` of the lift of a vector field `D`, composed with the cotangent
map of `f`, is the pullback of `D`. -/
@[reassoc (attr := simp)]
theorem cotangentMap_comp_relativeDifferentialsHomEquiv_symm_lift (D : X.VectorField k)
    (h : kernel.ι (cotangentMap k f) ≫ D.pullbackHom f = 0) :
    cotangentMap k f ≫ (Y.relativeDifferentialsHomEquiv k (Scheme.Modules.unit Y)).symm
      (D.lift f h) = D.pullbackHom f := by
  rw [lift, Equiv.symm_apply_apply, Abelian.comp_epiDesc]

/-- The lift `D'` of a vector field `D` along `f : Y ⟶ X` is compatible with `D`: for a function
`a` on an open `U` of `X`, `D' (f^♯ a) = f^♯ (D a)` on `f⁻¹ U`. -/
@[simp]
theorem lift_app_apply (D : X.VectorField k)
    (h : kernel.ι (cotangentMap k f) ≫ D.pullbackHom f = 0) (U : X.Opens) (a : Γ(X, U)) :
    (D.lift f h).app (f ⁻¹ᵁ U) (f.app U a) = f.app U (D.app U a) := by
  rw [app_app_eq_cotangentMap_comp_app, cotangentMap_comp_relativeDifferentialsHomEquiv_symm_lift,
    pullbackHom_app_pullbackSections_d]

/-- The lift of a vector field `D` along `f : Y ⟶ X` is the only vector field `D'` on `Y`
compatible with `D`, that is, with `D' (f^♯ a) = f^♯ (D a)` on `f⁻¹ U` for every function `a` on an
open `U` of `X`. -/
theorem lift_unique (D : X.VectorField k)
    (h : kernel.ι (cotangentMap k f) ≫ D.pullbackHom f = 0) {D' : Y.VectorField k}
    (hD' : ∀ (U : X.Opens) (a : Γ(X, U)),
      D'.app (f ⁻¹ᵁ U) (f.app U a) = f.app U (D.app U a)) : D' = D.lift f h := by
  apply (Y.relativeDifferentialsHomEquiv k (Scheme.Modules.unit Y)).symm.injective
  rw [← cancel_epi (cotangentMap k f), cotangentMap_comp_relativeDifferentialsHomEquiv_symm_lift]
  refine pullback_relativeDifferentials_hom_ext fun U a ↦ ?_
  rw [← app_app_eq_cotangentMap_comp_app, hD', pullbackHom_app_pullbackSections_d]

end AlgebraicGeometry.Scheme.VectorField
