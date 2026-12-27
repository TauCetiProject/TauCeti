/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Basic

/-!
# Inverse images of coherent modules on formal schemes

The inverse image of a coherent module along a morphism `f : X ⟶ Y` of formal schemes is coherent
(`TauCeti.FormalScheme.Modules.isFinitePresentation_pullback`), so the inverse image of
`𝒪_Y`-modules restricts to a functor `TauCeti.FormalScheme.Coh.pullback f : Y.Coh ⥤ X.Coh`. It is
compatible with identities and composition. It is right exact, and it is exact if `f` is flat and
`Y` is locally noetherian.

## Main definitions

* `TauCeti.FormalScheme.Coh.pullback f`: the inverse image of coherent modules along `f`.
* `TauCeti.FormalScheme.Coh.pullbackId`, `TauCeti.FormalScheme.Coh.pullbackComp`: its compatibility
  with the identity and with composition.

## Main results

* `TauCeti.FormalScheme.Coh.preservesFiniteColimits_pullback`: inverse image is right exact.
* `TauCeti.FormalScheme.Coh.preservesFiniteLimits_pullback`: flat inverse image is exact.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 5.3 and 6.7.2.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

namespace Coh

/-- The inverse image `f^*` of coherent modules along a morphism `f : X ⟶ Y` of formal schemes. -/
-- The body is exposed so that `pullback_map_hom` typechecks.
@[expose] noncomputable def pullback (f : X ⟶ Y) : Y.Coh ⥤ X.Coh :=
  ObjectProperty.lift _ (Coh.ι Y ⋙ Modules.pullback f) fun F ↦
    Modules.isFinitePresentation_pullback f F.obj

@[simp]
theorem pullback_obj_obj (f : X ⟶ Y) (F : Y.Coh) :
    ((pullback f).obj F).obj = (Modules.pullback f).obj F.obj :=
  (rfl)

@[simp]
theorem pullback_map_hom (f : X ⟶ Y) {F G : Y.Coh} (φ : F ⟶ G) :
    ((pullback f).map φ).hom = (Modules.pullback f).map φ.hom :=
  (rfl)

/-- The inverse image of coherent modules is that of `𝒪_Y`-modules. -/
theorem pullback_comp_ι (f : X ⟶ Y) : pullback f ⋙ Coh.ι X = Coh.ι Y ⋙ Modules.pullback f :=
  (rfl)

variable (X) in
/-- The inverse image of coherent modules along the identity is the identity functor. -/
noncomputable def pullbackId : pullback (𝟙 X) ≅ 𝟭 X.Coh :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pullbackId X).app F.obj)) fun φ ↦
    ObjectProperty.hom_ext _ ((Modules.pullbackId X).hom.naturality φ.hom)

/-- The inverse image of coherent modules along a composite is the composite of the inverse
images. -/
noncomputable def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pullbackComp f g).app F.obj))
    fun φ ↦ ObjectProperty.hom_ext _ ((Modules.pullbackComp f g).hom.naturality φ.hom)

/-- The isomorphism `pullbackId` is that of `𝒪_X`-modules. -/
@[simp]
theorem pullbackId_hom_app_hom (F : X.Coh) :
    ((pullbackId X).hom.app F).hom = (Modules.pullbackId X).hom.app F.obj :=
  (rfl)

@[simp]
theorem pullbackId_inv_app_hom (F : X.Coh) :
    ((pullbackId X).inv.app F).hom = (Modules.pullbackId X).inv.app F.obj :=
  (rfl)

/-- The isomorphism `pullbackComp` is that of `𝒪_Z`-modules. -/
@[simp]
theorem pullbackComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Coh) :
    ((pullbackComp f g).hom.app F).hom = (Modules.pullbackComp f g).hom.app F.obj :=
  (rfl)

@[simp]
theorem pullbackComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Coh) :
    ((pullbackComp f g).inv.app F).hom = (Modules.pullbackComp f g).inv.app F.obj :=
  (rfl)

instance additive_pullback (f : X ⟶ Y) : (pullback f).Additive := by
  dsimp only [pullback]
  infer_instance

/-- The inverse image of coherent modules along any morphism is right exact: cokernels of coherent
modules are computed in all modules, where the inverse image is a left adjoint. -/
instance preservesFiniteColimits_pullback (f : X ⟶ Y) : PreservesFiniteColimits (pullback f) :=
  have : PreservesFiniteColimits (pullback f ⋙ Coh.ι X) := by
    rw [pullback_comp_ι]
    exact comp_preservesFiniteColimits _ _
  preservesFiniteColimits_of_reflects_of_preserves (pullback f) (Coh.ι X)

/-- **The inverse image of coherent modules along a flat morphism is exact**: on a locally
noetherian formal scheme kernels of coherent modules are computed in all modules, where inverse
image along a flat morphism is exact. -/
instance preservesFiniteLimits_pullback [Y.IsLocallyNoetherian] (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (pullback f) :=
  have : PreservesFiniteLimits (pullback f ⋙ Coh.ι X) := by
    rw [pullback_comp_ι]
    exact comp_preservesFiniteLimits _ _
  preservesFiniteLimits_of_reflects_of_preserves (pullback f) (Coh.ι X)

end Coh

end TauCeti.FormalScheme
