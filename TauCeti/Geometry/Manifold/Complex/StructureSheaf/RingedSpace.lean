/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace

/-!
# The holomorphic locally ringed space of a complex manifold

A charted space on a complex model with corners, equipped with its sheaf of holomorphic
functions `TauCeti.holomorphicStructureSheaf`, is a sheafed space of commutative rings
(`TauCeti.holomorphicStructureSheaf.sheafedSpace`). Its stalks are local rings
(`TauCeti.holomorphicStructureSheaf.instIsLocalRingStalk`), so it is a locally ringed space
(`TauCeti.holomorphicStructureSheaf.locallyRingedSpace`).

For a boundaryless finite-dimensional model, `TauCeti.holomorphicStructureSheaf.smoothSheafIso`
identifies this sheaf with the structure sheaf of Mathlib's `ChartedSpace.locallyRingedSpace`.
The present definitions need no such hypothesis on the model. They are the ringed spaces of
normalizations of nodal curves, whose glued structure sheaves are subsheaves of direct images of
holomorphic structure sheaves.

A complex analytic map `f : X → Y` gives the morphism
`TauCeti.holomorphicStructureSheaf.locallyRingedSpaceHom` of these locally ringed spaces, which is
`f` on points and precomposition with `f` on sections; its stalk maps are the pullbacks of germs
`TauCeti.holomorphicStructureSheaf.stalkPrecomp`, which preserve values and are therefore local.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- A complex charted space with its sheaf of holomorphic functions. -/
abbrev sheafedSpace : SheafedSpace CommRingCat where
  carrier := TopCat.of X
  presheaf := (holomorphicStructureSheaf I X).presheaf
  IsSheaf := (holomorphicStructureSheaf I X).property

/-- A complex charted space with its sheaf of holomorphic functions, whose stalks are local
rings. -/
abbrev locallyRingedSpace : LocallyRingedSpace where
  toSheafedSpace := sheafedSpace I X
  isLocalRing := instIsLocalRingStalk I X

variable {I X}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Pullback of holomorphic germs along a complex analytic map is a local ring homomorphism: it
preserves values, and the units of the stalks are the germs with nonzero value. -/
instance isLocalHom_stalkPrecomp (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    IsLocalHom (stalkPrecomp I X f hf x) :=
  ⟨fun s hs ↦ (isUnit_stalk_iff J Y s).mpr (by
    simpa only [eval_stalkPrecomp] using (isUnit_stalk_iff I X _).mp hs)⟩

/-- The stalk maps of precomposition with an analytic map are the pullbacks of germs. -/
private theorem stalkMap_precomp_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f x)) :
    (PresheafedSpace.Hom.stalkMap
      (⟨TopCat.ofHom ⟨f, hf.continuous⟩, (homOfContMDiff I X f hf).hom⟩ :
        (locallyRingedSpace I X).toPresheafedSpace ⟶ (locallyRingedSpace J Y).toPresheafedSpace)
      x).hom s = stalkPrecomp I X f hf x s := by
  obtain ⟨U, hx, g, rfl⟩ := (holomorphicStructureSheaf J Y).presheaf.exists_germ_eq s
  -- The sections of `locallyRingedSpace` are those of the structure sheaf only up to unfolding.
  erw [PresheafedSpace.stalkMap_germ_apply]
  rw [stalkPrecomp_germ, homOfContMDiff_app]
  -- Applying `CommRingCat.ofHom φ` is applying `φ`.
  rfl

/-- **A complex analytic map as a morphism of holomorphic locally ringed spaces.** On points it
is `f`, and on sections it is precomposition with `f`.

The body is exposed so that its points and sections are definitionally `f` and precomposition
(`locallyRingedSpaceHom_base_apply`, `locallyRingedSpaceHom_c_app`). -/
@[expose] def locallyRingedSpaceHom (f : X → Y) (hf : ContMDiff I J ω f) :
    locallyRingedSpace I X ⟶ locallyRingedSpace J Y where
  base := TopCat.ofHom ⟨f, hf.continuous⟩
  c := (homOfContMDiff I X f hf).hom
  prop x := by
    have h := RingHom.ext (stalkMap_precomp_apply f hf x)
    exact h ▸ isLocalHom_stalkPrecomp f hf x

/-- On points, the morphism attached to an analytic map is the map. -/
@[simp]
theorem locallyRingedSpaceHom_base_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    (locallyRingedSpaceHom f hf).base x = f x :=
  (rfl)

/-- On sections, the morphism attached to an analytic map is precomposition. -/
theorem locallyRingedSpaceHom_c_app (f : X → Y) (hf : ContMDiff I J ω f) (U : (Opens Y)ᵒᵖ) :
    (locallyRingedSpaceHom f hf).c.app U = CommRingCat.ofHom (precomp I X f hf U) :=
  homOfContMDiff_app I X f hf U

/-- On stalks, the morphism attached to an analytic map is pullback of germs. -/
theorem stalkMap_locallyRingedSpaceHom_apply (f : X → Y) (hf : ContMDiff I J ω f) (x : X)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f x)) :
    ((locallyRingedSpaceHom f hf).stalkMap x).hom s = stalkPrecomp I X f hf x s :=
  stalkMap_precomp_apply f hf x s

end TauCeti.holomorphicStructureSheaf
