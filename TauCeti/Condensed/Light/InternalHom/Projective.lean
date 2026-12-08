/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Condensed.Light.InternallyProjective

/-!
# Internal and ordinary projectivity of light condensed modules

An internally projective light condensed module is projective. The local lift over the
one-point test in the tensor criterion can be restricted along a point of the covering space.
-/

public section

universe u

open CategoryTheory Category MonoidalCategory LightCondensed

namespace LightCondMod

/-- Internal projectivity implies ordinary projectivity for light condensed modules. -/
theorem projective_of_internallyProjective {R : Type u} [CommRing R] (P : LightCondMod R)
    [InternallyProjective P] : Projective P := by
  let F := lightProfiniteToLightCondSet ⋙ free R
  let T := LightProfinite.of PUnit.{u + 1}
  let e : P ≅ P ⊗ F.obj T :=
    (ρ_ P).symm ≪≫ (tensorLeft P).mapIso (Functor.Monoidal.εIso F)
  constructor
  intro X Y f g hg
  obtain ⟨S, p, hp, f', hf'⟩ :=
    (internallyProjective_iff_tensor_condition R P).mp inferInstance g T (e.inv ≫ f)
  obtain ⟨x, _⟩ := hp PUnit.unit
  let i : T ⟶ S := CompHausLike.const T x
  have hi : i ≫ p = 𝟙 T := CompHausLike.isTerminalPUnit.hom_ext _ _
  refine ⟨e.hom ≫ (P ◁ F.map i) ≫ f', ?_⟩
  -- The tensor criterion writes the map in the covering space using the composite free functor.
  have h : (P ◁ F.map p) ≫ e.inv ≫ f = f' ≫ g := hf'
  rw [assoc, assoc, ← h, ← whiskerLeft_comp_assoc, ← F.map_comp, hi, F.map_id,
    whiskerLeft_id, id_comp, Iso.hom_inv_id_assoc]

end LightCondMod
