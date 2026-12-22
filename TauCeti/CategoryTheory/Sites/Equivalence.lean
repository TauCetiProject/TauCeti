/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Equivalences of sites

For an equivalence `e : C ≌ D` and Grothendieck topologies `J` on `C` and `K` on `D`, Mathlib's
`CategoryTheory.Equivalence.isDenseSubsite_functor_of_isCocontinuous` makes `e.functor` a dense
subsite when both functors of `e` are cocontinuous. This file replaces the cocontinuity of
`e.inverse` by the continuity of `e.functor`: the inverse is left adjoint to `e.functor`, so it is
cocontinuous as soon as `e.functor` is continuous.

When `e.inverse` is a dense subsite, pushforward of sheaves along `e.inverse` is an equivalence of
sheaf categories, with no hypothesis on limits in the coefficient category, and weak sheafification
for `K` gives weak sheafification for `J`.

## Main results

* `CategoryTheory.Equivalence.isDenseSubsite_functor_of_isContinuous_of_isCocontinuous`: a
  continuous and cocontinuous functor of an equivalence gives a dense subsite.
* `CategoryTheory.Equivalence.isEquivalence_sheafPushforwardContinuous_inverse`: pushforward of
  sheaves along the inverse of an equivalence of sites is an equivalence.
* `CategoryTheory.Equivalence.hasWeakSheafify`: weak sheafification transports along an
  equivalence of sites.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Equivalence

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (e : C ≌ D)

/-- The functor of an equivalence of sites that is continuous and cocontinuous gives a dense
subsite: its inverse is cocontinuous, being left adjoint to a continuous functor. -/
lemma isDenseSubsite_functor_of_isContinuous_of_isCocontinuous
    [e.functor.IsContinuous J K] [e.functor.IsCocontinuous J K] :
    e.functor.IsDenseSubsite J K :=
  have : e.inverse.IsCocontinuous K J :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving K J).2 (.of_isContinuous e.functor J K)
  e.isDenseSubsite_functor_of_isCocontinuous J K

variable (A : Type u₃) [Category.{v₃} A] [e.inverse.IsDenseSubsite K J]

/-- Pushforward of sheaves along the inverse of an equivalence of sites is an equivalence of sheaf
categories. -/
instance isEquivalence_sheafPushforwardContinuous_inverse :
    (e.inverse.sheafPushforwardContinuous A K J).IsEquivalence :=
  -- Both this functor and the forward functor of `Equivalence.sheafCongr` lift precomposition with
  -- `e.inverse.op` to sheaves, so the identity on each presheaf compares them.
  let i : (e.sheafCongr J K A).functor ≅ e.inverse.sheafPushforwardContinuous A K J :=
    NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (Iso.refl (e.inverse.op ⋙ F.obj))) fun _ ↦
      ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  Functor.isEquivalence_of_iso i

include K e in
/-- Transport `HasWeakSheafify` along an equivalence of sites. -/
theorem hasWeakSheafify [HasWeakSheafify K A] : HasWeakSheafify J A :=
  Functor.IsDenseSubsite.hasWeakSheafify_of_isEquivalence K J e.inverse A

end CategoryTheory.Equivalence
