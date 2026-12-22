/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
import TauCeti.CategoryTheory.Comma.Over

/-!
# Universal ideals of represented families

A natural transformation from a represented functor to the functor of ideal sheaves on base
changes determines a universal ideal on the representing scheme. A monic transformation makes
the pullback ideal characterize the classifying morphism uniquely.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace CategoryTheory.Functor.RepresentableBy

universe u

section

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : (Over S)ᵒᵖ ⥤ Type u} {H : Over S}
  (e : F.RepresentableBy H) (α : F ⟶ baseChangeIdealSheafFunctor f)

/-- The universal ideal is the image of the family classified by the identity. -/
def universalIdeal : (pullback H.hom f).IdealSheafData :=
  α.app (op H) (e.homEquiv (𝟙 H))

/-- The ideal of the universal family is computed by evaluating at the identity. -/
theorem universalIdeal_def : e.universalIdeal α = α.app (op H) (e.homEquiv (𝟙 H)) := (rfl)

/-- Pulling back the universal ideal gives the ideal classified by the test morphism. -/
@[simp↓]
theorem universalIdeal_comap {T : Over S} (t : T ⟶ H) :
    (e.universalIdeal α).comap ((Over.pullback f).map t).left = α.app (op T) (e.homEquiv t) := by
  have h := α.naturality_apply t.op (e.homEquiv (𝟙 H))
  rw [← e.homEquiv_comp, Category.comp_id, baseChangeIdealSheafFunctor_map_apply,
    Quiver.Hom.unop_op] at h
  exact h.symm

/-- The map from a classified closed family to the universal closed family. -/
def universalIdealFamilyMap {T : Over S} (t : T ⟶ H) :
    (α.app (op T) (e.homEquiv t)).subscheme ⟶ (e.universalIdeal α).subscheme :=
  Scheme.IdealSheafData.subschemeMap _ _ ((Over.pullback f).map t).left
    ((e.universalIdeal_comap α t).symm ▸ (e.universalIdeal α).le_map_comap _)

/-- The family map extends the comparison map on the two ambient schemes. -/
@[reassoc (attr := simp)]
theorem universalIdealFamilyMap_subschemeι {T : Over S} (t : T ⟶ H) :
    e.universalIdealFamilyMap α t ≫ (e.universalIdeal α).subschemeι =
      (α.app (op T) (e.homEquiv t)).subschemeι ≫ ((Over.pullback f).map t).left :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- The closed family classified by a test morphism is the pullback of the universal family. -/
theorem isPullback_universalIdealFamilyMap {T : Over S} (t : T ⟶ H) :
    IsPullback (e.universalIdealFamilyMap α t)
      ((α.app (op T) (e.homEquiv t)).subschemeι ≫ pullback.fst T.hom f)
      ((e.universalIdeal α).subschemeι ≫ pullback.fst H.hom f) t.left :=
  Scheme.IdealSheafData.isPullback_subschemeMap_of_eq
    (e.universalIdeal_comap α t).symm (Over.isPullback_pullback_map_left f t)

/-- For a monic transformation, the pullback ideal determines the classifying morphism. -/
theorem existsUnique_universalIdeal_comap_eq [Mono α] {T : Over S} (I : F.obj (op T)) :
    ∃! t : T ⟶ H, (e.universalIdeal α).comap ((Over.pullback f).map t).left = α.app (op T) I := by
  refine ⟨e.homEquiv.symm I, by simp, fun t ht ↦ e.homEquiv.injective ?_⟩
  apply injective_of_mono (α.app (op T))
  simpa only [Equiv.apply_symm_apply, universalIdeal_comap] using ht

end

variable {X S : Scheme.{u}} {f : X ⟶ S} {H : Over S}
  {G : Subfunctor (baseChangeIdealSheafFunctor f)} (e : G.toFunctor.RepresentableBy H)

/-- The universal ideal of a represented subfunctor is the underlying ideal at the identity. -/
theorem universalIdeal_ι : e.universalIdeal G.ι = (e.homEquiv (𝟙 H)).val := (rfl)

/-- A pullback of the universal ideal of a subfunctor gives the underlying classified ideal. -/
theorem universalIdeal_comap_ι {T : Over S} (t : T ⟶ H) :
    (e.universalIdeal G.ι).comap ((Over.pullback f).map t).left = (e.homEquiv t).val :=
  e.universalIdeal_comap G.ι t

end CategoryTheory.Functor.RepresentableBy
