/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange

/-!
# Recognising elliptic curves on an open cover

If a pointed scheme becomes an elliptic curve over each member of an open cover of its base,
then it admits a pointed Weierstrass atlas
(`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_openCover`). After translating
the local origins to the given section, the local charts compose with the open immersions
to give charts over the original base.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} {π : X ⟶ S} {s : S ⟶ X}

/-- A pointed scheme over `S` whose restriction to each member of an open cover of `S` is an
elliptic curve has a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_openCover (hs : s ≫ π = 𝟙 S) (𝒰 : S.OpenCover)
    (h : ∀ i, ∃ (E : EllipticCurveGeom (𝒰.X i)) (g : E.carrier ⟶ X),
      IsPullback g E.structureMap π (𝒰.f i)) :
    Nonempty (PointedWeierstrassAtlas π s) := by
  replace h (i) :=
    let ⟨E, _, H⟩ := h i
    Exists.intro E (GrpObj.exists_isPullback_and_one_left_comp_eq (Over.mk E.structureMap)
      (x := 𝒰.f i ≫ s) H (by rw [Category.assoc, hs, Category.comp_id]))
  simp only [EllipticCurveGeom.one_left, Over.mk_left, Over.mk_hom] at h
  choose E g H h₀ using fun x : S ↦ h (𝒰.idx x)
  let A (x : S) := (E x).localModel.some
  choose y hy using fun x : S ↦ 𝒰.covers x
  choose i z hz using fun x : S ↦ (A x).covers (y x)
  let c (x : S) := (A x).chart (i x)
  exact ⟨{
    index := S
    chart x :=
      { c x with
        baseMap := (c x).baseMap ≫ 𝒰.f (𝒰.idx x)
        baseMap_open := inferInstance
        toTotal := (c x).toTotal ≫ g x
        isPullback := (c x).isPullback.paste_horiz (H x)
        pulledZero_toTotal := by
          rw [(c x).pulledZero_toTotal_assoc, h₀, Category.assoc] }
    covers x := ⟨x, z x, (Scheme.Hom.comp_apply (c x).baseMap (𝒰.f (𝒰.idx x)) (z x)).trans
      (by rw [hz, hy])⟩ }⟩

end TauCeti.AlgebraicGeometry
