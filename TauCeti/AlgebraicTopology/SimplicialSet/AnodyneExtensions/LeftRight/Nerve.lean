/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Right anodyne nerve maps and products

Taking a product with an identity preserves right anodyne nerve maps.
-/

public section

universe u

open CategoryTheory

namespace SSet.rightAnodyneExtensions

/-- If the nerve of `F` is right anodyne, so is the nerve of `F × id`. -/
lemma nerveMap_prod_id {C D E : Type u} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) (h : rightAnodyneExtensions (nerveMap F)) :
    rightAnodyneExtensions (nerveMap (F.prod (𝟭 E))) :=
  (rightAnodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk
    (nerve.prodIso C E) (nerve.prodIso D E)
    (nerve.prodIso_hom_whiskerRight E F))).2 (h.whiskerRight (nerve E))

end SSet.rightAnodyneExtensions
