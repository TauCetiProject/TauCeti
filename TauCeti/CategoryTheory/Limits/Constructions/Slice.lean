/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# The slice of a cofiltered diagram over one of its members

Let `F : I ⥤ C` be a diagram and `i₀ : I`. The members of `F` over `i₀` are objects over `F.obj i₀`,
and form the diagram `Over.post F : Over i₀ ⥤ Over (F.obj i₀)`. This file writes it as an inverse
system `F.sliceDiagram i₀` indexed by the opposite of the category `(Over i₀)ᵒᵖ`, which is filtered
when `I` is cofiltered. This is the shape in which descent over a fixed base is stated. A cone `c` of
`F` gives the cone `c.sliceCone i₀` of `F.sliceDiagram i₀`, and if `I` is cofiltered and `c` is a
limit cone, then the point of `c` is also the limit of the members over `i₀`.

`F.sliceDiagram i₀` and `c.sliceCone i₀` are abbreviations, so `simp` unfolds them and proves the
lemmas on their components below by itself; the lemmas are for `rw` and are not tagged `simp`.

## Main definitions

* `CategoryTheory.Functor.sliceDiagram`: the members of a diagram over `i₀`, as objects over
  `F.obj i₀`.
* `CategoryTheory.Limits.Cone.sliceCone`: the cone on them given by a cone of the diagram.
* `CategoryTheory.Limits.IsLimit.mapConeForgetSliceCone`: if `c` is a limit cone, then so is the
  image of `c.sliceCone i₀` under the forgetful functor to `C`.
-/

public section

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I]

/-- The members of `F` over `i₀`, as an inverse system of objects over `F.obj i₀` indexed by the
opposite of a category which is filtered when `I` is cofiltered. -/
abbrev Functor.sliceDiagram (F : I ⥤ C) (i₀ : I) : (Over i₀)ᵒᵖᵒᵖ ⥤ Over (F.obj i₀) :=
  (opOpEquivalence (Over i₀)).functor ⋙ Over.post F

variable {F : I ⥤ C} {i₀ : I}

/-- The structure morphism of a member of `F` over `i₀` is the transition morphism of `F`. -/
lemma Functor.sliceDiagram_obj_hom (j : (Over i₀)ᵒᵖᵒᵖ) :
    ((F.sliceDiagram i₀).obj j).hom = F.map j.unop.unop.hom := rfl

namespace Limits

variable {c : Cone F}

/-- The cone of `F.sliceDiagram i₀` given by a cone of `F`. -/
abbrev Cone.sliceCone (c : Cone F) (i₀ : I) : Cone (F.sliceDiagram i₀) :=
  ((Over.conePost F i₀).obj c).whisker (opOpEquivalence (Over i₀)).functor

/-- The structure morphism of the point of `c.sliceCone i₀` is the projection of `c` to `i₀`. -/
lemma Cone.sliceCone_pt_hom : (c.sliceCone i₀).pt.hom = c.π.app i₀ := rfl

/-- The projections of `c.sliceCone i₀` are those of `c`. -/
lemma Cone.sliceCone_π_app_left (j : (Over i₀)ᵒᵖᵒᵖ) :
    ((c.sliceCone i₀).π.app j).left = c.π.app j.unop.unop.left := rfl

/-- The point of a limit cone of a cofiltered diagram `F` is also the limit of the members of `F`
over `i₀`: the image of `c.sliceCone i₀` under the forgetful functor is a limit cone. -/
noncomputable def IsLimit.mapConeForgetSliceCone [IsCofilteredOrEmpty I] (hc : IsLimit c) (i₀ : I) :
    IsLimit ((Over.forget (F.obj i₀)).mapCone (c.sliceCone i₀)) :=
  have : IsConnected (Over i₀) := IsCofiltered.isConnected _
  ((isLimitOfPreserves (Over.forget _) (Over.isLimitConePost i₀ hc)).whiskerEquivalence
    (opOpEquivalence (Over i₀))).ofIsoLimit (Functor.mapConeWhisker _).symm

end Limits

end CategoryTheory
