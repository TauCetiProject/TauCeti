/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Category.MfldCat.OfModel
public import TauCeti.Geometry.Manifold.DeRham.Map

/-!
# The de Rham complex as a functor

The de Rham complex of smooth real forms and the pullback of forms along smooth maps
(`TauCeti.deRhamComplex.map`) form a contravariant functor `TauCeti.deRhamFunctor` from the
category of smooth manifolds with a fixed model with corners to cochain complexes of real vector
spaces.
-/

public noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

universe w uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The de Rham complex as a contravariant functor on smooth manifolds with a fixed model. Its body
is exposed so that `TauCeti.deRhamFunctor_map` can identify its maps, whose types mention the
objects `(deRhamFunctor I).obj M`, with `TauCeti.deRhamComplex.map`. -/
@[expose] def deRhamFunctor :
    (ModelWithCorners.MfldCat.{w} I ∞)ᵒᵖ ⥤ CochainComplex (ModuleCat.{max uE w} ℝ) ℕ where
  obj M := deRhamComplex I M.unop
  map f := deRhamComplex.map f.unop f.unop.hom.contMDiff
  map_id _ := deRhamComplex.map_id
  map_comp f g := deRhamComplex.map_comp g.unop f.unop g.unop.hom.contMDiff f.unop.hom.contMDiff

/-- The de Rham functor sends a manifold to its de Rham complex. -/
@[simp]
theorem deRhamFunctor_obj (M : (ModelWithCorners.MfldCat.{w} I ∞)ᵒᵖ) :
    (deRhamFunctor I).obj M = deRhamComplex I M.unop :=
  (rfl)

/-- The de Rham functor sends a smooth map to the pullback of forms along it. -/
@[simp]
theorem deRhamFunctor_map {M N : (ModelWithCorners.MfldCat.{w} I ∞)ᵒᵖ} (f : M ⟶ N) :
    (deRhamFunctor I).map f = deRhamComplex.map f.unop f.unop.hom.contMDiff :=
  (rfl)

end TauCeti
