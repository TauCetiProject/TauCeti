/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit

/-!
# Finite products in filtered 2-colimits

A filtered 2-colimit has finite products if each stage has finite products and each stage
functor preserves them. Move a finite family to a common stage and take its product there.
Filteredness supplies a stage even for the empty family.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Limits

/-- The filtered 2-colimit has finite products if each stage has finite products and each
stage functor preserves them. -/
instance hasFiniteProducts {I : Type u} [Category.{v} I] [IsFiltered I]
    {G : LocallyDiscrete I ⥤ᵖ Cat.{v', u'}} [∀ i : I, HasFiniteProducts (G.obj (.mk i))]
    [∀ i : I, PreservesFiniteProducts (ι G i)] :
    HasFiniteProducts (FilteredTwoColimit G) where
  out n := by
    classical
    constructor
    intro K
    let j (i : Fin n) := (K.obj ⟨i⟩).stage
    obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
    let a (i : Fin n) : j i ⟶ k := (hk (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
    let X (i : Fin n) := (G.map (a i).toLoc).toFunctor.obj (K.obj ⟨i⟩).obj
    exact hasLimit_of_iso (F := Discrete.functor X ⋙ ι G k)
      (Discrete.natIso (fun i ↦ (ιCompIso (F := G) (a i.as)).app (K.obj i).obj))

end TauCeti.CategoryTheory.FilteredTwoColimit
