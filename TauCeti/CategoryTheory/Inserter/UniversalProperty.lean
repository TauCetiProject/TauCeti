/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic

import Mathlib.CategoryTheory.EqToHom

/-!
# The universal property of inserters

For functors `F G : K ⥤ L`, a functor `X ⥤ Inserter F G` is the same as a functor `H : X ⥤ K`
together with a natural transformation `H ⋙ F ⟶ H ⋙ G`. The functor corresponding to `(H, η)` is
`Inserter.lift F G H η`, and the correspondence is the equivalence of types
`Inserter.functorEquiv F G`.
-/

@[expose] public section

namespace CategoryTheory.Inserter

open CategoryTheory

variable {X K L : Type*} [Category* X] [Category* K] [Category* L]

/-- Lift a functor and a natural transformation to a functor into the inserter. -/
def lift (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) : X ⥤ Inserter F G where
  obj x := { obj := H.obj x, hom := η.app x }
  map f := { hom := H.map f, comm := η.naturality f }
  map_id x := hom_ext (H.map_id x)
  map_comp f g := hom_ext (H.map_comp f g)

@[simp]
theorem lift_obj_obj (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) (x : X) :
    ((lift F G H η).obj x).obj = H.obj x :=
  rfl

@[simp]
theorem lift_obj_hom (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) (x : X) :
    ((lift F G H η).obj x).hom = η.app x :=
  rfl

@[simp]
theorem lift_map_hom (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G)
    {x y : X} (f : x ⟶ y) :
    ((lift F G H η).map f).hom = H.map f :=
  rfl

/-- The underlying functor of a lift is the given functor. -/
theorem lift_comp_proj (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    lift F G H η ⋙ proj F G = H :=
  rfl

/-- The structure transformation of a lift is the given natural transformation. -/
theorem lift_whiskerLeft_τ (F G : K ⥤ L) (H : X ⥤ K) (η : H ⋙ F ⟶ H ⋙ G) :
    Functor.whiskerLeft (lift F G H η) (τ F G) = η :=
  rfl

/-- Extract the universal data from a functor into the inserter. -/
def toPair (F G : K ⥤ L) (J : X ⥤ Inserter F G) :
    Σ H : X ⥤ K, H ⋙ F ⟶ H ⋙ G :=
  ⟨J ⋙ proj F G, Functor.whiskerLeft J (τ F G)⟩

@[simp]
theorem toPair_snd_app (F G : K ⥤ L) (J : X ⥤ Inserter F G) (x : X) :
    (toPair F G J).2.app x = (τ F G).app (J.obj x) :=
  rfl

/-- Functors into an inserter are equivalent to their universal data. -/
def functorEquiv (F G : K ⥤ L) :
    (X ⥤ Inserter F G) ≃ (Σ H : X ⥤ K, H ⋙ F ⟶ H ⋙ G) where
  toFun := toPair F G
  invFun p := lift F G p.1 p.2
  left_inv J := by
    refine Functor.hext (fun _ => rfl) ?_
    intro X Y f
    exact heq_of_eq (hom_ext rfl)
  right_inv p := by
    rcases p with ⟨H, η⟩
    rfl

/-- The forward map of `functorEquiv` extracts the universal data. -/
theorem functorEquiv_apply (F G : K ⥤ L) (J : X ⥤ Inserter F G) :
    functorEquiv F G J = toPair F G J :=
  rfl

/-- The inverse map of `functorEquiv` constructs the canonical lift. -/
theorem functorEquiv_symm_apply (F G : K ⥤ L)
    (p : Σ H : X ⥤ K, H ⋙ F ⟶ H ⋙ G) :
    (functorEquiv F G).symm p = lift F G p.1 p.2 :=
  rfl

end CategoryTheory.Inserter
