/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Opens supporting sections of a torsor

On the site of opens of a topological space, the opens supporting a torsor section form
a lower set whose union is the whole space.
-/

public section

open Opposite TopologicalSpace

universe u v

namespace CategoryTheory.Sheaf.Torsor

variable {X : Type u} [TopologicalSpace X]
  {G : Sheaf (Opens.grothendieckTopology X) GrpCat.{v}} (T : Torsor G)

/-- The opens over which a torsor has a section form a lower set. -/
def opensWithSection : LowerSet (Opens X) where
  carrier := {U | Nonempty (T.sheaf.obj.obj (op U))}
  lower' := fun _ _ h ⟨p⟩ ↦ ⟨T.sheaf.obj.map (homOfLE h).op p⟩

/-- An open belongs to this lower set exactly when the torsor has a section over it. -/
@[simp]
lemma mem_opensWithSection (U : Opens X) :
    U ∈ T.opensWithSection ↔ Nonempty (T.sheaf.obj.obj (op U)) :=
  Iff.rfl

/-- The opens over which a torsor has a section cover the space. -/
lemma iSup_opensWithSection_eq_top : ⨆ U : ↥T.opensWithSection, U.val = ⊤ :=
  (Opens.coversTop_iff X (fun U : ↥T.opensWithSection ↦ U.val)).1 T.coversTop

end CategoryTheory.Sheaf.Torsor
