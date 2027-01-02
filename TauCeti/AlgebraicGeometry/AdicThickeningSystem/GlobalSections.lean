/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion.Basic

/-!
# Global sections on an adic thickening system

The rings of global sections of the levels form an inverse system. Its limit is the ring of
compatible functions on the infinitesimal neighbourhoods.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-- The inverse system of rings of global sections, with restriction along the transition
immersions. -/
-- Keep the level rings definitionally equal to the global sections of the level schemes.
noncomputable abbrev globalSectionsDiagram (T : AdicThickeningSystem.{u}) :
    ℕᵒᵖ ⥤ CommRingCat.{u} :=
  Functor.ofOpSequence (X := fun n ↦ Γ(T.X n, ⊤)) (fun n ↦ (T.ι n).appTop)

end TauCeti.AlgebraicGeometry.AdicThickeningSystem
