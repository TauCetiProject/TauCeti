/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic

/-!
# Base change of Čech nerves

The Čech nerve of the base change of a cover `U ⟶ X` along `X' ⟶ X` is the base change
of the Čech nerve in each degree. This compares Čech descent data before and after pullback.
`CategoryTheory.Arrow.isPullback_mapCechNerve_app` gives the pullback square for
`Arrow.mapCechNerve`.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] {f g : Arrow C}
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom]
  [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) ↦ g.left) fun _ ↦ g.hom]

/-- Pulling back an arrow along a map of bases pulls back each degree of its Čech nerve
along the same map. -/
theorem isPullback_mapCechNerve_app (F : f ⟶ g)
    (h : IsPullback F.left f.hom g.hom F.right) (n : ℕ) :
    IsPullback ((mapCechNerve F).app (op ⦋n⦌))
      (WidePullback.base (fun _ : Fin (n + 1) ↦ f.hom))
      (WidePullback.base (fun _ : Fin (n + 1) ↦ g.hom)) F.right := by
  exact TauCeti.CategoryTheory.Limits.isPullback_widePullback_lift
    (fun _ : Fin (n + 1) ↦ f.hom) (fun _ ↦ g.hom) F.right (fun _ ↦ F.left) (fun _ ↦ h)

end CategoryTheory.Arrow
