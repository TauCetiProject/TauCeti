/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Base change of Čech nerves

The map of Čech nerves induced by a pullback square is a pullback over the map of bases
in every degree. The lift is obtained by lifting each vertex along the original square.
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
  refine IsPullback.mk' (WidePullback.lift_base ..) ?_ ?_
  · intro T a b hab hbase
    refine WidePullback.hom_ext _ a b (fun i ↦ h.hom_ext ?_ ?_) hbase
    · simpa [mapCechNerve, Category.assoc] using
        congrArg (· ≫ WidePullback.π _ i) hab
    · simpa [Category.assoc] using hbase
  · intro T a b hab
    have w (i : Fin (n + 1)) : (a ≫ WidePullback.π _ i) ≫ g.hom = b ≫ F.right := by
      simpa [Category.assoc] using hab
    refine ⟨WidePullback.lift b (fun i ↦ h.lift _ _ (w i)) (fun i ↦ h.lift_snd ..),
      WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_, WidePullback.lift_base ..⟩
    · simp [mapCechNerve, Category.assoc]
    · simpa [mapCechNerve, Category.assoc] using hab.symm

end CategoryTheory.Arrow
