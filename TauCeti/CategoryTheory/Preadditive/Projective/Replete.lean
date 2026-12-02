/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.Limits.Replete

/-!
# Categories with enough projectives are replete

A category with enough projectives is replete (`TauCeti.IsReplete`), with no hypothesis on the
existence of limits, since repleteness only speaks of the limit cones that exist. Given a tower
`⋯ ⟶ F 1 ⟶ F 0` with epimorphic transitions, an epimorphism `P ⟶ F 0` out of a projective object
lifts recursively along the transitions to a cone over the tower with vertex `P`. The cone factors
through every limit cone, whose projection to `F 0` is therefore an epimorphism.

## Main declarations

* `TauCeti.IsReplete.of_enoughProjectives`: a category with enough projectives is replete.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C]

namespace IsReplete

variable {F : ℕᵒᵖ ⥤ C} (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op))
  {P : C} [Projective P]

/-- Recursive lifts `P ⟶ F n` of a morphism `P ⟶ F 0` out of a projective object along the
epimorphic transitions of a tower. -/
@[expose] noncomputable def projectiveLift (p : P ⟶ F.obj (op 0)) : ∀ n : ℕ, P ⟶ F.obj (op n)
  | 0 => p
  | n + 1 =>
    haveI := hF n
    Projective.factorThru (projectiveLift p n) (F.map (homOfLE (Nat.le_succ n)).op)

lemma projectiveLift_zero (p : P ⟶ F.obj (op 0)) : projectiveLift hF p 0 = p :=
  rfl

@[reassoc (attr := simp)]
lemma projectiveLift_succ_comp (p : P ⟶ F.obj (op 0)) (n : ℕ) :
    projectiveLift hF p (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op = projectiveLift hF p n := by
  have := hF n
  exact Projective.factorThru_comp _ _

/-- The cone over a tower with epimorphic transitions given by the recursive lifts of a morphism
`P ⟶ F 0` out of a projective object. -/
@[expose] noncomputable def projectiveLiftCone (p : P ⟶ F.obj (op 0)) : Cone F where
  pt := P
  π := NatTrans.ofOpSequence (projectiveLift hF p) fun n ↦ by
    simp

@[simp]
lemma projectiveLiftCone_π_app (p : P ⟶ F.obj (op 0)) (n : ℕ) :
    (projectiveLiftCone hF p).π.app (op n) = projectiveLift hF p n :=
  rfl

/-- **A category with enough projectives is replete.** No limits are assumed: for a tower with
epimorphic transitions and any limit cone, the epimorphism `Projective.π (F 0)` factors through
the projection of the limit cone to `F 0`, which is therefore an epimorphism. -/
theorem of_enoughProjectives [EnoughProjectives C] : IsReplete C where
  epi_π_app_zero {F} hF {c} hc := by
    have h := hc.fac (projectiveLiftCone hF (Projective.π (F.obj (op 0)))) (op 0)
    rw [projectiveLiftCone_π_app, projectiveLift_zero] at h
    -- the vertex of the cone is `Projective.over (F 0)` only up to unfolding, so the instance
    -- `Projective.π_epi` is supplied by hand
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (Projective.π_epi _) h

end IsReplete

end TauCeti
