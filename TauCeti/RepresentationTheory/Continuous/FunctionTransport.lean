/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Covariant functions and continuous intertwiners

* `ContRepresentation.IsCovariant` states covariance with an arbitrary scalar automorphy factor.
* `ContRepresentation.isCovariant_iff` and `ContRepresentation.IsCovariant.apply` expose its
  defining equation to downstream modules.
* `ContRepresentation.IsCovariant.comp_intertwiner` transports covariance through an intertwiner.
-/

public section

open scoped ContRepresentation

variable {R G X V W : Type*} [Ring R] [Monoid G] [MulAction G X]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module R W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

namespace ContRepresentation

/-- Covariance of a vector-valued function, with an arbitrary scalar automorphy factor. -/
@[expose]
def IsCovariant (π : ContRepresentation R G V) (j : G → X → R) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = j g x • π g (F x)

/-- Covariance is equivalent to its pointwise transformation equation. -/
theorem isCovariant_iff {j : G → X → R} {F : X → V} :
    π.IsCovariant j F ↔ ∀ g x, F (g • x) = j g x • π g (F x) := Iff.rfl

/-- Evaluate the transformation equation of a covariant function. -/
theorem IsCovariant.apply {j : G → X → R} {F : X → V}
    (hF : π.IsCovariant j F) (g : G) (x : X) :
    F (g • x) = j g x • π g (F x) := hF g x

/-- A continuous intertwiner preserves covariance. -/
theorem IsCovariant.comp_intertwiner {j : G → X → R} {F : X → V}
    (hF : π.IsCovariant j F) (T : π →ⁱL ρ) : ρ.IsCovariant j (fun x => T (F x)) := by
  intro g x
  change T (F (g • x)) = j g x • ρ g (T (F x))
  rw [hF.apply, map_smul, T.isIntertwining]

end ContRepresentation
