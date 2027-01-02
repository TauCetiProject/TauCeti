/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray

/-!
# The Leray edge map over an affine base

For a morphism of schemes over `Spec R`, the Leray edge map on cohomology is `R`-linear.
This permits comparisons of module lengths in the five-term exact sequence, for example when
studying first cohomology along modifications of a surface.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- For a morphism over `Spec R`, the Leray edge map is `R`-linear. -/
noncomputable def lerayEdgeBaseLinear (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))]
    (N : Y.Modules) (n : ℕ) :
    Cohomology ((Scheme.Modules.pushforward g).obj N) n →ₗ[R] Cohomology N n where
  toFun := g.lerayEdge N n
  map_add' := map_add _
  map_smul' r x := by
    rw [base_smul_cohomology, base_smul_cohomology, g.lerayEdge_smul,
      g.appTop_baseRingToGlobalSections, RingHom.id_apply]

/-- The linear Leray edge map has the underlying additive edge map. -/
@[simp]
lemma lerayEdgeBaseLinear_apply (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [g.IsOver (Spec (.of R))]
    (N : Y.Modules) (n : ℕ) (x : Cohomology ((Scheme.Modules.pushforward g).obj N) n) :
    g.lerayEdgeBaseLinear R N n x = g.lerayEdge N n x :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
