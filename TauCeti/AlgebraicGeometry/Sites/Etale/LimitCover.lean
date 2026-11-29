/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Limits.Affine.Covering

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Descent of étale covering families along inverse limits

A family of étale morphisms to one stage covers the inverse limit if and only if it covers
after base change to some later stage. This supplies the covering part of the comparison
between the stage and limit small étale sites used for continuity in degree zero.

## References

* [Stacks Project, Lemma 32.4.10](https://stacks.math.columbia.edu/tag/05F4)
* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme

universe u v

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
variable {D : J ⥤ Scheme.{u}} [∀ j, CompactSpace (D.obj j)]
  [∀ {j k : J} (g : j ⟶ k), IsAffineHom (D.map g)]

section Covers

variable {S : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}

/-- The family of arrows to the terminal object obtained by pulling back a family of étale
schemes. -/
noncomputable def etalePullbackFamily (f : ∀ a, X a ⟶ S) [∀ a, Etale (f a)]
    {T : Scheme.{u}} (p : T ⟶ S) (a : ι) :
    Etale.mk (pullback.snd (f a) p) ⟶ Etale.mk (𝟙 T) :=
  MorphismProperty.Over.homMk (pullback.snd (f a) p) (Category.comp_id _)

/-- The arrows of the pulled-back cover have the canonical second projections as their
underlying scheme morphisms. -/
@[simp]
theorem etalePullbackFamily_left (f : ∀ a, X a ⟶ S) [∀ a, Etale (f a)]
    {T : Scheme.{u}} (p : T ⟶ S) (a : ι) :
    (etalePullbackFamily f p a).left = pullback.snd (f a) p :=
  (rfl)

end Covers

/-- A family of étale schemes at a fixed stage covers the terminal object of the small étale
site of the limit exactly when it covers at a later stage. -/
theorem ofArrows_etalePullbackFamily_mem_smallEtaleTopology_iff_of_isLimit
    {c : Cone D} (hc : IsLimit c) {i : J} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ a, X a ⟶ D.obj i) [∀ a, Etale (f a)] :
    Sieve.ofArrows _ (etalePullbackFamily f (c.π.app i)) ∈
        smallEtaleTopology c.pt (Etale.mk (𝟙 c.pt)) ↔
      ∃ (j : J) (g : j ⟶ i), Sieve.ofArrows _ (etalePullbackFamily f (D.map g)) ∈
        smallEtaleTopology (D.obj j) (Etale.mk (𝟙 (D.obj j))) := by
  simp only [ofArrows_mem_smallEtaleTopology_iff, etalePullbackFamily_left]
  exact jointlySurjective_pullback_iff_of_isLimit hc f fun a ↦ (f a).isOpenMap

end AlgebraicGeometry.Scheme
