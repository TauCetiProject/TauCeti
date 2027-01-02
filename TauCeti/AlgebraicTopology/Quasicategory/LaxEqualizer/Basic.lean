/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.Conservative
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer.Basic

/-!
# Lax equalizers of quasicategories

For functors `f g : A ⟶ X` of quasicategories, `SSet.homotopyEqualizer f g` models their
lax equalizer. Indeed it pulls back the categorical fibration from the arrow quasicategory
of `X` to the diagrams on the two endpoints along the pair `(f, g)`. The arrow over a
vertex `a` goes from `f a` to `g a` and need not be invertible. The equalizer in the
∞-category of quasicategories instead requires an equivalence. The full subcategory
`SSet.homotopyEqualizer.equalizer` in `LaxEqualizer/Equalizer.lean` imposes that condition.
When `X` is Kan, every edge is invertible and these constructions agree.

The projection to `A` is a conservative categorical fibration. Equivalences in the pullback
are detected on the two factors, and the endpoints already detect equivalences between arrows.

For every simplicial set `K`, applying `Fun(K, −)` and taking cores gives a pullback of
Kan complexes along a Kan fibration (`SSet.homotopyEqualizer.isPullback_core_ihom`).
Thus one can test the pullback on the mapping spaces used by the simplicial category of
quasicategories.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Definition II.1.4 and
  Proposition II.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace SSet

namespace homotopyEqualizer

variable {A X : SSet.{u}} (f g : A ⟶ X)

instance innerFibration_parameter [Quasicategory X] : InnerFibration (parameter f g) :=
  InnerFibration.of_isPullback (isPullback f g)

variable [Quasicategory A] [Quasicategory X]

instance quasicategory : Quasicategory (homotopyEqualizer f g) :=
  quasicategory_of_innerFibration (parameter f g)

instance categoricalFibration_parameter : CategoricalFibration (parameter f g) :=
  CategoricalFibration.of_isPullback (isPullback f g)

/-- The mapping-space universal property of the lax equalizer. On the cores of diagram
quasicategories the defining square is a pullback along the Kan fibration induced by
endpoint evaluation. -/
theorem isPullback_core_ihom (K : SSet.{u}) :
    IsPullback (core.map ((ihom K).map (path f g))) (core.map ((ihom K).map (parameter f g)))
      (core.map ((ihom K).map ((pre ∂Δ[1].ι).app X)))
      (core.map ((ihom K).map (pathEndpoints f g))) :=
  core.isPullback_map ((isPullback f g).map (ihom K))

/-- A morphism in the lax equalizer is an equivalence precisely when its underlying
morphism is an equivalence. -/
theorem isEquivalence_map_parameter_iff {x y : (homotopyEqualizer f g) _⦋0⦌} (e : Edge x y) :
    (e.map (parameter f g)).IsEquivalence ↔ e.IsEquivalence := by
  refine ⟨fun he ↦ Edge.isEquivalence_of_isPullback (isPullback f g) e ?_ he, fun he ↦ he.map _⟩
  refine Edge.isEquivalence_of_forall_exists_map_pre _ fun v ↦
    ⟨_, ∂Δ[1].ι, ⟨v, by rw [boundary_obj_eq_univ 0 1]; exact Set.mem_univ _⟩, rfl, ?_⟩
  apply (Edge.isEquivalence_iff_of_edge_eq (e.map_map_edge_of_comp_eq (isPullback f g).w)).2
  rw [Edge.map_comp]
  exact he.map _

/-- The projection from the lax equalizer is conservative. -/
instance reflectsIsomorphisms_mapHomotopyCategory_parameter :
    (mapHomotopyCategory (parameter f g)).ReflectsIsomorphisms :=
  (reflectsIsomorphisms_mapHomotopyCategory_iff _).2 fun _ _ e ↦
    (isEquivalence_map_parameter_iff f g e).1

end homotopyEqualizer

end SSet
