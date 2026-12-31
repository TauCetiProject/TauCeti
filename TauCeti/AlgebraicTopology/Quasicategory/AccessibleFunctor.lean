/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFilteredColimit

/-!
# Accessible maps of simplicial sets

A map `f : C ⟶ D` of simplicial sets, typically a functor of quasicategories, is *accessible*
(`SSet.IsAccessibleFunctor`) if it preserves `κ`-filtered colimits
(`SSet.PreservesCardinalFilteredColimits`) for some regular cardinal `κ` of the universe `w` of the
diagrams. This is the analogue for quasicategories of Mathlib's
`CategoryTheory.Functor.IsAccessible`. Like Mathlib's predicate, it asks nothing of the source,
whereas Lurie defines accessible functors on accessible quasicategories only. Accessibility is a
hypothesis of the adjoint functor theorem: a functor between presentable quasicategories has a left
adjoint exactly when it is accessible and preserves small limits.

As preserving `κ`-filtered colimits is monotone in `κ`, an accessible map preserves `κ`-filtered
colimits for arbitrarily large regular cardinals `κ`
(`SSet.IsAccessibleFunctor.exists_isRegular_gt`), and a `w`-small family of accessible maps
preserves `κ`-filtered colimits for a common regular cardinal above any given bound
(`SSet.IsAccessibleFunctor.exists_isRegular_gt_forall`). In particular accessible maps compose.

For nerves of preorders accessibility is automatic when the source is small: every map from the
nerve of a preorder with fewer than `κ` elements to the nerve of a preorder preserves `κ`-filtered
colimits (`SSet.preservesCardinalFilteredColimits_nerve_of_hasCardinalLT`), so every map from the
nerve of a `w`-small preorder to the nerve of a preorder is accessible
(`SSet.isAccessibleFunctor_nerve`). An accessible map need not preserve `ℵ₀`-filtered colimits,
however: `SSet.not_preservesCardinalFilteredColimits_aleph0_nerveMap_top_le` gives a map from the
nerve of the countable preorder `WithTop ℕ` that does not.

## Main declarations

* `SSet.IsAccessibleFunctor f`: the map `f` is accessible.
* `SSet.PreservesCardinalFilteredColimits.isAccessibleFunctor`: a map preserving `κ`-filtered
  colimits for some cardinal `κ`, regular or not, is accessible.
* `SSet.IsAccessibleFunctor.exists_isRegular_gt`: an accessible map preserves `κ`-filtered colimits
  for some regular `κ` above any given cardinal.
* `SSet.IsAccessibleFunctor.exists_isRegular_gt_forall`: a `w`-small family of accessible maps
  preserves filtered colimits at a common regular cardinal above any given bound.
* `SSet.IsAccessibleFunctor.of_isIso`, `SSet.IsAccessibleFunctor.comp`,
  `SSet.IsAccessibleFunctor.of_isTerminal`: isomorphisms, composites of accessible maps, and maps to
  a terminal simplicial set are accessible.
* `SSet.isAccessibleFunctor_nerve`: a map from the nerve of a small preorder to the nerve of a
  preorder is accessible.

## References

* J. Lurie, *Higher Topos Theory*, Definition 5.4.2.5, Remark 5.4.2.6, Corollary 5.5.2.9
  and Theorem 5.5.3.18.
-/

public section

open CategoryTheory Limits Opposite Simplicial Cardinal

universe w u

namespace SSet

/-- A map `f : C ⟶ D` of simplicial sets is *accessible*, relative to a universe `w`, if it
preserves `κ`-filtered colimits for some regular cardinal `κ : Cardinal.{w}`. -/
@[univ_out_params, pp_with_univ]
class IsAccessibleFunctor {C D : SSet.{u}} (f : C ⟶ D) : Prop where
  exists_cardinal (f) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ PreservesCardinalFilteredColimits f κ

variable {C D E : SSet.{u}}

/-- A map that preserves `κ`-filtered colimits is accessible. The cardinal `κ` need not be regular,
since `f` then also preserves `κ'`-filtered colimits for every regular `κ' ≥ κ`. -/
lemma PreservesCardinalFilteredColimits.isAccessibleFunctor (f : C ⟶ D) (κ : Cardinal.{w})
    [PreservesCardinalFilteredColimits f κ] : IsAccessibleFunctor.{w} f where
  exists_cardinal := ⟨Order.succ (κ ⊔ ℵ₀), isRegular_succ le_sup_right,
    .of_le f (le_sup_left.trans (Order.le_succ (κ ⊔ ℵ₀)))⟩

namespace IsAccessibleFunctor

/-- An accessible map preserves `κ`-filtered colimits for some regular cardinal `κ` above any given
cardinal `μ`. -/
theorem exists_isRegular_gt (f : C ⟶ D) [IsAccessibleFunctor.{w} f] (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧ PreservesCardinalFilteredColimits f κ := by
  obtain ⟨κ, hκ, _⟩ := exists_cardinal.{w} f
  exact ⟨Order.succ (μ ⊔ κ), Order.lt_succ_of_le le_sup_left,
    isRegular_succ (hκ.aleph0_le.trans le_sup_right),
    .of_le f (le_sup_right.trans (Order.le_succ (μ ⊔ κ)))⟩

/-- For a `w`-small family of accessible maps of simplicial sets and a cardinal `μ` in universe
`w`, there is a regular cardinal `κ > μ` such that every map in the family preserves
`κ`-filtered colimits. -/
theorem exists_isRegular_gt_forall {ι : Type*} [Small.{w} ι] {X Y : ι → SSet.{u}}
    (f : ∀ i, X i ⟶ Y i) [∀ i, IsAccessibleFunctor.{w} (f i)] (μ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, μ < κ ∧ κ.IsRegular ∧
      ∀ i, PreservesCardinalFilteredColimits (f i) κ := by
  obtain ⟨κ, hκ⟩ := Classical.axiomOfChoice fun i ↦ exists_cardinal.{w} (f i)
  obtain ⟨b, hb⟩ := Cardinal.bddAbove_of_small (s := Set.range κ)
  refine ⟨Order.succ (μ ⊔ b ⊔ ℵ₀), Order.lt_succ_of_le (le_sup_left.trans le_sup_left),
    isRegular_succ le_sup_right, fun i ↦ ?_⟩
  have := (hκ i).2
  refine PreservesCardinalFilteredColimits.of_le (κ := κ i) (f i) ?_
  calc
    κ i ≤ b := hb (Set.mem_range_self i)
    _ ≤ μ ⊔ b := le_sup_right
    _ ≤ μ ⊔ b ⊔ ℵ₀ := le_sup_left
    _ ≤ Order.succ (μ ⊔ b ⊔ ℵ₀) := Order.le_succ _

/-- Isomorphisms are accessible. -/
instance of_isIso (f : C ⟶ D) [IsIso f] : IsAccessibleFunctor.{w} f :=
  PreservesCardinalFilteredColimits.isAccessibleFunctor f ℵ₀

/-- The identity is accessible. -/
instance id : IsAccessibleFunctor.{w} (𝟙 C) :=
  of_isIso _

/-- A composite of accessible maps is accessible. -/
instance comp (f : C ⟶ D) (g : D ⟶ E) [IsAccessibleFunctor.{w} f] [IsAccessibleFunctor.{w} g] :
    IsAccessibleFunctor.{w} (f ≫ g) := by
  obtain ⟨κ, _, _⟩ := exists_cardinal.{w} f
  obtain ⟨κ', h, _, _⟩ := exists_isRegular_gt.{w} g κ
  have : PreservesCardinalFilteredColimits f κ' := .of_le f h.le
  exact PreservesCardinalFilteredColimits.isAccessibleFunctor (f ≫ g) κ'

/-- Every map to a terminal simplicial set, such as `Δ[0]`, is accessible. -/
lemma of_isTerminal (f : C ⟶ D) (hD : IsTerminal D) : IsAccessibleFunctor.{w} f :=
  have := PreservesCardinalFilteredColimits.of_isTerminal (κ := ℵ₀) f hD
  PreservesCardinalFilteredColimits.isAccessibleFunctor f ℵ₀

end IsAccessibleFunctor

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Every map from the nerve of a `w`-small preorder to the nerve of a preorder is accessible. -/
instance isAccessibleFunctor_nerve [Small.{w} P] (f : nerve P ⟶ nerve Q) :
    IsAccessibleFunctor.{w} f :=
  let ⟨κ, hκ, hP⟩ := HasCardinalLT.exists_regular_cardinal.{w} P
  ⟨κ, hκ, preservesCardinalFilteredColimits_nerve_of_hasCardinalLT hP f⟩

end Preorder

end SSet
