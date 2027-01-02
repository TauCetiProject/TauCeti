/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Limits
public import TauCeti.CategoryTheory.Inserter.Accessible.Limits
public import TauCeti.CategoryTheory.Inserter.Joint
public import TauCeti.CategoryTheory.Presentable.Pi

/-!
# Joint inserters of accessible functors are accessible

Let `F i, G i : K ⥤ L i` be fewer than `κ` pairs of `κ`-accessible functors on a `κ`-accessible
category `K`, with locally small targets, such that every `F i` preserves `κ`-presentable objects.
Suppose that for some infinite cardinal `lam < κ` the category `K` has and all `F i` and `G i`
preserve colimits of chains indexed by `lam`. Then the joint inserter is `κ`-accessible
(`isCardinalAccessibleCategory_jointInserter`), and an object of it is `κ`-presentable exactly when
its underlying object is (`isCardinalPresentable_jointInserter_iff`).

This is the theorem on a single inserter, applied to the functors `K ⥤ ∀ i, L i` with components
`F i` and `G i`: the first of them preserves `κ`-presentable objects since there are fewer than `κ`
indices. The projection `Inserter.proj` to `K` reflects isomorphisms and preserves `κ`-filtered
colimits and colimits of `lam`-indexed chains; these are instances.

## References

* L. Positselski, *Notes on limits of accessible categories*, arXiv:2310.16773, Remark 4.6.
-/

public section

namespace CategoryTheory.Inserter.Accessible

open Limits

universe w t v₁ v₂ u₁ u₂

variable {ι : Type t} {K : Type u₁} [Category.{v₁} K] {L : ι → Type u₂} [∀ i, Category.{v₂} (L i)]
  {F G : ∀ i, K ⥤ L i} (κ lam : Cardinal.{w}) [Fact κ.IsRegular]
  (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hι : HasCardinalLT ι κ)
  [IsCardinalAccessibleCategory K κ] [∀ i, LocallySmall.{w} (L i)]
  [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
  [∀ i, (F i).PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType K]
  [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
  [∀ i, PreservesColimitsOfShape lam.ord.ToType (G i)]

include hlam₀ hlamκ hι

/-- Let `F i, G i : K ⥤ L i` be fewer than `κ` pairs of `κ`-accessible functors, with `K`
`κ`-accessible and every `L i` locally small, such that every `F i` preserves `κ`-presentable
objects. Suppose that for some infinite cardinal `lam < κ` the category `K` has and all `F i` and
`G i` preserve colimits of `lam`-indexed chains. Then the joint inserter is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_jointInserter :
    IsCardinalAccessibleCategory (JointInserter F G) κ := by
  have : Small.{w} ι := hι.small
  have := Functor.preservesCardinalPresentable_pi' F κ hι
  exact isCardinalAccessibleCategory_inserter κ lam hlam₀ hlamκ

/-- Under the hypotheses of `isCardinalAccessibleCategory_jointInserter`, an object of the joint
inserter is `κ`-presentable exactly when its underlying object is. -/
theorem isCardinalPresentable_jointInserter_iff (E : JointInserter F G) :
    IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj κ := by
  have : Small.{w} ι := hι.small
  have := Functor.preservesCardinalPresentable_pi' F κ hι
  exact isCardinalPresentable_inserter_iff κ lam hlam₀ hlamκ E

/-- Under the hypotheses of `isCardinalAccessibleCategory_jointInserter`, the projection of the
joint inserter preserves `κ`-presentable objects. -/
theorem preservesCardinalPresentable_proj_jointInserter :
    (Inserter.proj (Functor.pi' F) (Functor.pi' G)).PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable E hE :=
    (isCardinalPresentable_jointInserter_iff κ lam hlam₀ hlamκ hι E).mp hE

end CategoryTheory.Inserter.Accessible
