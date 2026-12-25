/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Map
public import TauCeti.Algebra.Category.Ring.Pullback.FilteredColimits

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.FilteredColimits
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FilteredColimits

/-!
# The Milnor boundary commutes with filtered colimits of squares

Let `α₁ : F₁ ⟶ G` and `α₂ : F₂ ⟶ G` be a cospan of filtered diagrams of rings such that at every
stage `j` one of the maps `F₁ j → G j` and `F₂ j → G j` is surjective, and let `A₁ → Q ← A₂` be the
colimit cospan. Then one of the maps `A₁ → Q` and `A₂ → Q` is surjective, the ring `A₁ ×_Q A₂` is
the colimit of the rings `D j = F₁ j ×_{G j} F₂ j`, and the Milnor boundary

```text
δ : K₁(Q) → K₀(A₁ ×_Q A₂)
```

is the colimit of the boundaries `δ_j : K₁(G j) → K₀(D j)`. Concretely, `δ` is compatible with the
boundaries `δ_j`, it is determined by them because every element of `K₁(Q)` comes from a stage, and
an equation `y = δ(x)` between elements coming from a stage holds at a later stage because `K₀`
commutes with filtered colimits.

## Main results

* `TauCeti.KZero.map_pullbackTransitionHom_milnorBoundary` and
  `TauCeti.KZero.map_pullbackLegHom_milnorBoundary`: the boundaries `δ_j` are compatible with the
  transition maps and with `δ`.
* `TauCeti.KZero.eq_milnorBoundary_iff`: `δ` is the only homomorphism compatible with all `δ_j`.
* `TauCeti.KZero.exists_milnorBoundary_eq_map`: every boundary over the colimit is the image of a
  boundary at a stage.
* `TauCeti.KZero.exists_map_eq_milnorBoundary`: an equation `y = δ(x)` over the colimit holds at a
  later stage.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–4,
  for the boundary.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, for `K₀` of a
  filtered colimit, and Chapter III, Theorem 2.6, for the boundary.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits RingCat RingHom

namespace TauCeti.KZero

universe v u w

section Diagram

variable {J : Type*} [Category* J] {F₁ F₂ G : J ⥤ RingCat.{w}} {α₁ : F₁ ⟶ G} {α₂ : F₂ ⟶ G}
  (h : ∀ j, Function.Surjective (α₁.app j) ∨ Function.Surjective (α₂.app j))

/-- **The Milnor boundaries of a diagram of squares are compatible with the transition maps.** -/
theorem map_pullbackTransitionHom_milnorBoundary {i j : J} (f : i ⟶ j) (x : AlgebraicK1 (G.obj i)) :
    map (pullbackTransitionHom α₁ α₂ f)
        (milnorBoundary (α₁.app i).hom (α₂.app i).hom (h i) (Additive.ofMul x)) =
      milnorBoundary (α₁.app j).hom (α₂.app j).hom (h j)
        (Additive.ofMul (AlgebraicK1.map (G.map f).hom x)) :=
  map_pullbackMap_milnorBoundary ..

end Diagram

section Filtered

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F₁ F₂ G : J ⥤ RingCat.{max v u}}
  {α₁ : F₁ ⟶ G} {α₂ : F₂ ⟶ G}
  (h : ∀ j, Function.Surjective (α₁.app j) ∨ Function.Surjective (α₂.app j))
  {c₁ : Cocone F₁} {c₂ : Cocone F₂} {c : Cocone G} {φ₁ : c₁.pt ⟶ c.pt} {φ₂ : c₂.pt ⟶ c.pt}
  (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) (hc : IsColimit c)
  (w₁ : ∀ j, c₁.ι.app j ≫ φ₁ = α₁.app j ≫ c.ι.app j)
  (w₂ : ∀ j, c₂.ι.app j ≫ φ₂ = α₂.app j ≫ c.ι.app j)

/-- **The Milnor boundary of a filtered colimit of squares is compatible with the boundaries at the
stages.** -/
theorem map_pullbackLegHom_milnorBoundary (j : J) (x : AlgebraicK1 (G.obj j)) :
    map (pullbackLegHom w₁ w₂ j)
        (milnorBoundary (α₁.app j).hom (α₂.app j).hom (h j) (Additive.ofMul x)) =
      milnorBoundary φ₁.hom φ₂.hom (surjective_or_surjective_of_isColimit hc w₁ w₂ h)
        (Additive.ofMul (AlgebraicK1.map (c.ι.app j).hom x)) :=
  map_pullbackMap_milnorBoundary ..

include hc in
/-- Every element of `K₁` of a filtered colimit of rings comes from a stage. -/
private theorem exists_algebraicK1Map_eq (x : AlgebraicK1 c.pt) :
    ∃ (j : J) (y : AlgebraicK1 (G.obj j)), AlgebraicK1.map (c.ι.app j).hom y = x := by
  have : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨n, a, rfl⟩ := AlgebraicK1.exists_mk x
  have hc' := isColimitOfPreserves (forget₂ RingCat.{max v u} SemiRingCat) hc
  obtain ⟨j, b, hb⟩ := hc'.exists_generalLinearGroup_lift a
  exact ⟨j, .mk (G.obj j) n b, (AlgebraicK1.map_mk (c.ι.app j).hom n b).trans
    congr(AlgebraicK1.mk c.pt n $hb)⟩

/-- **The Milnor boundary of a filtered colimit of squares is determined by the stages**: a
homomorphism `K₁(Q) → K₀(A₁ ×_Q A₂)` is the boundary iff it is compatible with the boundaries at all
stages. -/
theorem eq_milnorBoundary_iff
    {d : Additive (AlgebraicK1 c.pt) →+ KZero (φ₁.hom.pullback φ₂.hom)} :
    d = milnorBoundary φ₁.hom φ₂.hom (surjective_or_surjective_of_isColimit hc w₁ w₂ h) ↔
      ∀ (j : J) (x : AlgebraicK1 (G.obj j)),
        d (Additive.ofMul (AlgebraicK1.map (c.ι.app j).hom x)) =
          map (pullbackLegHom w₁ w₂ j)
            (milnorBoundary (α₁.app j).hom (α₂.app j).hom (h j) (Additive.ofMul x)) := by
  refine ⟨?_, fun hd ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  · rintro rfl j x
    exact (map_pullbackLegHom_milnorBoundary h hc w₁ w₂ j x).symm
  · obtain ⟨j, y, hy⟩ := exists_algebraicK1Map_eq hc x.toMul
    rw [← ofMul_toMul x, ← hy, hd]
    exact map_pullbackLegHom_milnorBoundary h hc w₁ w₂ j y

/-- Every Milnor boundary over a filtered colimit of squares is the image of a Milnor boundary at a
stage. -/
theorem exists_milnorBoundary_eq_map (x : AlgebraicK1 c.pt) :
    ∃ (j : J) (y : AlgebraicK1 (G.obj j)), AlgebraicK1.map (c.ι.app j).hom y = x ∧
      milnorBoundary φ₁.hom φ₂.hom (surjective_or_surjective_of_isColimit hc w₁ w₂ h)
          (Additive.ofMul x) =
        map (pullbackLegHom w₁ w₂ j)
          (milnorBoundary (α₁.app j).hom (α₂.app j).hom (h j) (Additive.ofMul y)) := by
  obtain ⟨j, y, rfl⟩ := exists_algebraicK1Map_eq hc x
  exact ⟨j, y, rfl, (map_pullbackLegHom_milnorBoundary h hc w₁ w₂ j y).symm⟩

include hc₁ hc₂ in
/-- **An equation `y = δ(x)` descends to a stage.** If `x : K₁(G i)` and `y : K₀(F₁ i ×_{G i} F₂ i)`
satisfy `y = δ(x)` over the filtered colimit of the squares, then they do so at a later stage. For
`y = 0` this says that an element of `K₁(G i)` killed by the boundary over the colimit is killed by
the boundary at a later stage. -/
theorem exists_map_eq_milnorBoundary {i : J} {x : AlgebraicK1 (G.obj i)}
    {y : KZero ((α₁.app i).hom.pullback (α₂.app i).hom)}
    (hxy : map (pullbackLegHom w₁ w₂ i) y =
      milnorBoundary φ₁.hom φ₂.hom (surjective_or_surjective_of_isColimit hc w₁ w₂ h)
        (Additive.ofMul (AlgebraicK1.map (c.ι.app i).hom x))) :
    ∃ (j : J) (f : i ⟶ j),
      map (pullbackTransitionHom α₁ α₂ f) y =
        milnorBoundary (α₁.app j).hom (α₂.app j).hom (h j)
          (Additive.ofMul (AlgebraicK1.map (G.map f).hom x)) := by
  have hx := map_pullbackLegHom_milnorBoundary h hc w₁ w₂ i x
  have hD := isColimitPullbackCocone.{v, u} hc₁ hc₂ hc w₁ w₂
  -- Without the explicit universes, unification of `max v u` makes this step very slow.
  obtain ⟨j, f, hf⟩ : ∃ (j : J) (f : i ⟶ j), map (pullbackTransitionHom α₁ α₂ f) y =
      map (pullbackTransitionHom α₁ α₂ f)
        (milnorBoundary (α₁.app i).hom (α₂.app i).hom (h i) (Additive.ofMul x)) :=
    IsColimit.exists_kZero_map_eq.{v, u} (F := pullbackFunctor α₁ α₂) (i := i) hD
      (hxy.trans hx.symm)
  exact ⟨j, f, hf.trans (map_pullbackTransitionHom_milnorBoundary h f x)⟩

end Filtered

end TauCeti.KZero
