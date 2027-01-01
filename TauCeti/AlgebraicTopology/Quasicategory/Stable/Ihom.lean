/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero

/-!
# Stability of functor quasicategories

For a stable quasicategory `C` and any simplicial set `K`, the functor quasicategory
`Fun(K, C)` is stable (`SSet.isStable_ihom`). Taking `K = C` gives stability of the
quasicategory of endofunctors.

For a quasicategory `C`, a square in `Fun(K, C)` is a pullback square exactly when all
its evaluations at vertices of `K` are pullbacks, provided the evaluated cospans have
limits (`SSet.isPullbackSquare_iff_forall_evalAt`). Dually, if the evaluated spans have
colimits, pushouts are detected at the vertices (`SSet.isPushoutSquare_iff_forall_evalAt`).

## References

* J. Lurie, *Higher Algebra*, Propositions 1.1.3.1 and 1.1.3.4.
* Compare `isStableCategory_ihom` in formal-math-library/quantum-topology,
  `library/Canon/Lemmas/InfinityCat/Stable/FunctorStable.lean` (4934c65b).
  Copyright 2026 Anthropic PBC, Apache 2.0.
* See also `SSet.isStable_piObj` for the product case.
-/

public section

open CategoryTheory MonoidalClosed MonoidalCategory Simplicial

namespace SSet

universe u

/-- Let `C` be a quasicategory and `K` a simplicial set. If the cospan of `σ` has a limit
at every vertex of `K`, then `σ` is a pullback square in `Fun(K, C)` exactly when each
evaluation is a pullback square in `C`. -/
theorem isPullbackSquare_iff_forall_evalAt {C K : SSet.{u}} [C.Quasicategory]
    (σ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C)
    (h : ∀ s : K _⦋0⦌, ∃ c, slice.IsLimit (square.cospan σ ≫ evalAt s C) c) :
    IsPullbackSquare σ ↔ ∀ s, IsPullbackSquare (σ ≫ evalAt s C) := by
  rw [isPullbackSquare_iff, slice.isLimit_iff_forall_evalAt h]
  exact forall_congr' fun s ↦ (isPullbackSquare_comp_iff_isLimit σ (evalAt s C)).symm

/-- Let `C` be a quasicategory and `K` a simplicial set. If the span of `σ` has a colimit
at every vertex of `K`, then `σ` is a pushout square in `Fun(K, C)` exactly when each
evaluation is a pushout square in `C`. -/
theorem isPushoutSquare_iff_forall_evalAt {C K : SSet.{u}} [C.Quasicategory]
    (σ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C)
    (h : ∀ s : K _⦋0⦌, ∃ c, coslice.IsColimit (square.span σ ≫ evalAt s C) c) :
    IsPushoutSquare σ ↔ ∀ s, IsPushoutSquare (σ ≫ evalAt s C) := by
  rw [isPushoutSquare_iff, coslice.isColimit_iff_forall_evalAt h]
  exact forall_congr' fun s ↦ (isPushoutSquare_comp_iff_isColimit σ (evalAt s C)).symm

/-- If `C` is a stable quasicategory and `K` is a simplicial set, then the functor
quasicategory `Fun(K, C)` is stable. -/
instance isStable_ihom {C K : SSet.{u}} [C.Quasicategory] [C.IsStable] :
    ((ihom K).obj C).IsStable where
  hasZeroVertex := IsStable.hasZeroVertex.ihom K
  exists_isLimit p :=
    slice.exists_isLimit_of_forall_evalAt fun s ↦ IsStable.exists_isLimit (p ≫ evalAt s C)
  exists_isColimit p :=
    coslice.exists_isColimit_of_forall_evalAt fun s ↦ IsStable.exists_isColimit (p ≫ evalAt s C)
  isPullbackSquare_iff_isPushoutSquare σ := by
    rw [isPullbackSquare_iff_forall_evalAt σ fun s ↦
      IsStable.exists_isLimit (square.cospan σ ≫ evalAt s C),
      isPushoutSquare_iff_forall_evalAt σ fun s ↦
      IsStable.exists_isColimit (square.span σ ≫ evalAt s C)]
    exact forall_congr' fun s ↦ IsStable.isPullbackSquare_iff_isPushoutSquare _

end SSet
