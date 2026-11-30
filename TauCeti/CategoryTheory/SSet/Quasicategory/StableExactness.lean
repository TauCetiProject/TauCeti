/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Stable exactness: square preservation

`SSet.PreservesFiniteLimits` and `SSet.PreservesFiniteColimits` imply preservation
of pullback and pushout squares, respectively. Using the square comparison in
`SSet.IsStable`, `SSet.preservesPullbackSquares_iff_preservesPushoutSquares` shows
that the two square-preservation properties agree for maps between stable
quasicategories. This is a prerequisite for finite exactness, not an equivalence
between the two finite preservation classes: square preservation alone does not
assert preservation of a zero vertex.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace SSet

variable {X Y : SSet.{u}}

/-- A simplicial map `F` preserves finite limits if it sends limit cones indexed by
`SSet.Finite` shapes to limit cones. -/
class PreservesFiniteLimits (F : X ⟶ Y) : Prop where
  /-- Postcomposition by `F` preserves each limit cone with finite base. -/
  isLimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ X⦄ ⦃q : K ⟶ Y⦄
    (h : 𝟙 K ≫ p ≫ F = q) ⦃c : (slice p) _⦋0⦌⦄ (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) F h).app _ c)

/-- A simplicial map `F` preserves finite colimits if it sends colimit cocones indexed by
`SSet.Finite` shapes to colimit cocones. -/
class PreservesFiniteColimits (F : X ⟶ Y) : Prop where
  /-- Postcomposition by `F` preserves each colimit cocone with finite base. -/
  isColimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ X⦄ ⦃q : K ⟶ Y⦄
    (h : 𝟙 K ≫ p ≫ F = q) ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c)

/-- A map `F` preserving finite limits sends pullback squares to pullback squares. -/
lemma PreservesFiniteLimits.isPullbackSquare_comp (F : X ⟶ Y) [PreservesFiniteLimits F]
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) := by
  have h : 𝟙 _ ≫ square.cospan σ ≫ F = square.cospan (σ ≫ F) := by
    simp only [Category.id_comp, square.cospan_def, Category.assoc]
  have hc : (slice.objEquiv ((slice.map (𝟙 _) F h).app _ (square.cone σ))).val =
      (slice.objEquiv (square.cone (σ ≫ F))).val := by
    rw [slice.objEquiv_map_app_coe, square.objEquiv_cone σ, square.objEquiv_cone (σ ≫ F)]
    simp only [join.map_id, Category.id_comp, Category.assoc]
  rw [isPullbackSquare_iff, ← slice.objEquiv.injective (Subtype.ext hc)]
  exact PreservesFiniteLimits.isLimit_map h ((isPullbackSquare_iff σ).mp hσ)

/-- A map `F` preserving finite colimits sends pushout squares to pushout squares. -/
lemma PreservesFiniteColimits.isPushoutSquare_comp (F : X ⟶ Y) [PreservesFiniteColimits F]
    {σ : Δ[1] ⊗ Δ[1] ⟶ X} (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) := by
  have h : 𝟙 _ ≫ square.span σ ≫ F = square.span (σ ≫ F) := by
    simp only [Category.id_comp, square.span_def, Category.assoc]
  have hc : (coslice.objEquiv ((coslice.map (𝟙 _) F h).app _ (square.cocone σ))).val =
      (coslice.objEquiv (square.cocone (σ ≫ F))).val := by
    rw [coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, coslice.homEquiv_comp_map_coe,
      ← coslice.objEquiv_apply]
    rw [square.objEquiv_cocone σ, square.objEquiv_cocone (σ ≫ F)]
    simp only [join.map_id, Category.id_comp, Category.assoc]
  rw [isPushoutSquare_iff, ← coslice.objEquiv.injective (Subtype.ext hc)]
  exact PreservesFiniteColimits.isColimit_map h ((isPushoutSquare_iff σ).mp hσ)

/-- A map `F` between stable quasicategories preserves pullback squares if and only if
it preserves pushout squares, by the square comparison in `SSet.IsStable` in both
the source and target. This statement concerns squares only. -/
theorem preservesPullbackSquares_iff_preservesPushoutSquares (F : X ⟶ Y)
    [X.Quasicategory] [Y.Quasicategory] [X.IsStable] [Y.IsStable] :
    (∀ ⦃σ : Δ[1] ⊗ Δ[1] ⟶ X⦄, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) ↔
      (∀ ⦃σ : Δ[1] ⊗ Δ[1] ⟶ X⦄, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  constructor
  · intro h σ hσ
    exact (IsStable.isPullbackSquare_iff_isPushoutSquare (σ ≫ F)).mp
      (h ((IsStable.isPullbackSquare_iff_isPushoutSquare σ).mpr hσ))
  · intro h σ hσ
    exact (IsStable.isPullbackSquare_iff_isPushoutSquare (σ ≫ F)).mpr
      (h ((IsStable.isPullbackSquare_iff_isPushoutSquare σ).mp hσ))

end SSet
