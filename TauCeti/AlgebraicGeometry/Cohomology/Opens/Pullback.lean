/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Opens.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Pullback

/-!
# Pullback of the connecting map over an open subset

Pullback of cohomology along any morphism `g : Y ⟶ X` commutes with the connecting maps, for every
morphism from the pullback of a short exact sequence to a short exact sequence on `Y`
(`AlgebraicGeometry.Scheme.Hom.cohomologyOnMap_cohomologyOnPullback_cohomologyOnδ`). The pullback of
the sequence need not be exact.

In the cohomology of the open subscheme `U`, the connecting map over `U` is the connecting map over
its top open (`AlgebraicGeometry.Scheme.Opens.cohomologyOnPullbackι_cohomologyOnδ`).

These results adapt two theorems of the Tau Ceti contributors from the whole scheme to open
subsets, `Scheme.Hom.cohomologyMap_cohomologyPullback_cohomologyδ` and
`Scheme.Hom.cohomologyPullback_cohomologyδ`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- Pullback on the cohomology of an open, followed by a morphism `α` from the pullback of a short
exact sequence `S` on `X` to a short exact sequence `S'` on `Y`, commutes with the connecting maps.
The pullback of `S` itself need not be short exact, so this applies to every morphism `g`. -/
theorem cohomologyOnMap_cohomologyOnPullback_cohomologyOnδ {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {S' : ShortComplex Y.Modules} (hS' : S'.ShortExact)
    (α : S.map (Scheme.Modules.pullback g) ⟶ S') {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁) (U : X.Opens)
    (x : cohomologyOn S.X₃ n₀ U) :
    cohomologyOnMap α.τ₁ n₁ (g ⁻¹ᵁ U)
        (g.cohomologyOnPullback S.X₁ n₁ U (hS.cohomologyOnδ n₀ n₁ h U x)) =
      hS'.cohomologyOnδ n₀ n₁ h (g ⁻¹ᵁ U)
        (cohomologyOnMap α.τ₃ n₀ (g ⁻¹ᵁ U) (g.cohomologyOnPullback S.X₃ n₀ U x)) := by
  have key := (shortExact_map_toSheaf hS).map_pullback_cohomologyPresheafδ
    ((Opens.map g.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).freeYonedaSheafToSheafPullback _ _) (shortExact_map_toSheaf hS')
    (S.mapNatTrans (toSheafPullbackComparison g) ≫ (toSheaf Y).mapShortComplex.map α)
    n₀ n₁ h (𝟙 (g ⁻¹ᵁ U)) x
  simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₃, ShortComplex.mapNatTrans_τ₁,
    ShortComplex.mapNatTrans_τ₃, Functor.mapShortComplex_map_τ₁,
    Functor.mapShortComplex_map_τ₃, Functor.map_comp, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at key
  rw [cohomologyOnPullback_apply, cohomologyOnPullback_apply, hS.cohomologyOnδ_def,
    hS'.cohomologyOnδ_def]
  -- `cohomologyOnMap` evaluates the map of cohomology presheaves of the underlying sheaves.
  exact key

/-- Pullback on the cohomology of an open commutes with the connecting maps of a short exact
sequence whose pullback is short exact. -/
theorem cohomologyOnPullback_cohomologyOnδ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hS' : (S.map (Scheme.Modules.pullback g)).ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (U : X.Opens) (x : cohomologyOn S.X₃ n₀ U) :
    g.cohomologyOnPullback S.X₁ n₁ U (hS.cohomologyOnδ n₀ n₁ h U x) =
      hS'.cohomologyOnδ n₀ n₁ h (g ⁻¹ᵁ U) (g.cohomologyOnPullback S.X₃ n₀ U x) := by
  simpa using g.cohomologyOnMap_cohomologyOnPullback_cohomologyOnδ hS hS' (𝟙 _) h U x

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Opens

open Scheme.Modules

/-- The connecting map over an open `W`, read in the cohomology of the open subscheme `W`. -/
lemma cohomologyOnPullbackι_cohomologyOnδ {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (W : X.Opens) (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : cohomologyOn S.X₃ n₀ W) :
    W.cohomologyOnPullbackι S.X₁ n₁ (hS.cohomologyOnδ n₀ n₁ h W x) =
      (hS.map_of_exact (Scheme.Modules.pullback W.ι)).cohomologyOnδ n₀ n₁ h ⊤
        (W.cohomologyOnPullbackι S.X₃ n₀ x) := by
  let hS' := hS.map_of_exact (Scheme.Modules.pullback W.ι)
  have key : W.ι.cohomologyOnPullback S.X₁ n₁ W (hS.cohomologyOnδ n₀ n₁ h W x) =
      hS'.cohomologyOnδ n₀ n₁ h (W.ι ⁻¹ᵁ W) (W.ι.cohomologyOnPullback S.X₃ n₀ W x) :=
    W.ι.cohomologyOnPullback_cohomologyOnδ hS hS' h W x
  rw [Scheme.Opens.cohomologyOnPullbackι_apply, Scheme.Opens.cohomologyOnPullbackι_apply, key]
  exact hS'.cohomologyOnRes_cohomologyOnδ n₀ n₁ h W.ι_preimage_self.ge _

end AlgebraicGeometry.Scheme.Opens
