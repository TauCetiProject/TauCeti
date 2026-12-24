/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Finite products in an over category

Let `P` be a morphism property of a category `C` with pullbacks that is stable under base change,
holds for isomorphisms, and is stable under composition with a morphism into a fixed object `S`.
Then for a finite family `Z` of objects of `Over S` whose structure morphisms are in `P`, the
structure morphism of the product `∏ᶜ Z` is in `P`
(`CategoryTheory.MorphismProperty.over_pi_hom`). The product of `Z 0` with the product of the
remaining `Z i` is a pullback over `S` (`CategoryTheory.Over.prodLeftIsoPullback`), so the
structure morphism of the product is a base change followed by a structure morphism; the empty
product is `S` itself.

The composition hypothesis is stated only for morphisms into `S`, so that it covers properties
such as projectivity, which is stable under composition over a quasi-compact quasi-separated base.

## Attribution

`CategoryTheory.MorphismProperty.over_pi_hom` generalises
`New.Variety.HasProjEmbedding.of_isClosedImmersion_pi` in
`src/Lib/General/Geometry/SerreTheorem.lean` of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), the case of projective embeddings.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C} [HasFiniteProducts (Over S)]
  (P : MorphismProperty C) [P.IsStableUnderBaseChange]

/-- The case of a product indexed by `Fin n`, by induction on `n`. -/
theorem over_pi_hom_fin (hiso : isomorphisms C ≤ P)
    (hcomp : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ S), P f → P g → P (f ≫ g)) :
    ∀ (n : ℕ) (Z : Fin n → Over S), (∀ i, P (Z i).hom) → P (∏ᶜ Z).hom
  | 0, Z, _ => by
    -- The empty product is terminal, so its structure morphism is an isomorphism.
    let t : Over.mk (𝟙 S) ⟶ ∏ᶜ Z := Pi.lift fun i ↦ i.elim0
    have h1 : t.left ≫ (∏ᶜ Z).hom = 𝟙 S := by simp
    have h2 : (Over.homMk (∏ᶜ Z).hom : ∏ᶜ Z ⟶ Over.mk (𝟙 S)) ≫ t = 𝟙 _ :=
      Pi.hom_ext _ _ fun i ↦ i.elim0
    exact hiso _ ⟨t.left, congrArg CommaMorphism.left h2, h1⟩
  | n + 1, Z, h => by
    -- `∏ᶜ Z` is `Z 0 ⨯ ∏ᶜ (Z ∘ Fin.succ)`, whose structure morphism is the base change of that of
    -- `∏ᶜ (Z ∘ Fin.succ)` along `(Z 0).hom`, followed by `(Z 0).hom`.
    let e : ∏ᶜ Z ≅ Z 0 ⨯ ∏ᶜ fun i : Fin n ↦ Z i.succ :=
      (limit.isLimit _).conePointUniqueUpToIso
        (extendFanIsLimit Z (limit.isLimit _) (prodIsProd _ _))
    have key : (∏ᶜ Z).hom = (e.hom.left ≫ (Over.prodLeftIsoPullback _ _).hom) ≫
        pullback.fst _ _ ≫ (Z 0).hom := by
      rw [Category.assoc, Over.prodLeftIsoPullback_hom_fst_assoc, Over.w, Over.w]
    rw [key]
    exact hcomp _ _ (hiso _ inferInstance) (hcomp _ _ (P.pullback_fst _ _
      (over_pi_hom_fin hiso hcomp n _ fun i ↦ h _)) (h 0))

/-- **Finite products in `Over S`.** If `P` is stable under base change, holds for isomorphisms
and is stable under composition with morphisms into `S`, then the structure morphism of a finite
product in `Over S` of objects whose structure morphisms are in `P` is in `P`. -/
theorem over_pi_hom {J : Type*} [Finite J] (Z : J → Over S) (hiso : isomorphisms C ≤ P)
    (hcomp : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ S), P f → P g → P (f ≫ g))
    (h : ∀ j, P (Z j).hom) : P (∏ᶜ Z).hom := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let i : ∏ᶜ Z ≅ ∏ᶜ fun k : Fin n ↦ Z (e.symm k) := Pi.whiskerEquiv e fun j ↦ eqToIso (by simp)
  rw [← Over.w i.hom]
  exact hcomp _ _ (hiso _ inferInstance) (over_pi_hom_fin P hiso hcomp n _ fun k ↦ h _)

end CategoryTheory.MorphismProperty
