/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Singleton
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction

/-!
# Naturality of the adjunction transfer comparisons

A double functor preserving horizontal representation preserves the identity and
composition comparisons for singleton adjunction transfer. These are equalities of
isomorphisms of specified adjunctions after identification of their boundaries;
both conjugate components and the full units and counits are retained.

Only horizontal representations are needed. The construction therefore also applies
to implicit 2-categories with empty vertical generating quiver.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7.

Reuse Mathlib's bicategory `Bicategory.Adj` by Joël Riou and Tau Ceti's
pseudofunctor action `Pseudofunctor.mapAdj`.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

/-- Mapping singleton transfer commutes with a represented double functor on full
specified adjunction arrows, including their units and counits. -/
theorem map_singletonAdjunction {a b : Adj R₁.GeneratorBicategory} (A : a ⟶ b) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj.map
        (R₁.singletonPseudofunctor.mapAdj.map A) =
      R₂.singletonPseudofunctor.mapAdj.map
        (hF.generatorPseudofunctor.toPseudofunctor.mapAdj.map A) := by
  have hl : F.toStrictDoubleFunctor.mapHorizontalBicategory.map
      (R₁.singletonPseudofunctor.map A.l) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map A.l) :=
    HorizontalGlobular.ext (F.hMap_toPath A.l)
  have hr : F.toStrictDoubleFunctor.mapHorizontalBicategory.map
      (R₁.singletonPseudofunctor.map A.r) =
      R₂.singletonPseudofunctor.map (hF.generatorPseudofunctor.map A.r) :=
    HorizontalGlobular.ext (F.hMap_toPath A.r)
  have hadj := Pseudofunctor.mapAdjunction_mapAdjunction_heq_of_comp_eq
    hF.singletonPseudofunctor_naturality A.adj
  exact Adj.Hom.ext_of_adj_heq hl hr hadj

include hF in
/-- A represented double functor preserves the full specified-adjunction isomorphism
comparing singleton transfer of an identity with the identity path adjunction. -/
theorem map_singletonAdjunctionIdIso_heq (a : R₁.GeneratorBicategory) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj.map₂Iso
      (R₁.singletonAdjunctionIdIso a))
      (R₂.singletonAdjunctionIdIso (hF.generatorPseudofunctor.obj a)) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let G := hF.generatorPseudofunctor
  have hl : M.map (R₁.singletonPseudofunctor.map (𝟙 a)) =
      R₂.singletonPseudofunctor.map (𝟙 (G.obj a)) :=
    HorizontalGlobular.ext ((F.hMap_toPath (R₁.unit a.obj)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_unit a.obj)))
  have hsrc' := (hF.map_singletonAdjunction (𝟙 (Adj.mk a))).trans
    (congrArg R₂.singletonPseudofunctor.mapAdj.map
      (G.toStrictlyUnitaryPseudofunctor.mapAdj_map_id (Adj.mk a)))
  have hsrc : M.toPseudofunctor.mapAdj.map
      (Adj.Hom.mk (R₁.singletonAdjunctionEquiv.symm (Adjunction.id a))) =
      Adj.Hom.mk (R₂.singletonAdjunctionEquiv.symm (Adjunction.id (G.obj a))) := by
    -- `erw` unfolds the identity arrow's adjunction to `Adjunction.id` and the
    -- `Adj.Hom.mk` projections so `mapAdj_map_singleton` matches these presentations.
    erw [← R₁.mapAdj_map_singleton (𝟙 (Adj.mk a)),
      ← R₂.mapAdj_map_singleton (𝟙 (Adj.mk (G.obj a)))]
    exact hsrc'
  have htgt := M.toStrictlyUnitaryPseudofunctor.mapAdj_map_id
    (Adj.mk (R₁.singletonPseudofunctor.obj a))
  apply Adj.iso₂_hext hsrc htgt
  simp only [PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapAdj_map₂_τl,
    HorizontalRepresentation.singletonAdjunctionIdIso_hom_τl]
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hl (M.map_id _)).2
    (hF.map_unitIso_inv_heq a.obj)

include hF in
/-- A represented double functor preserves the full specified-adjunction isomorphism
comparing transfer of a composite with the composite of the transferred adjunctions. -/
theorem map_singletonAdjunctionCompIso_heq {a b c : R₁.GeneratorBicategory}
    {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    HEq (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapAdj.map₂Iso
      (R₁.singletonAdjunctionCompIso (R₁.singletonAdjunctionEquiv.symm adj₁)
        (R₁.singletonAdjunctionEquiv.symm adj₂)))
      (R₂.singletonAdjunctionCompIso
        (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj₁))
        (R₂.singletonAdjunctionEquiv.symm (hF.generatorPseudofunctor.mapAdjunction adj₂))) := by
  let M := F.toStrictDoubleFunctor.mapHorizontalBicategory
  let G := hF.generatorPseudofunctor
  have hl : M.map (R₁.singletonPseudofunctor.map (f₁ ≫ f₂)) =
      R₂.singletonPseudofunctor.map (G.map f₁ ≫ G.map f₂) :=
    HorizontalGlobular.ext ((F.hMap_toPath (R₁.mul f₁ f₂)).trans
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hF.map_mul f₁ f₂)))
  have hsrc := (hF.map_singletonAdjunction
      (Adj.Hom.mk adj₁ ≫ Adj.Hom.mk adj₂)).trans
    (congrArg R₂.singletonPseudofunctor.mapAdj.map
      (G.mapAdj_map_comp (Adj.Hom.mk adj₁) (Adj.Hom.mk adj₂)))
  have htgt := (M.mapAdj_map_comp
      (R₁.singletonPseudofunctor.mapAdj.map (Adj.Hom.mk adj₁))
      (R₁.singletonPseudofunctor.mapAdj.map (Adj.Hom.mk adj₂))).trans
    (congrArg₂ (· ≫ ·) (hF.map_singletonAdjunction (Adj.Hom.mk adj₁))
      (hF.map_singletonAdjunction (Adj.Hom.mk adj₂)))
  have hl' : M.map (R₁.singletonPseudofunctor.map f₁ ≫ R₁.singletonPseudofunctor.map f₂) =
      R₂.singletonPseudofunctor.map (G.map f₁) ≫ R₂.singletonPseudofunctor.map (G.map f₂) :=
    (M.map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (HorizontalGlobular.ext (F.hMap_toPath f₁)) (HorizontalGlobular.ext (F.hMap_toPath f₂)))
  refine Adj.iso₂_hext (by
    simp only [Equiv.apply_symm_apply]
    -- `erw` unfolds the composite arrow's adjunction to `Adjunction.comp` and
    -- `mapAdj.map A` to `Adj.Hom.mk (mapAdjunction A.adj)` on the target side.
    -- This matches `mapAdj_map_singleton` to the comparison's source presentation.
    erw [← R₁.mapAdj_map_singleton (Adj.Hom.mk adj₁ ≫ Adj.Hom.mk adj₂),
      ← R₂.mapAdj_map_singleton
        (G.toPseudofunctor.mapAdj.map (Adj.Hom.mk adj₁) ≫
          G.toPseudofunctor.mapAdj.map (Adj.Hom.mk adj₂))]
    exact hsrc) (by
    -- Each mapped arrow is definitionally `Adj.Hom.mk (mapAdjunction adjᵢ)`.
    -- `erw` unfolds `mapAdj.map` and the `Adj.Hom.mk` projections to match the
    -- four inverse-transfer factors with `mapAdj_map_singleton`.
    erw [← R₁.mapAdj_map_singleton (Adj.Hom.mk adj₁),
      ← R₁.mapAdj_map_singleton (Adj.Hom.mk adj₂),
      ← R₂.mapAdj_map_singleton (G.toPseudofunctor.mapAdj.map (Adj.Hom.mk adj₁)),
      ← R₂.mapAdj_map_singleton (G.toPseudofunctor.mapAdj.map (Adj.Hom.mk adj₂))]
    exact htgt) ?_
  simp only [PrelaxFunctor.map₂Iso_hom, Pseudofunctor.mapAdj_map₂_τl,
    HorizontalRepresentation.singletonAdjunctionCompIso_hom_τl]
  exact (F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_heq_iff hl hl').2
    (hF.map_mulIso_inv_heq f₁ f₂)

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation
