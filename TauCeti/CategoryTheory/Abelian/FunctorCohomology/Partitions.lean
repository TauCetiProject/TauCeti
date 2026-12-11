/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import Mathlib.Algebra.Category.ModuleCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Stability of partitions under product-preserving functors and isomorphisms

Let `C` be a category equipped with a functor `ι : C ⥤ CommRingCat`. A coefficient functor
`F : C ⥤ AddCommGrpCat` has partitions (`CategoryTheory.HasPartitions ι F`) when objects of `C`
admit universal quotients by non-trivial idempotents and `F` turns every binary product
decomposition `ι A ≃ ι B₁ × ι B₂` into a binary product decomposition `F A ≃ F B₁ × F B₂`.

This file records the categorical stability properties of `HasPartitions`:

* `HasPartitions` is invariant under natural isomorphism (`CategoryTheory.HasPartitions.of_iso`,
  `CategoryTheory.HasPartitions.iff_of_iso`).
* If `Φ : C ⥤ D` composed with a binary-product-reflecting functor `G : D ⥤ AddCommGrpCat` has
  partitions, then `Φ` composed with any binary-product-preserving functor `U : D ⥤ AddCommGrpCat`
  has partitions (`CategoryTheory.HasPartitions.comp_of_reflects`).
* In particular, `HasPartitions` is preserved by post-composition with any binary-product-preserving
  functor on `AddCommGrpCat` (`CategoryTheory.HasPartitions.comp`), by universe lifting
  (`CategoryTheory.HasPartitions.ulift`), and by binary-product-preserving functors between
  categories of modules up to natural isomorphism
  (`CategoryTheory.HasPartitions.of_moduleCat_comp`,
  `CategoryTheory.HasPartitions.of_moduleCat_comp_iso`).

In `p`-adic comparison for functor cohomology, these stability lemmas pass `HasPartitions` from
tilts and Witt vectors through base change, `p`-adic completion, and natural isomorphisms to
period coefficient functors.

## Main results

* `CategoryTheory.HasPartitions.of_iso`, `CategoryTheory.HasPartitions.iff_of_iso`: invariance of
  `HasPartitions` under natural isomorphism.
* `CategoryTheory.HasPartitions.comp_of_reflects`: stability of `HasPartitions` when passing from a
  binary-product-reflecting functor `G : D ⥤ AddCommGrpCat` to a binary-product-preserving functor
  `U : D ⥤ AddCommGrpCat`.
* `CategoryTheory.HasPartitions.comp`, `CategoryTheory.HasPartitions.ulift`: stability of
  `HasPartitions` under binary-product-preserving functors on `AddCommGrpCat` and under
  `AddCommGrpCat.uliftFunctor`.
* `CategoryTheory.HasPartitions.of_moduleCat_comp`,
  `CategoryTheory.HasPartitions.of_moduleCat_comp_iso`: stability of `HasPartitions` for
  module-valued coefficient functors under binary-product-preserving functors and natural
  isomorphisms.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/PadicComparison/Primitive/TiltProducts.lean` (`Function.Bijective.map_prod`,
  `New.Variety.hasPartitions_periodAlg`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits

universe u v u₁ v₁ u₂ v₂ w w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{u₁}}

/-- `HasPartitions` is preserved by natural isomorphisms of coefficient functors. -/
theorem HasPartitions.of_iso {F G : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F)
    (e : F ≅ G) : HasPartitions ι G where
  exists_quotient := hF.exists_quotient
  bijective_prod {A B₁ B₂} π₁ π₂ hπ := by
    have h₁ : Function.Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x) :=
      hF.bijective_prod π₁ π₂ hπ
    have h_nat {B : C} (π : A ⟶ B) (x : G.obj A) :
        e.hom.app B (F.map π (e.inv.app A x)) = G.map π x := by
      simp
    have h_eq : (fun x : G.obj A ↦ (G.map π₁ x, G.map π₂ x)) =
        Prod.map (e.hom.app B₁) (e.hom.app B₂) ∘ (fun x ↦ (F.map π₁ x, F.map π₂ x)) ∘
          (e.inv.app A) :=
      funext fun x ↦ Prod.ext (h_nat π₁ x).symm (h_nat π₂ x).symm
    rw [h_eq]
    exact (((e.app B₁).addCommGroupIsoToAddEquiv.bijective.prodMap
      (e.app B₂).addCommGroupIsoToAddEquiv.bijective).comp h₁).comp
      (e.app A).addCommGroupIsoToAddEquiv.symm.bijective

/-- Naturally isomorphic coefficient functors have partitions simultaneously. -/
theorem HasPartitions.iff_of_iso {F G : C ⥤ AddCommGrpCat.{w}} (e : F ≅ G) :
    HasPartitions ι F ↔ HasPartitions ι G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- If `Φ : C ⥤ D` composed with a binary-product-reflecting functor `G : D ⥤ AddCommGrpCat` has
partitions, then `Φ` composed with any binary-product-preserving functor `U : D ⥤ AddCommGrpCat`
also has partitions. -/
theorem HasPartitions.comp_of_reflects {D : Type u₂} [Category.{v₂} D] {Φ : C ⥤ D}
    {G : D ⥤ AddCommGrpCat.{w}} [ReflectsLimitsOfShape (Discrete WalkingPair) G]
    (hΦ : HasPartitions ι (Φ ⋙ G))
    (U : D ⥤ AddCommGrpCat.{w'}) [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (Φ ⋙ U) where
  exists_quotient := hΦ.exists_quotient
  bijective_prod π₁ π₂ hπ := by
    have hG : Function.Bijective fun x : (G ⋙ forget AddCommGrpCat.{w}).obj (Φ.obj _) ↦
        ((G ⋙ forget AddCommGrpCat.{w}).map (Φ.map π₁) x,
          (G ⋙ forget AddCommGrpCat.{w}).map (Φ.map π₂) x) := by
      simpa only [Functor.comp_obj, forget_obj, Functor.comp_map,
        ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply] using
        hΦ.bijective_prod π₁ π₂ hπ
    simpa only [Functor.comp_obj, forget_obj, Functor.comp_map,
      ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply] using
      (U ⋙ forget AddCommGrpCat.{w'}).bijective_pi_prod_map_of_bijective
        (F := G ⋙ forget AddCommGrpCat.{w}) hG

/-- Post-composing a coefficient functor with partitions by a binary-product-preserving functor
`AddCommGrpCat ⥤ AddCommGrpCat` yields a coefficient functor with partitions. -/
theorem HasPartitions.comp {F : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F)
    (U : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w'})
    [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (F ⋙ U) :=
  (hF.of_iso (Functor.rightUnitor F).symm).comp_of_reflects U

/-- Universe lifting preserves `HasPartitions`. -/
theorem HasPartitions.ulift {F : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F) :
    HasPartitions ι (F ⋙ AddCommGrpCat.uliftFunctor.{w', w}) :=
  hF.comp AddCommGrpCat.uliftFunctor.{w', w}

/-- Post-composing a module-valued coefficient functor with partitions by a functor
`ModuleCat S ⥤ ModuleCat T` that preserves binary products preserves `HasPartitions`. -/
theorem HasPartitions.of_moduleCat_comp {S : Type u₂} [Ring S] {T : Type v₂} [Ring T]
    {Φ : C ⥤ ModuleCat.{v₁} S}
    (hΦ : HasPartitions ι (Φ ⋙ forget₂ (ModuleCat.{v₁} S) AddCommGrpCat.{v₁}))
    (U : ModuleCat.{v₁} S ⥤ ModuleCat.{w} T)
    [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (Φ ⋙ U ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w}) :=
  hΦ.comp_of_reflects (U ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w})

/-- If `Φ` has partitions, `U : ModuleCat S ⥤ ModuleCat T` preserves binary products, and
`Φ ⋙ U ≅ Ψ`, then `Ψ` has partitions as an abelian-group-valued coefficient functor. -/
theorem HasPartitions.of_moduleCat_comp_iso {S : Type u₂} [Ring S] {T : Type v₂} [Ring T]
    {Φ : C ⥤ ModuleCat.{v₁} S} {Ψ : C ⥤ ModuleCat.{w} T}
    (hΦ : HasPartitions ι (Φ ⋙ forget₂ (ModuleCat.{v₁} S) AddCommGrpCat.{v₁}))
    (U : ModuleCat.{v₁} S ⥤ ModuleCat.{w} T)
    [PreservesLimitsOfShape (Discrete WalkingPair) U]
    (e : Φ ⋙ U ≅ Ψ) :
    HasPartitions ι (Ψ ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w}) :=
  (hΦ.of_moduleCat_comp U).of_iso ((Functor.associator Φ U _).symm ≪≫ Functor.isoWhiskerRight e _)

end CategoryTheory
