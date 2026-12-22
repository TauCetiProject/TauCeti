/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FiniteSupport

/-!
# Orthogonal decompositions of preadditive categories

Let `C` be a preadditive category and let `F t : A t ⥤ C` be a family of functors, for `t` in a
type `T` that may be infinite. The family is an **orthogonal decomposition** of `C`
(`TauCeti.IsOrthogonalDecomposition`) if every `F t` is fully faithful, there are no nonzero
morphisms from objects in the image of `F s` to objects in the image of `F t` for `s ≠ t`, and every
object of `C` is the direct sum of objects `F t (Y t)`, one for each `t`, of which only finitely
many are nonzero.

If `C` has finite biproducts, then `C` is equivalent to the category of families of objects
`X t : A t` for which only finitely many `F t (X t)` are nonzero
(`TauCeti.IsOrthogonalDecomposition.equivalence`). Two cases are of interest.

* The `F t` are the inclusions of full subcategories. Then `C` is the direct sum of these
  subcategories, as for the blocks of a category of modules.
* All `A t` are one category `A`. Then `C` is the category of finitely supported `T`-graded objects
  of `A`.

The biproducts over the possibly infinite type `T` come from two general results in
`TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FiniteSupport`: a bicone is a biproduct if a finite
sum of the `π t ≫ ι t` is the identity, and if `C` has finite biproducts, then a family with only
finitely many nonzero members has a biproduct.

## Main definitions

* `TauCeti.IsOrthogonalDecomposition`: orthogonal decompositions.
* `TauCeti.finiteSupport`: the families `X` for which only finitely many `F t (X t)` are
  nonzero.
* `TauCeti.finiteSupportSum`: the functor `X ↦ ⨁ F t (X t)` on these families.
* `TauCeti.IsOrthogonalDecomposition.equivalence`: the equivalence of categories.
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] {T : Type w} {A : T → Type u₂}
  [∀ t, Category.{v₂} (A t)] (F : ∀ t, A t ⥤ C)

/-- The families of objects `X t` for which only finitely many `F t (X t)` are nonzero. -/
def finiteSupport : ObjectProperty (∀ t, A t) := fun X ↦ {t | ¬ IsZero ((F t).obj (X t))}.Finite

theorem finiteSupport_iff {X : ∀ t, A t} :
    finiteSupport F X ↔ {t | ¬ IsZero ((F t).obj (X t))}.Finite := Iff.rfl

section FiniteSupportSum

variable [HasZeroMorphisms C] [HasFiniteBiproducts C]

instance hasBiproduct_of_finiteSupport (X : (finiteSupport F).FullSubcategory) :
    HasBiproduct fun t ↦ (F t).obj (X.obj t) :=
  hasBiproduct_of_finite_setOf_not_isZero ((finiteSupport_iff F).mp X.property)

/-- The functor `X ↦ ⨁ F t (X t)` on the families with only finitely many nonzero `F t (X t)`. -/
-- The body is exposed because the type of `finiteSupportSum_map` depends on the value on objects.
@[expose, simps]
noncomputable def finiteSupportSum : (finiteSupport F).FullSubcategory ⥤ C where
  obj X := ⨁ fun t ↦ (F t).obj (X.obj t)
  map f := biproduct.map fun t ↦ (F t).map (f.hom t)

end FiniteSupportSum

variable [Preadditive C]

/-- An **orthogonal decomposition** of a preadditive category `C`: a family of fully faithful
functors `F t : A t ⥤ C` such that there are no nonzero morphisms from the image of `F s` to the
image of `F t` for `s ≠ t`, and such that every object `X` of `C` is the direct sum of objects
`F t (Y t)`, one for each `t`, of which only finitely many are nonzero. The direct sum is given by
maps `F t (Y t) ⟶ X ⟶ F t (Y t)`. -/
structure IsOrthogonalDecomposition : Prop where
  full (t : T) : (F t).Full
  faithful (t : T) : (F t).Faithful
  hom_eq_zero {s t : T} (hst : s ≠ t) {X : A s} {Y : A t} (f : (F s).obj X ⟶ (F t).obj Y) : f = 0
  exists_sum_eq_id (X : C) : ∃ (Y : ∀ t, A t) (i : ∀ t, (F t).obj (Y t) ⟶ X)
    (p : ∀ t, X ⟶ (F t).obj (Y t)) (S : Finset T),
      (∀ t, i t ≫ p t = 𝟙 _) ∧ ∑ t ∈ S, p t ≫ i t = 𝟙 X

namespace IsOrthogonalDecomposition

variable {F} (h : IsOrthogonalDecomposition F)
include h

/-- A morphism between sums is determined by its diagonal components. -/
private theorem eq_map {X Y : ∀ t, A t} [HasBiproduct fun t ↦ (F t).obj (X t)]
    [HasBiproduct fun t ↦ (F t).obj (Y t)]
    (g : (⨁ fun t ↦ (F t).obj (X t)) ⟶ ⨁ fun t ↦ (F t).obj (Y t)) :
    g = biproduct.map fun t ↦ biproduct.ι (fun t ↦ (F t).obj (X t)) t ≫ g ≫
      biproduct.π (fun t ↦ (F t).obj (Y t)) t := by
  classical
  refine biproduct.hom_ext _ _ fun t ↦ biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [biproduct.map_π]
  by_cases hst : s = t
  · subst hst
    rw [biproduct.ι_π_self_assoc]
  · rw [biproduct.ι_π_ne_assoc _ hst, zero_comp]
    exact h.hom_eq_zero hst _

variable [HasFiniteBiproducts C]

theorem faithful_finiteSupportSum : (finiteSupportSum F).Faithful where
  map_injective {X Y f g} hfg := by
    refine ObjectProperty.hom_ext _ (funext fun t ↦ ?_)
    have := h.faithful t
    refine (F t).map_injective ?_
    simp only [finiteSupportSum_map] at hfg
    have := congrArg (fun u ↦ biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ u ≫
      biproduct.π (fun t ↦ (F t).obj (Y.obj t)) t) hfg
    simpa using this

theorem full_finiteSupportSum : (finiteSupportSum F).Full where
  map_surjective {X Y} g := by
    have := h.full
    refine ⟨ObjectProperty.homMk fun t ↦ (F t).preimage
      (biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ g ≫
        biproduct.π (fun t ↦ (F t).obj (Y.obj t)) t), ?_⟩
    simp only [finiteSupportSum_map, ObjectProperty.homMk_hom, Functor.map_preimage]
    exact (h.eq_map g).symm

theorem essSurj_finiteSupportSum : (finiteSupportSum F).EssSurj where
  mem_essImage X := by
    classical
    obtain ⟨Y, i, p, S, hip, hS⟩ := h.exists_sum_eq_id X
    let b : Bicone fun t ↦ (F t).obj (Y t) :=
      { pt := X
        π := p
        ι := i
        ι_π := fun s t ↦ by
          by_cases hst : s = t
          · subst hst
            simpa using hip s
          · simpa [hst] using h.hom_eq_zero hst (i s ≫ p t) }
    have hY : finiteSupport F Y := by
      rw [finiteSupport_iff]
      refine S.finite_toSet.subset fun t ht ↦ ?_
      by_contra htS
      refine ht ((IsZero.iff_id_eq_zero _).mpr ?_)
      rw [← hip t, ← Category.comp_id (i t), ← hS, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [← Category.assoc, h.hom_eq_zero (ne_of_mem_of_not_mem hs htS).symm (i t ≫ p s), zero_comp,
        zero_comp]
    have := hasBiproduct_of_finiteSupport F ⟨Y, hY⟩
    exact ⟨⟨Y, hY⟩, ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotalFinset b S hS) |>.symm⟩⟩

/-- **A preadditive category with finite biproducts and an orthogonal decomposition is equivalent
to the category of finitely supported families**, by `X ↦ ⨁ F t (X t)`. -/
noncomputable def equivalence : (finiteSupport F).FullSubcategory ≌ C :=
  have := h.faithful_finiteSupportSum
  have := h.full_finiteSupportSum
  have := h.essSurj_finiteSupportSum
  have : (finiteSupportSum F).IsEquivalence := {}
  (finiteSupportSum F).asEquivalence

@[simp]
theorem equivalence_functor : h.equivalence.functor = finiteSupportSum F := (rfl)

end IsOrthogonalDecomposition

end TauCeti
