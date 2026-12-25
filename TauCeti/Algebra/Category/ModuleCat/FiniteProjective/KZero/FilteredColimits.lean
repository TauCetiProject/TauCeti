/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Functor

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.LinearAlgebra.Matrix.Idempotent.FilteredColimits

/-!
# `K₀` commutes with filtered colimits of rings

Let `F` be a filtered diagram of rings, not necessarily commutative, with colimit `R`. An
idempotent matrix over `R` has finitely many entries, so it is the image of an idempotent matrix
over some `F j`, and an equivalence between two idempotent matrices is already witnessed at a later
stage. So `K₀(R)`, the group completion of the monoid `V(R)` of idempotent matrices, is the colimit
of the groups `K₀(F j)`.

The results are stated for an arbitrary colimit cocone, both on elements and as preservation of
filtered colimits by the functor `TauCeti.KZero.functor`.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_kZero_lift`: every element of `K₀(R)` comes from a stage.
* `CategoryTheory.Limits.IsColimit.exists_kZero_map_eq`: two elements of `K₀(F i)` with the same
  image in `K₀(R)` have the same image at a later stage.
* `TauCeti.KZero.isColimitMapCocone`: `K₀(R)` is the colimit of the groups `K₀(F j)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §1.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ RingCat.{max v u}} {c : Cocone F}

/-- A colimit cocone on a filtered diagram of rings is a colimit cocone of semirings. -/
private def mapForget₂SemiRing (hc : IsColimit c) :
    IsColimit ((forget₂ RingCat.{max v u} SemiRingCat).mapCocone c) :=
  have : PreservesFilteredColimitsOfSize.{v, v} (forget₂ RingCat.{max v u} SemiRingCat) :=
    preservesFilteredColimitsOfSize_shrink _
  isColimitOfPreserves _ hc

omit [IsFiltered J] in
/-- Mapping an idempotent matrix to a later stage does not change its image in the colimit. -/
private theorem idempotentMonoidMap_ι_map {i j : J} (f : i ⟶ j) (x : IdempotentMonoid (F.obj i)) :
    IdempotentMonoid.map (c.ι.app j).hom.toNonUnitalRingHom
        (IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom x) =
      IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom x := by
  rw [← c.w f, RingCat.hom_comp]
  exact congr($(IdempotentMonoid.map_comp (F.map f).hom.toNonUnitalRingHom
    (c.ι.app j).hom.toNonUnitalRingHom) x).symm

omit [IsFiltered J] in
/-- Mapping an idempotent matrix to a later stage in two steps. -/
private theorem idempotentMonoidMap_map_map {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (x : IdempotentMonoid (F.obj i)) :
    IdempotentMonoid.map (F.map (f ≫ g)).hom.toNonUnitalRingHom x =
      IdempotentMonoid.map (F.map g).hom.toNonUnitalRingHom
        (IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom x) := by
  rw [F.map_comp, RingCat.hom_comp]
  exact congr($(IdempotentMonoid.map_comp (F.map f).hom.toNonUnitalRingHom
    (F.map g).hom.toNonUnitalRingHom) x)

/-- Every element of `K₀` of a filtered colimit of rings is the image of an element of `K₀` of a
ring of the diagram. -/
theorem exists_kZero_lift (hc : IsColimit c) (x : KZero c.pt) :
    ∃ (j : J) (y : KZero (F.obj j)), KZero.map (c.ι.app j).hom y = x := by
  obtain ⟨a, b, rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero x
  obtain ⟨i₁, a', ha⟩ := hc.mapForget₂SemiRing.exists_idempotentMonoid_lift a
  obtain ⟨i₂, b', hb⟩ := hc.mapForget₂SemiRing.exists_idempotentMonoid_lift b
  let f₁ := IsFiltered.leftToMax i₁ i₂
  let f₂ := IsFiltered.rightToMax i₁ i₂
  refine ⟨IsFiltered.max i₁ i₂, KZero.map (F.map f₁).hom (IdempotentMonoid.toKZero (F.obj i₁) a') -
    KZero.map (F.map f₂).hom (IdempotentMonoid.toKZero (F.obj i₂) b'), ?_⟩
  rw [map_sub, KZero.map_map, KZero.map_map, ← RingCat.hom_comp, ← RingCat.hom_comp, c.w, c.w,
    KZero.map_toKZero, KZero.map_toKZero]
  exact congr(IdempotentMonoid.toKZero c.pt $ha - IdempotentMonoid.toKZero c.pt $hb)

/-- If two elements of `K₀` of a ring of a filtered diagram have the same image in `K₀` of the
colimit, then they have the same image in `K₀` of a later ring of the diagram. -/
theorem exists_kZero_map_eq (hc : IsColimit c) {i : J} {x y : KZero (F.obj i)}
    (h : KZero.map (c.ι.app i).hom x = KZero.map (c.ι.app i).hom y) :
    ∃ (j : J) (f : i ⟶ j), KZero.map (F.map f).hom x = KZero.map (F.map f).hom y := by
  obtain ⟨a, b, rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero x
  obtain ⟨a', b', rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero y
  -- The equality holds in `V` of the colimit after adding some `z`, which comes from a stage `k`.
  simp only [map_sub, KZero.map_toKZero, sub_eq_sub_iff_add_eq_add, ← map_add,
    IdempotentMonoid.toKZero_eq_toKZero_iff] at h ⊢
  obtain ⟨z, hz⟩ := h
  obtain ⟨k, z', hz'⟩ := hc.mapForget₂SemiRing.exists_idempotentMonoid_lift z
  let f := IsFiltered.leftToMax i k
  let g := IsFiltered.rightToMax i k
  obtain ⟨j, t, ht⟩ := hc.mapForget₂SemiRing.exists_idempotentMonoid_map_eq
    (x := IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom (a + b') +
      IdempotentMonoid.map (F.map g).hom.toNonUnitalRingHom z')
    (y := IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom (a' + b) +
      IdempotentMonoid.map (F.map g).hom.toNonUnitalRingHom z') (by
        refine (map_add _ _ _).trans (Eq.trans ?_ (map_add _ _ _).symm)
        refine (congrArg₂ _ (idempotentMonoidMap_ι_map f _)
          ((idempotentMonoidMap_ι_map g _).trans hz')).trans (hz.trans ?_)
        exact (congrArg₂ _ (idempotentMonoidMap_ι_map f _)
          ((idempotentMonoidMap_ι_map g _).trans hz')).symm)
  refine ⟨j, f ≫ t, IdempotentMonoid.map (F.map (g ≫ t)).hom.toNonUnitalRingHom z', ?_⟩
  rw [idempotentMonoidMap_map_map, idempotentMonoidMap_map_map, idempotentMonoidMap_map_map,
    ← map_add, ← map_add]
  exact ht

end CategoryTheory.Limits.IsColimit

namespace TauCeti.KZero

variable {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ RingCat.{max v u}} {c : Cocone F}

/-- **`K₀` commutes with filtered colimits of rings**: if `c` is a colimit cocone on a filtered
diagram `F` of rings, then `K₀` of its apex is the colimit of the groups `K₀(F j)`. -/
def isColimitMapCocone (hc : IsColimit c) : IsColimit (functor.mapCocone c) :=
  AddCommGrpCat.isColimitOfJointlySurjective _ hc.exists_kZero_lift
    fun i j (x : KZero (F.obj i)) (y : KZero (F.obj j)) h ↦ by
      let f := IsFiltered.leftToMax i j
      let g := IsFiltered.rightToMax i j
      obtain ⟨k, t, ht⟩ := hc.exists_kZero_map_eq (x := map (F.map f).hom x)
        (y := map (F.map g).hom y) (by
          rw [map_map, map_map, ← RingCat.hom_comp, ← RingCat.hom_comp, c.w, c.w]
          exact h)
      rw [map_map, map_map, ← RingCat.hom_comp, ← RingCat.hom_comp, ← F.map_comp, ← F.map_comp]
        at ht
      exact ⟨k, f ≫ t, g ≫ t, ht⟩

/-- The functor `K₀` on rings preserves filtered colimits. -/
instance : PreservesFilteredColimits functor.{u} where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := { preserves := fun hc ↦ ⟨isColimitMapCocone.{u, u} hc⟩ } }

end TauCeti.KZero
