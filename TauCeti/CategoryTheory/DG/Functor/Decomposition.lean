/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Basic

/-!
# Testing a DG functor on a graded decomposition

A finite decomposition of the identity through homogeneous maps suffices to reconstruct maps
out of an object degree by degree. This applies to twisted complexes even when their graded
projections and inclusions do not commute with the differential.
-/

public section

open TauCeti

namespace CategoryTheory.EnrichedFunctor

universe v u u'

variable {R : Type v} [CommRing R] {C : Type u} {D : Type u'}
  [DGCategory R C] [DGCategory R D]

/-- If the identity of `T` is a sum of homogeneous composites through `X i`, a DG functor
induces an isomorphism on the Hom complex from `T` to `U` as soon as it does so from each
`X i` to `U`. No orthogonality or closedness of the factors is required. -/
theorem isIso_map_of_sum_dgComp_eq_dgId
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {T U : C} {ι : Type*} [Fintype ι] {X : ι → C} {d : ι → ℤ}
    (p : ∀ i, DGHom R (d i) T (X i)) (s : ∀ i, DGHom R (-(d i)) (X i) T)
    (h : ∑ i, dgComp R (p i) (s i) (add_neg_cancel _) = dgId R T)
    (hF : ∀ i, IsIso (F.map (X i) U)) : IsIso (F.map T U) := by
  have component (V : C) (m : ℤ) :
      ⇑(F.dgMap m (X := V) (Y := U)) = ⇑((F.map V U).f m) :=
    funext (F.dgMap_apply (n := m))
  have bij (i : ι) (m : ℤ) : Function.Bijective (F.dgMap m (X := X i) (Y := U)) := by
    rw [component]
    exact ConcreteCategory.bijective_of_isIso _
  have (n : ℤ) : IsIso ((F.map T U).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective, ← component]
    constructor
    · intro f g e
      have he (i : ι) : dgComp R (s i) f rfl = dgComp R (s i) g rfl := by
        apply (bij i _).1
        rw [dgMap_dgComp, dgMap_dgComp, e]
      calc
        f = dgComp R (∑ i, dgComp R (p i) (s i) (add_neg_cancel _)) f (zero_add n) := by
          rw [h, dgId_dgComp]
        _ = dgComp R (∑ i, dgComp R (p i) (s i) (add_neg_cancel _)) g (zero_add n) := by
          rw [sum_dgComp, sum_dgComp]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dgComp_assoc R _ _ f _ rfl (by omega), dgComp_assoc R _ _ g _ rfl (by omega), he]
        _ = g := by rw [h, dgId_dgComp]
    · intro f
      choose g hg using fun i ↦ (bij i _).2 (dgComp R (F.dgMap _ (s i)) f rfl)
      refine ⟨∑ i, dgComp R (p i) (g i) (by omega : d i + (-d i + n) = n), ?_⟩
      rw [map_sum]
      simp only [dgMap_dgComp, hg]
      conv_rhs => rw [← dgId_dgComp R f, ← F.dgMap_dgId, ← h, map_sum, sum_dgComp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dgMap_dgComp, dgComp_assoc R _ _ f _ rfl (by omega)]
  exact HomologicalComplex.Hom.isIso_of_components _

end CategoryTheory.EnrichedFunctor
