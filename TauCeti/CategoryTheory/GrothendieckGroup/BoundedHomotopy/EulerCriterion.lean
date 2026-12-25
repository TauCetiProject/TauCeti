/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedComplex
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Idempotents.Karoubi
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Retract
import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Graded
import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Dense

/-!
# The Euler class decides whether a complex returns from a completion

Let `F : C ⥤ D` be a fully faithful additive functor such that every object of `D` is a retract of
an object `F.obj X`. A bounded complex `K` over `D` is homotopy equivalent to the image of a bounded
complex over `C` if and only if its Euler characteristic in split `K₀(D)` lies in the image of
`K₀(C)` (`TauCeti.SplitK0.eulerChar_mem_range_map_iff`). For the embedding of an additive category
`A` into its idempotent completion this is Ranicki's criterion
`TauCeti.restrictedCompletion_eulerCriterion`: the Euler class is the only obstruction to replacing
a bounded complex of formal direct summands by a bounded complex of objects of `A`.

The obstruction is membership in the image of `K₀(A)`, not vanishing in `K₀(Karoubi A)`. A complex
may satisfy the criterion although none of its terms comes from `A`: a contractible complex has
Euler class zero, and is homotopy equivalent to the zero complex.

The proof here is not Ranicki's, which adds elementary complexes to `K` one degree at a time. It
applies Thomason's classification of dense triangulated subcategories
(`TauCeti.DenseClasses.membership_iff`) to the image of the bounded homotopy category of `C` in that
of `D`, whose triangulated `K₀` is split `K₀` through the Euler characteristic
(`TauCeti.SplitK0.boundedHomotopyEquiv`).

## Main results

* `TauCeti.SplitK0.eulerChar_mem_range_map_iff`: the criterion for a fully faithful additive functor
  with retract-dense image.
* `TauCeti.restrictedCompletion_eulerCriterion`: **Ranicki's criterion**, for `A ⥤ Karoubi A`.

## References

* A. Ranicki, *The algebraic theory of finiteness obstruction*, Math. Scand. **57** (1985),
  105–126, Proposition 2.1.
* R. W. Thomason, *The classification of triangulated subcategories*, Compositio Math. **105**
  (1997), 1–27, Theorem 2.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

universe w w' v v' u u'

/-- **The Euler class criterion.** Let `F : C ⥤ D` be a fully faithful additive functor such that
every object of `D` is a retract of an object `F.obj X`, and let `K` be a complex over `D` which
vanishes outside the finite set `s` of degrees. The Euler characteristic of `K` lies in the image of
`K₀(C) → K₀(D)` if and only if `K` is homotopy equivalent to the image of a complex over `C` with
finitely many nonzero terms. -/
theorem SplitK0.eulerChar_mem_range_map_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C] {D : Type u'}
    [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] (hF : F.essImage.retractClosure = ⊤)
    (K : CochainComplex D ℤ) {s : Finset ℤ} (hs : ∀ n, n ∉ s → IsZero (K.X n)) :
    eulerChar K s ∈ (map F).range ↔
      ∃ (L : CochainComplex C ℤ) (t : Finset ℤ), (∀ n, n ∉ t → IsZero (L.X n)) ∧
        Nonempty (HomotopyEquiv K ((F.mapHomologicalComplex (.up ℤ)).obj L)) := by
  have : HasZeroObject D := ⟨_, F.map_isZero (isZero_zero C)⟩
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨L, t, ht, ⟨e⟩⟩ ↦ ⟨eulerChar L t, ?_⟩⟩
  · let K' : CochainComplex.Bounded D :=
      ⟨K, (CochainComplex.bounded_iff_exists_finset_isZero_X D K).2 ⟨s, hs⟩⟩
    -- The class of `K` in triangulated `K₀` of `Kᵇ(D)` comes from `Kᵇ(C)`.
    have hK : TriangulatedK0.of ((HomotopyCategory.Bounded.quotient D).obj K') ∈
        (TriangulatedK0.map F.mapHomotopyCategoryBounded).range :=
      ⟨boundedHomotopyEquiv C x, by
        rw [← boundedHomotopyEquiv_map, hx, ← boundedHomotopyEquiv_symm_of_quotient_obj K' hs,
          AddEquiv.apply_symm_apply]⟩
    obtain ⟨L, ⟨e⟩⟩ := (DenseClasses.mem_essImage_iff _
      (F.retractClosure_essImage_mapHomotopyCategoryBounded_eq_top hF) _).2 hK
    obtain ⟨L, rfl⟩ := HomotopyCategory.Bounded.quotient_obj_surjective L
    obtain ⟨t, ht⟩ := (CochainComplex.bounded_iff_exists_finset_isZero_X C _).1 L.property
    exact ⟨L.obj, t, ht, ⟨_root_.HomotopyCategory.homotopyEquivOfIso
      (((HomotopyCategory.Bounded.quotientCompιIso D).app K').symm ≪≫
        (HomotopyCategory.Bounded.ι D).mapIso
          (e.symm ≪≫ F.mapHomotopyCategoryBoundedQuotientObjIso L) ≪≫
        (HomotopyCategory.Bounded.quotientCompιIso D).app _)⟩⟩
  · rw [map_eulerChar]
    exact (eulerChar_eq_of_homotopyEquiv_of_isZero e hs fun n hn ↦ F.map_isZero (ht n hn)).symm

/-- **Ranicki's criterion for returning from the idempotent completion.** A complex over the
idempotent completion of an additive category `A` which vanishes outside a finite set of degrees is
homotopy equivalent to a complex over `A` with finitely many nonzero terms if and only if its Euler
characteristic lies in the image of `K₀(A) → K₀(Karoubi A)`. -/
theorem restrictedCompletion_eulerCriterion {A : Type u} [Category.{v} A] [Preadditive A]
    [HasZeroObject A] [HasBinaryBiproducts A] [EssentiallySmall.{w} A]
    (K : CochainComplex (Karoubi A) ℤ) {s : Finset ℤ} (hs : ∀ n, n ∉ s → IsZero (K.X n)) :
    SplitK0.eulerChar K s ∈ (SplitK0.map (toKaroubi A)).range ↔
      ∃ (L : CochainComplex A ℤ) (t : Finset ℤ), (∀ n, n ∉ t → IsZero (L.X n)) ∧
        Nonempty (HomotopyEquiv K (((toKaroubi A).mapHomologicalComplex (.up ℤ)).obj L)) :=
  SplitK0.eulerChar_mem_range_map_iff _ Karoubi.retractClosure_essImage_toKaroubi_eq_top K hs

end TauCeti
