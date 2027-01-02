/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Factorization.Assembly
public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Lifting.Recursion
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# The Reedy weak factorization system on a well-order

Let `(L, R)` be a weak factorization system on a category `C` with pushouts, and let `J` be a
well-order such that `C` has the colimits which define latching objects, those over the intervals
`Set.Iio j`. For `J = ℕ` finite colimits suffice. The morphisms of diagrams `J ⥤ C` whose relative
latching maps are in `L`, and those that are levelwise in `R`, form a weak factorization system on
`J ⥤ C`. For the two weak
factorization systems of a model category, this gives the factorizations and liftings of the
projective model structure on diagrams indexed by a well-order. The empty order is included.

## Main results

* `CategoryTheory.MorphismProperty.hasFactorization_reedyLeft`: the factorizations, which only
  need factorizations in `C` and that `L` and `R` respect isomorphisms.
* `CategoryTheory.MorphismProperty.isWeakFactorizationSystem_reedyLeft`: the weak factorization
  system.

Both are proved by transfinite recursion over the initial segments of `J`, in the other files of
this folder.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.3.13.
* M. Hovey, *Model Categories*, Theorem 5.1.3.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

open WellOrder

variable {J : Type w} [LinearOrder J] [WellFoundedLT J]
  {C : Type u} [Category.{v} C]
  [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
  [HasPushouts C]
  (L R : MorphismProperty C)

/-- Let `J` be a well-order, possibly empty, and let `L` and `R` be classes of morphisms of `C` that
respect isomorphisms. If every morphism of `C` factors as one in `L` followed by one in `R`, then
every morphism of diagrams `J ⥤ C` factors as one whose relative latching maps are in `L`, followed
by one that is levelwise in `R`. -/
instance hasFactorization_reedyLeft [HasFactorization L R] [L.RespectsIso] [R.RespectsIso] :
    HasFactorization (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J) := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      have _ : IsEmpty J := hJ
      exact ⟨fun {X Y} φ ↦ ⟨
        { Z := X
          i := 𝟙 X
          p := φ
          fac := Category.id_comp φ
          hi := (reedyLeft_iff (⊤ : MorphismProperty J) L (𝟙 X)).2
            (fun j ↦ (hJ.false j).elim)
          hp := fun j ↦ (hJ.false j).elim }⟩⟩
  | inr hJ =>
      have _ : Nonempty J := hJ
      let _ : OrderBot J := WellFoundedLT.toOrderBot J
      let _ : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
      exact FactorizationOn.hasFactorization_reedyLeft_of_orderBot

/-- For a weak factorization system `(L, R)` on `C` and a well-order `J`, the morphisms of diagrams
`J ⥤ C` whose relative latching maps are in `L` and those that are levelwise in `R` form a weak
factorization system. -/
instance isWeakFactorizationSystem_reedyLeft [IsWeakFactorizationSystem L R] :
    IsWeakFactorizationSystem (reedyLeft (⊤ : MorphismProperty J) L) (R.functorCategory J) := by
  have _ : L.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs L R]
    infer_instance
  have _ : R.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs L R]
    infer_instance
  apply IsWeakFactorizationSystem.mk'
  intro S T X Y φ π hφ hπ
  exact LiftOn.hasLiftingProperty_of_relativeLatchingMap
    fun j ↦ hasLiftingProperty_of_wfs _ _ ((reedyLeft_iff _ L φ).1 hφ j) (hπ j)

end CategoryTheory.MorphismProperty
